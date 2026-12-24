/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ContinuousSelfFinancing

/-!
# The delta hedge of a pricing function is self-financing

Let `u(t, x)` be a pricing function of the time and of finitely many asset prices, and let the bank
account satisfy `dN = ρ N dt`. If `u` satisfies the pricing equation

  `∂ₜu + ∑ᵢ ρ Sⁱ ∂ᵢu + ½ ∑ᵢₖ (∑ⱼ σⁱʲ σᵏʲ) ∂ᵢ∂ₖu = ρ u`

along the path of the prices, then holding `∂ᵢu(t, S_t)` units of each asset and the rest of
`u(t, S_t)` in the bank account is self-financing. The drifts of the assets do not enter: only the
coefficients of the noise appear in the equation. No measure is changed and nothing is discounted.

The coefficients of the prices are any predictable processes. The pricing function depends on the
time and on the asset prices only, so its equation restricts them: a local volatility is covered,
and a volatility or a rate with a source of risk of its own is covered when that source is the price
of another asset. A model provides the function and its equation; the pricing function of the
European call is in `MathFinLib.Models.BlackScholes.DeltaHedge`.

A pricing function of an option is usually not differentiable at the payoff date.
`hasItoDifferential_of_pricingEquation_of_lt` asks for the equation before `T` only, and for the
convergence of the price to the payoff at `T`. The hedge up to the payoff date is then
self-financing by `isSelfFinancingPortfolio_residual_iff`.

## Main results

* `hasItoDifferential_of_pricingEquation`, `hasItoDifferential_of_pricingEquation_of_lt`: the price
  moves by the gains of the deltas and the interest on the rest, on a horizon on which the pricing
  function is of class `C^{1,2}`, and up to the payoff date.
* `isSelfFinancingPortfolio_of_pricingEquation`: the delta hedge is self-financing.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  §4.5 and §6.4
* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]

## Tags

delta hedging, self-financing strategy, replication, pricing equation, Itô formula, MSC 91G20,
MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
  MathFinLib.FilteredIto.CommonPredictable
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

namespace MathFinLib.ContinuousMarket

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
  {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0}
  {S a φ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {N ρ X : ℝ≥0 → Ω → ℝ}
  {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

/-- **The differential of a price that solves the pricing equation.** Let the assets satisfy
`dSⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on `[0, T]`. Let `u` be of class `C^{1,2}` on an open set that the path
`(t, S_t)` does not leave, and let it satisfy the pricing equation with the rate `ρ` along the path,
for almost every time. With the deltas `φⁱ = ∂ᵢu(t, S_t)`, the price `X_t = u(t, S_t)` moves by the
gains of the deltas and the interest on the rest of the price:
`dX = (∑ᵢ φⁱ aⁱ + ρ (X - ∑ᵢ φⁱ Sⁱ)) dt + ∑ⱼ (∑ᵢ φⁱ σⁱʲ) dBʲ`. The drifts `aⁱ` are arbitrary. The
Brownian paths are continuous and the null events are known at time zero. -/
theorem hasItoDifferential_of_pricingEquation (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hS : ∀ i, HasItoDifferential hB T (S i) (a i) (σ i)) (hU : IsOpen U)
    (hu : HasC12On u u_t u_x u_xx U)
    (hSU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ S i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T,
      itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ S i s ω) (fun i ↦ ρ s ω * S i s ω)
        (fun i j ↦ σ i j s ω) = ρ s ω * u ((s : ℝ), fun i ↦ S i s ω))
    (hφu : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, φ i s ω = u_x i ((s : ℝ), fun k ↦ S k s ω))
    (hX : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = u ((t : ℝ), fun i ↦ S i t ω)) :
    HasItoDifferential hB T X
      (fun s ω ↦ ∑ i, φ i s ω * a i s ω + ρ s ω * (X s ω - ∑ i, φ i s ω * S i s ω))
      fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω := by
  refine (HasItoDifferential.comp_time_of_isOpen hBc h0 hS hU hu hSU).congr ?_ ?_ fun j ↦ ?_
  · exact hX.mono fun ω h t ht ↦ (h t ht).symm
  · filter_upwards [hX, hpde, ae_all_iff.mpr hφu] with ω h1 h2 h3
    filter_upwards [h2, ae_all_iff.mpr h3, ae_restrict_mem measurableSet_Ioc] with s h4 h5 hs
    have h6 : ∑ i, φ i s ω * (ρ s ω * S i s ω) = ρ s ω * ∑ i, φ i s ω * S i s ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    simp only [itoDriftND, ← h5] at h4 ⊢
    linear_combination h4 - h6 - ρ s ω * h1 s hs.2
  · filter_upwards [ae_all_iff.mpr hφu] with ω h1
    filter_upwards [ae_all_iff.mpr h1] with s h2
    simp only [h2]

/-- **The differential of a price up to the payoff date.** The same statement when the pricing
function is of class `C^{1,2}` only before `T`: the path stays in the open set before `T`, and the
price `X_t` is `u(t, S_t)` before `T` and tends to `X_T` along almost every path. The gains have to
be integrable up to `T`, since the deltas may be unbounded near `T`. -/
theorem hasItoDifferential_of_pricingEquation_of_lt (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hT : 0 < T)
    (hS : ∀ i, HasItoDifferential hB T (S i) (a i) (σ i)) (hU : IsOpen U)
    (hu : HasC12On u u_t u_x u_xx U)
    (hSU : ∀ᵐ ω ∂μ, ∀ t < T, ((t : ℝ), fun i ↦ S i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T,
      itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ S i s ω) (fun i ↦ ρ s ω * S i s ω)
        (fun i j ↦ σ i j s ω) = ρ s ω * u ((s : ℝ), fun i ↦ S i s ω))
    (hφu : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, φ i s ω = u_x i ((s : ℝ), fun k ↦ S k s ω))
    (hX : ∀ᵐ ω ∂μ, ∀ t < T, X t ω = u ((t : ℝ), fun i ↦ S i t ω))
    (hdrift : PredictableMemLp ℱ μ T 1
      fun s ω ↦ ∑ i, φ i s ω * a i s ω + ρ s ω * (X s ω - ∑ i, φ i s ω * S i s ω))
    (hnoise : ∀ j, PredictableMemLp ℱ μ T 2 fun s ω ↦ ∑ i, φ i s ω * σ i j s ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ X t ω) (𝓝[<] T) (𝓝 (X T ω))) :
    HasItoDifferential hB T X
      (fun s ω ↦ ∑ i, φ i s ω * a i s ω + ρ s ω * (X s ω - ∑ i, φ i s ω * S i s ω))
      fun j s ω ↦ ∑ i, φ i s ω * σ i j s ω := by
  refine HasItoDifferential.of_forall_lt hBc hT (fun T' hT' ↦ ?_) hdrift hnoise hlim
  have hsub {p : ℝ≥0 → Prop} (h : ∀ᵐ s ∂timeMeasureT T, p s) : ∀ᵐ s ∂timeMeasureT T', p s :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hT'.le) h
  exact hasItoDifferential_of_pricingEquation hBc h0 (fun i ↦ (hS i).mono_horizon hBc hT'.le) hU hu
    (hSU.mono fun ω h t ht ↦ h t (ht.trans_lt hT')) (hpde.mono fun ω h ↦ hsub h)
    (fun i ↦ (hφu i).mono fun ω h ↦ hsub h) (hX.mono fun ω h t ht ↦ h t (ht.trans_lt hT'))

/-- **The delta hedge is self-financing.** Let the bank account satisfy `dN = ρ N dt` and have no
zero, and let `u` satisfy the pricing equation with the rate `ρ` along the path of the assets, as in
`hasItoDifferential_of_pricingEquation`. Then the deltas `φⁱ = ∂ᵢu(t, S_t)`, with the rest of the
price `X_t = u(t, S_t)` in the account, are self-financing if they are predictable. The drifts of
the assets are arbitrary. -/
theorem isSelfFinancingPortfolio_of_pricingEquation (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hN : HasItoDifferential hB T N (fun s ω ↦ ρ s ω * N s ω)
      fun _ _ _ ↦ 0) (hN0 : ∀ t ω, N t ω ≠ 0)
    (hS : ∀ i, HasItoDifferential hB T (S i) (a i) (σ i)) (hU : IsOpen U)
    (hu : HasC12On u u_t u_x u_xx U)
    (hSU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ S i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T,
      itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ S i s ω) (fun i ↦ ρ s ω * S i s ω)
        (fun i j ↦ σ i j s ω) = ρ s ω * u ((s : ℝ), fun i ↦ S i s ω))
    (hφ : ∀ i, IsStronglyPredictable ℱ (φ i))
    (hψ : IsStronglyPredictable ℱ fun t ω ↦ (X t ω - ∑ i, φ i t ω * S i t ω) / N t ω)
    (hφu : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, φ i s ω = u_x i ((s : ℝ), fun k ↦ S k s ω))
    (hX : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = u ((t : ℝ), fun i ↦ S i t ω)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S)
      fun k ↦ k.elim (fun t ω ↦ (X t ω - ∑ i, φ i t ω * S i t ω) / N t ω) φ :=
  (isSelfFinancingPortfolio_residual_iff hBc hN hN0 hS).mpr
    ⟨⟨hψ, hφ⟩, hasItoDifferential_of_pricingEquation hBc h0 hS hU hu hSU hpde hφu hX⟩

end MathFinLib.ContinuousMarket
