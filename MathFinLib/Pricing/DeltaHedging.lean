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

The coefficients of the prices are predictable processes, so the statement covers local and
stochastic volatility, and a short rate that is random. A model provides the function and its
equation; the pricing function of the European call is in
`MathFinLib.Models.BlackScholes.DeltaHedge`.

A pricing function of an option is usually not differentiable at the payoff date.
`isSelfFinancingPortfolio_of_pricingEquation_of_lt` asks for the equation before `T` only, and for
the convergence of the price to the payoff at `T`.

## Main results

* `isSelfFinancingPortfolio_of_pricingEquation`: the delta hedge on a horizon on which the pricing
  function is of class `C^{1,2}`.
* `isSelfFinancingPortfolio_of_pricingEquation_of_lt`: the delta hedge up to and including the
  payoff date.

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
  {S a φ : ι → ℝ≥0 → Ω → ℝ} {σ : ι → J → ℝ≥0 → Ω → ℝ} {N ρ ψ : ℝ≥0 → Ω → ℝ}
  {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

/-- **The delta hedge is self-financing.** Let the bank account satisfy `dN = ρ N dt` and the assets
`dSⁱ = aⁱ dt + ∑ⱼ σⁱʲ dBʲ` on `[0, T]`. Let `u` be of class `C^{1,2}` on an open set that the path
`(t, S_t)` does not leave, and let it satisfy the pricing equation along the path, for almost every
time. Then the predictable holdings `φⁱ = ∂ᵢu(t, S_t)` of the assets and `ψ` of the account, with
value `∑ᵢ φⁱ Sⁱ + ψ N = u(t, S_t)`, are self-financing. The drifts `aⁱ` are arbitrary. The Brownian
paths are continuous and the null events are known at time zero. -/
theorem isSelfFinancingPortfolio_of_pricingEquation (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hN : HasItoDifferential hB T N (fun s ω ↦ ρ s ω * N s ω)
      fun _ _ _ ↦ 0) (hS : ∀ i, HasItoDifferential hB T (S i) (a i) (σ i)) (hU : IsOpen U)
    (hu : HasC12On u u_t u_x u_xx U)
    (hSU : ∀ᵐ ω ∂μ, ∀ t ≤ T, ((t : ℝ), fun i ↦ S i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ S i s ω)
      (fun i ↦ ρ s ω * S i s ω) (fun i j ↦ σ i j s ω) = ρ s ω * u ((s : ℝ), fun i ↦ S i s ω))
    (hφ : ∀ i, IsStronglyPredictable ℱ (φ i)) (hψ : IsStronglyPredictable ℱ ψ)
    (hφu : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, φ i s ω = u_x i ((s : ℝ), fun k ↦ S k s ω))
    (hV : ∀ᵐ ω ∂μ, ∀ t ≤ T, ψ t ω * N t ω + ∑ i, φ i t ω * S i t ω
      = u ((t : ℝ), fun i ↦ S i t ω)) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) fun k ↦ k.elim ψ φ := by
  have hprice (k : Option ι) : HasItoDifferential hB T (k.elim N S : ℝ≥0 → Ω → ℝ)
      (k.elim (fun s ω ↦ ρ s ω * N s ω) a) (k.elim (fun _ _ _ ↦ 0) σ) := by
    cases k with
    | none => exact hN
    | some i => exact hS i
  refine (isSelfFinancingPortfolio_iff hBc hprice).mpr ⟨fun k ↦ ?_,
    (HasItoDifferential.comp_time_of_isOpen hBc h0 hS hU hu hSU).congr ?_ ?_ fun j ↦ ?_⟩
  · cases k with
    | none => exact hψ
    | some i => exact hφ i
  · filter_upwards [hV] with ω h t ht
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, h t ht]
  · -- the pricing equation leaves the gain of the assets and the interest on the account
    filter_upwards [hV, hpde, ae_all_iff.mpr hφu] with ω h1 h2 h3
    filter_upwards [h2, ae_all_iff.mpr h3, ae_restrict_mem measurableSet_Ioc] with s h4 h5 hs
    have h6 := h1 s hs.2
    have h7 : ∑ i, φ i s ω * (ρ s ω * S i s ω) = ρ s ω * ∑ i, φ i s ω * S i s ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [itoDriftND, ← h5] at h4
    simp only [itoDriftND, ← h5, Fintype.sum_option, Option.elim_none, Option.elim_some]
    linear_combination h4 - h7 - ρ s ω * h6
  · filter_upwards [ae_all_iff.mpr hφu] with ω h1
    filter_upwards [ae_all_iff.mpr h1] with s h2
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add, h2]

/-- **The delta hedge is self-financing up to the payoff date.** The same statement when the pricing
function is of class `C^{1,2}` only before `T`: the path stays in the open set before `T`, the value
of the holdings is `u(t, S_t)` before `T`, and tends to its value at `T` along almost every path.
The gain has to be integrable up to `T`, since the deltas may be unbounded near `T`. -/
theorem isSelfFinancingPortfolio_of_pricingEquation_of_lt
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hT : 0 < T)
    (hN : HasItoDifferential hB T N (fun s ω ↦ ρ s ω * N s ω) fun _ _ _ ↦ 0)
    (hS : ∀ i, HasItoDifferential hB T (S i) (a i) (σ i)) (hU : IsOpen U)
    (hu : HasC12On u u_t u_x u_xx U)
    (hSU : ∀ᵐ ω ∂μ, ∀ t < T, ((t : ℝ), fun i ↦ S i t ω) ∈ U)
    (hpde : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, itoDriftND u_t u_x u_xx ((s : ℝ), fun i ↦ S i s ω)
      (fun i ↦ ρ s ω * S i s ω) (fun i j ↦ σ i j s ω) = ρ s ω * u ((s : ℝ), fun i ↦ S i s ω))
    (hφ : ∀ i, IsStronglyPredictable ℱ (φ i)) (hψ : IsStronglyPredictable ℱ ψ)
    (hφu : ∀ i, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, φ i s ω = u_x i ((s : ℝ), fun k ↦ S k s ω))
    (hV : ∀ᵐ ω ∂μ, ∀ t < T, ψ t ω * N t ω + ∑ i, φ i t ω * S i t ω
      = u ((t : ℝ), fun i ↦ S i t ω))
    (hdrift : PredictableMemLp ℱ μ T 1
      fun s ω ↦ ψ s ω * (ρ s ω * N s ω) + ∑ i, φ i s ω * a i s ω)
    (hnoise : ∀ j, PredictableMemLp ℱ μ T 2 fun s ω ↦ ∑ i, φ i s ω * σ i j s ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ≥0 ↦ u ((t : ℝ), fun i ↦ S i t ω)) (𝓝[<] T)
      (𝓝 (ψ T ω * N T ω + ∑ i, φ i T ω * S i T ω))) :
    IsSelfFinancingPortfolio hB T (fun k : Option ι ↦ k.elim N S) fun k ↦ k.elim ψ φ := by
  have hsub {T' : ℝ≥0} (hT' : T' < T) {p : ℝ≥0 → Prop} (h : ∀ᵐ s ∂timeMeasureT T, p s) :
      ∀ᵐ s ∂timeMeasureT T', p s :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hT'.le) h
  have hprice (k : Option ι) : HasItoDifferential hB T (k.elim N S : ℝ≥0 → Ω → ℝ)
      (k.elim (fun s ω ↦ ρ s ω * N s ω) a) (k.elim (fun _ _ _ ↦ 0) σ) := by
    cases k with
    | none => exact hN
    | some i => exact hS i
  refine .of_forall_lt hBc hT (fun T' hT' ↦ ?_) hprice ?_ (fun j ↦ ?_) ?_
  · exact isSelfFinancingPortfolio_of_pricingEquation hBc h0 (hN.mono_horizon hBc hT'.le)
      (fun i ↦ (hS i).mono_horizon hBc hT'.le) hU hu
      (hSU.mono fun ω h t ht ↦ h t (ht.trans_lt hT')) (hpde.mono fun ω h ↦ hsub hT' h) hφ hψ
      (fun i ↦ (hφu i).mono fun ω h ↦ hsub hT' h) (hV.mono fun ω h t ht ↦ h t (ht.trans_lt hT'))
  · simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some] using hdrift
  · simpa only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add]
      using hnoise j
  · filter_upwards [hV, hlim] with ω h1 h2
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (h1 t ht).symm

end MathFinLib.ContinuousMarket
