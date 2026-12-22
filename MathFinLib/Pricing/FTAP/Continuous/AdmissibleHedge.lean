/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.LowerBoundedClaims
public import MathFinLib.Pricing.FTAP.Continuous.ContractValue
public import MathFinLib.Contracts.StaticHedge

/-!
# Hedging integrable claims in a complete market

With a unique terminal pricing law, every integrable terminal claim bounded
from below can be hedged at its expectation. The gain is a martingale under
every pricing measure. For a contract this gives one version of its discounted
value process at all dates, without a bound on the upside of its cash flows.

The object hedged is the aggregate of all payments in time-zero units.
Equality to the deflated `priceAt` holds almost surely at each fixed date.
The European call is an example with an unbounded upside.

## Main results

* `IsPricingMeasure.admissibleGain_of_unique` replicates a terminal payoff.
* `IsPricingMeasure.replicates_contract_of_bddBelow` identifies the deflated value
  with initial capital plus the trading gain.
* `IsPricingMeasure.replicates_europeanCall` gives an admissible hedge at the call price.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

market completeness, European call, replication, pricing measure, JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib.Contracts
open scoped NNReal ENNReal

namespace MathFinLib.Market

section

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0}
    {Q : Measure Ω} [IsProbabilityMeasure M.P]
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : M.IsPricingMeasure T Q)
    (hu : ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν)

include hc hQ hu

/-- **Replication with a loss bound.** The integrability assumption is under
one pricing measure. Prices and terminal payoffs need no upper bound. -/
theorem IsPricingMeasure.admissibleGain_of_unique {f : Ω → ℝ} {b : ℝ}
    (hm : Measurable[M.𝓕 T] f) (hb : ∀ᵐ ω ∂M.P, b ≤ f ω) (hi : Integrable f Q) :
    ∃ X, IsAdmissibleGain (M.intervalFiltration T) M.P (M.continuousGains T) X ∧
      X ⊤ =ᵐ[M.P] (fun ω ↦ f ω - ∫ ω, f ω ∂Q) ∧
      ∀ R, M.IsPricingMeasure T R → Martingale X (M.intervalFiltration T) R := by
  obtain ⟨U, hU, he⟩ := hQ.exists_mem_localPricingLaws hc
  have hu' := (existsUnique_pricingLaw_iff_existsUnique_localPricingLaw hc ⟨Q, hQ⟩).mp hu
  have ht (R) (hR : R ∈ M.localPricingLaws T) :
      R.trim (M.𝓕.le T) = Q.trim (M.𝓕.le T) :=
    (hu'.unique ⟨R, hR, rfl⟩ ⟨U, hU, rfl⟩).trans he
  have hval (R) (hR : R ∈ M.localPricingLaws T) :
      (∫ ω, f ω ∂R) = ∫ ω, f ω ∂Q := by
    exact hm.stronglyMeasurable.integral_eq_of_trim_eq (ht R hR)
  have hc' (i : ι) (ω : Ω) : Continuous (fun t : Icc 0 T ↦ M.deflated i t ω) :=
    continuousOn_iff_continuous_domRestrict.mp (hc i ω)
  obtain ⟨X, hx, heq, hv⟩ := exists_admissibleGain_of_maximal_valuation
    (M.stronglyAdapted_interval T) hc' (hm.mono (M.𝓕.le T) le_rfl) hb hU (hval U hU)
    fun R hR ↦ ⟨integrable_of_integrable_trim (M.𝓕.le T)
      (by rw [ht R hR]; exact hi.trim _ hm.stronglyMeasurable), (hval R hR).le⟩
  exact ⟨X, hx, heq, fun R hR ↦ hR.martingale_of_localPricingLaws hc
    fun U hU ↦ hv U hU (hval U hU)⟩

/-- The discounted value process starts at the price, realizes the aggregate
discounted payments at maturity and is a martingale for every pricing measure. -/
theorem IsPricingMeasure.replicates_contract_of_bddBelow {c : Contract ι} {b : ℝ}
    (hfix : c.FixedDated) (hobs : ∀ p ∈ c.obsList, p.2 ≤ T) (hdates : ∀ t ∈ c.dates, t ≤ T) :
    let H := fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
    (∀ᵐ ω ∂M.P, b ≤ H ω) → Integrable H Q →
    ∃ X, IsAdmissibleGain (M.intervalFiltration T) M.P (M.continuousGains T) X ∧
      X ⊤ =ᵐ[M.P] (fun ω ↦ H ω - M.price Q c) ∧
      ∀ R, M.IsPricingMeasure T R →
        Martingale (fun t ω ↦ M.price Q c + X t ω) (M.intervalFiltration T) R ∧
        ∀ t : Icc 0 T, (fun ω ↦ M.deflator t ω * M.priceAt R t c ω) =ᵐ[R]
          (fun ω ↦ M.price Q c + X t ω) := by
  intro H hb hi
  have hm := M.measurable_contractPV hfix hobs hdates
  obtain ⟨X, hx, he, hv⟩ := hQ.admissibleGain_of_unique hc hu hm hb hi
  have he' : X ⊤ =ᵐ[M.P] fun ω ↦ H ω - M.price Q c := he
  refine ⟨X, hx, he', fun R hR ↦ ?_⟩
  have := hR.isProb
  let V (t) (ω) := M.price Q c + X t ω
  have hV : Martingale V (M.intervalFiltration T) R :=
    (martingale_const _ _ _).add (hv R hR)
  have ht : V ⊤ =ᵐ[M.P] H := he'.mono fun _ hw ↦ by simp only [V, hw, add_sub_cancel]
  refine ⟨hV, fun t ↦ Filter.EventuallyEq.trans ?_ (hR.condExp_of_martingale hV hm ht t)⟩
  filter_upwards with ω
  exact M.deflator_mul_priceAt _ _ _ ω

end

variable {Ω : Type*} {m : MeasurableSpace Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- **An admissible hedge of a call.** With a deterministic initial numéraire
and a nonnegative strike, the deflated positive part is integrable because
the deflated underlying is integrable. No bound on the stock is required. -/
theorem IsPricingMeasure.replicates_europeanCall {M : Market Unit Ω}
    [IsProbabilityMeasure M.P] {K n₀ : ℝ}
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : M.IsPricingMeasure T Q)
    (hu : ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν)
    (hN : ∀ ω, M.numeraire 0 ω = n₀) (hK : 0 ≤ K) :
    let c := europeanCall K T
    ∃ X, IsAdmissibleGain (M.intervalFiltration T) M.P (M.continuousGains T) X ∧
      X ⊤ =ᵐ[M.P] (fun ω ↦ M.deflator T ω * max (M.asset () T ω - K) 0 - M.price Q c) ∧
      ∀ R, M.IsPricingMeasure T R →
        Martingale (fun t ω ↦ M.price Q c + X t ω) (M.intervalFiltration T) R ∧
        ∀ t : Icc 0 T, (fun ω ↦ M.deflator t ω * M.priceAt R t c ω) =ᵐ[R]
          (fun ω ↦ M.price Q c + X t ω) := by
  have hfix : (europeanCall K T).FixedDated := by simp [europeanCall, Contract.FixedDated]
  have hobs : ∀ p ∈ (europeanCall K T).obsList, p.2 ≤ T := by
    simp [europeanCall, europeanCallPayoff, Contract.obsList, Payoff.obsList]
  have hd : ∀ t ∈ (europeanCall K T).dates, t ≤ T := by simp [europeanCall, Contract.dates]
  have h := hQ.replicates_contract_of_bddBelow hc hu (b := 0) hfix hobs hd
  simp only [pathPV_europeanCall, scenarioAt] at h
  refine h (ae_of_all _ fun ω ↦ mul_nonneg (M.deflator_pos T ω).le (le_max_right _ _)) ?_
  have hi := hQ.integrable_deflator_mul_asset hN ()
  have hm : Measurable (fun ω ↦ M.deflator T ω * max (M.asset () T ω - K) 0) :=
    (M.measurable_deflator T).mul
      (((M.measurable_asset () T).sub measurable_const).max measurable_const)
  refine hi.norm.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hp := (M.deflator_pos T ω).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (le_max_right _ _)),
    mul_max_of_nonneg _ _ hp, mul_zero]
  exact max_le ((mul_le_mul_of_nonneg_left (sub_le_self _ hK) hp).trans (le_abs_self _))
    (abs_nonneg _)

end MathFinLib.Market
