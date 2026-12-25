/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.TerminalClaim
public import MathFinLib.Pricing.FTAP.Continuous.PricingLaw
public import MathFinLib.Pricing.FTAP.Continuous.TerminalDuality

/-!
# Superhedging and replication of market claims

For continuous deflated prices with an almost sure bound per asset, the market's
pricing measures and the equivalent local martingale laws have the same restrictions
to terminal information. They need not agree as measures on the ambient space.

Consequently the local martingale duality and completeness theorems apply directly
to the prices of bounded claims known at maturity. Capital and payoffs below are
expressed in the same deflated units. Under uniqueness, the replication
results for individual claims require only continuity of the deflated
assets. The argument for unbounded assets is in `PricingLaw`.

## Main results

* `Market.isLeast_superhedge_iff_isLUB_pricingMeasures` equates the minimum cost
  with the least upper bound over `Market.IsPricingMeasure`.
* `Market.existsUnique_pricingLaw_iff_boundedReplication` is the second FTAP for
  the market's terminal information.
* `Market.IsPricingMeasure.replicates_terminalClaim` replicates a bounded deflated
  terminal payoff at its `Market.price` under uniqueness of the terminal law.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

pricing measure, superhedging, terminal information, second FTAP, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0}
    [IsProbabilityMeasure M.P]
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hb : ∀ i, ∃ C : ℝ, ∀ᵐ ω ∂M.P, ∀ t ≤ T, ‖M.deflated i t ω‖ ≤ C)

include hc hb

/-- The two classes of measures give the same values to every functional
depending only on their restrictions to the terminal information. -/
theorem image_localPricingLaws_eq {α : Type*} (g : Measure Ω → α)
    (hg : ∀ Q R : Measure Ω, Q.trim (M.𝓕.le T) = R.trim (M.𝓕.le T) → g Q = g R) :
    g '' M.localPricingLaws T = g '' {Q | M.IsPricingMeasure T Q} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    exact ⟨Q, isPricingMeasure_of_mem_localPricingLaws hQ hb, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨R, hR, he⟩ := IsPricingMeasure.exists_mem_localPricingLaws hc hQ
    exact ⟨R, hR, hg R Q he⟩

/-- The same integrals are obtained over the market's pricing measures.
They give valuations for integrable claims and are zero off integrability. -/
theorem localMartingaleValues_eq_pricingMeasures {f : Ω → ℝ} (hm : Measurable[M.𝓕 T] f) :
    localMartingaleValues (M.intervalFiltration T) M.P (fun i t ↦ M.deflated i t) f =
      (fun Q : Measure Ω ↦ ∫ ω, f ω ∂Q) '' {Q | M.IsPricingMeasure T Q} := by
  apply image_localPricingLaws_eq hc hb
  intro Q R he
  exact hm.stronglyMeasurable.integral_eq_of_trim_eq he

/-- **Second FTAP on the terminal σ-algebra.** A unique price law at maturity is
equivalent to NFLVR and exact bounded replication of all bounded terminal claims. -/
theorem existsUnique_pricingLaw_iff_boundedReplication :
    (∃! ν, ∃ Q, M.IsPricingMeasure T Q ∧ Q.trim (M.𝓕.le T) = ν) ↔
    NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T) ∧
    ∀ f : Ω → ℝ, Measurable[M.𝓕 T] f → MemLp f ∞ M.P → ∃ a : ℝ,
      BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
        (fun ω ↦ f ω - a) := by
  rw [existsUnique_pricingLaw_iff_replication hc,
    noFreeLunchVanishingRisk_iff_exists_isPricingMeasure hc hb]

variable (hn : NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T))
    {f : Ω → ℝ} (hm : Measurable[M.𝓕 T] f) (hf : MemLp f ∞ M.P) {a : ℝ}

include hn hm hf

/-- **The least cost of a superhedge** is the supremum of the claim's expectations
under the market's pricing measures. -/
theorem isLeast_superhedge_iff_isLUB_pricingMeasures :
    IsLeast {b : ℝ | Covered (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ f ω - b)} a ↔
    IsLUB ((fun Q : Measure Ω ↦ ∫ ω, f ω ∂Q) '' {Q | M.IsPricingMeasure T Q}) a := by
  rw [← localMartingaleValues_eq_pricingMeasures hc hb hm]
  exact isLeast_superhedge_iff_isLUB (M.stronglyAdapted_interval T)
    (fun i ω ↦ continuousOn_iff_continuous_domRestrict.mp (hc i ω)) hn hf

omit hn hb in
/-- In a complete market each pricing measure supplies the replicating capital
for every bounded terminal payoff. -/
theorem IsPricingMeasure.boundedReplication_of_unique {Q : Measure Ω}
    (hQ : M.IsPricingMeasure T Q)
    (hu : ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν) :
    Integrable f Q ∧ BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ f ω - ∫ ω', f ω' ∂Q) := by
  obtain ⟨hex, hr⟩ := (existsUnique_pricingLaw_iff_replication hc).mp hu
  obtain ⟨b, he⟩ := hr f hm hf
  obtain ⟨R, hR, htrim⟩ := hQ.exists_mem_localPricingLaws hc
  have := hR.1.isProb
  refine ⟨integrable_of_integrable_trim (M.𝓕.le T) ?_, ?_⟩
  · rw [← htrim]
    exact (hf.integrable_of_ac_top hR.1.ac).trim _ hm.stronglyMeasurable
  · rw [(boundedReplication_iff_pricingMeasures hc hex hm hf).mp he Q hQ]
    exact he

omit hn hb hm hf in
/-- **A terminal claim is replicated at its market price.** Only the discounted
payoff needs to be bounded. Uniqueness concerns events known at maturity. -/
theorem IsPricingMeasure.replicates_terminalClaim {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q)
    (hu : ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν)
    (c : Contracts.TerminalClaim ι) (ht : c.maturity = T) :
    let H := fun ω ↦ M.deflator c.maturity ω * c.payoff (fun i ↦ M.asset i c.maturity ω)
    MemLp H ∞ M.P → Integrable H Q ∧
      BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
        (fun ω ↦ H ω - M.price Q c) := by
  intro H hH
  have hm : Measurable[M.𝓕 T] H := by
    rw [← ht]
    exact M.measurable_deflated_terminalClaim c
  rw [price_terminalClaim]
  exact hQ.boundedReplication_of_unique hc hm hH hu

end MathFinLib.Market
