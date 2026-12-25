/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.Claims

/-!
# Calibrating a family of static prices in a continuous market

A single equivalent law must price all statically traded claims, even when
their index set is infinite. Portfolios take finite linear combinations
of net payoffs and terminal trading gains. The test excludes nonzero
nonnegative payoffs from the Fatou closure of the resulting lower set.
The static positions are taken at the outset. There is no dynamic trading
in the added claims and no entropy constraint on the law.

Under NFLVR the quotes for one bounded claim are either its unique replication
cost or the open interval between the infimum and supremum of valuations. The same price
test applies to the market's cashflow interpreter.

## Main results

* `exists_localMartingaleLaw_with_prices_iff` tests a family of quotes simultaneously.
* `issuePrices_eq_localMartingaleValues` identifies precisely the quotes passing the test.
* `Market.exists_isPricingMeasure_with_prices_iff` calibrates `Market.price` jointly.
* `Market.isLeast_superhedge_sSup_price` gives the minimum capital to cover a claim.
* `Market.prices_eq_Ioo_of_not_replicable` gives every possible price of a nonreplicable claim.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

calibration, static trading, pricing measure, superhedging, JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib.Contracts
open scoped ENNReal NNReal

namespace MathFinLib

section

variable {Ω I J κ : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] [TopologicalSpace I] [OrderTopology I] [SecondCountableTopology I]
    [DenselyOrdered I] {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω))

include ha hc

/-- One equivalent local martingale law prices all the additional claims exactly
when adding their net payoffs preserves absence of a free lunch in the Fatou closure. -/
theorem exists_localMartingaleLaw_with_prices_iff {F : κ → Ω → ℝ}
    (hf : ∀ k, MemLp (F k) ∞ P) (p : κ → ℝ) :
    (∃ Q ∈ localMartingaleLaws 𝓕 P S, ∀ k, (∫ ω, F k ω ∂Q) = p k) ↔
    NoFreeLunchWithQuotes (terminalSpace P (localizedGains 𝓕 S))
      (fun k ↦ (hf k).toLp _) p := by
  rw [← exists_equivalent_probability_with_prices_iff]
  refine exists_congr fun Q ↦ ?_
  rw [mem_localMartingaleLaws_iff, and_assoc, and_assoc, and_assoc]
  refine and_congr_right fun hQ ↦ and_congr_right fun hr ↦ and_congr_right fun _ ↦ ?_
  refine and_congr (integral_zero_localizedGains_iff hr ha hc).symm ?_
  exact forall_congr' fun k ↦ by rw [integral_congr_ae (hr.ae_eq (hf k).coeFn_toLp)]

/-- For a single static claim the quotes passing the test are precisely
the expectations under equivalent local martingale laws. -/
theorem issuePrices_eq_localMartingaleValues {f : Ω → ℝ} (hf : MemLp f ∞ P) :
    {a | NoFreeLunchWithQuotes (terminalSpace P (localizedGains 𝓕 S))
      (fun _ : Unit ↦ hf.toLp f) (fun _ ↦ a)} = localMartingaleValues 𝓕 P S f := by
  ext a
  simpa only [mem_ofPred_eq, localMartingaleValues, mem_image, forall_const] using
    (exists_localMartingaleLaw_with_prices_iff ha hc (fun _ : Unit ↦ hf) (fun _ ↦ a)).symm

end

namespace Market

variable {ι Ω C κ : Type*} [HasCashflows ι C] {m : MeasurableSpace Ω}
    {M : Market ι Ω} {T : ℝ≥0} [IsProbabilityMeasure M.P]
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hb : ∀ i, ∃ B : ℝ, ∀ᵐ ω ∂M.P, ∀ t ≤ T, ‖M.deflated i t ω‖ ≤ B)

include hc hb

/-- **Simultaneous calibration of market prices.** Each discounted cashflow sum
must be bounded and measurable by the horizon. One pricing measure must explain
every quote. -/
theorem exists_isPricingMeasure_with_prices_iff (c : κ → C) (p : κ → ℝ) :
    let F := fun k ω ↦ HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) (c k)
    (∀ k, Measurable[M.𝓕 T] (F k)) → ∀ hf : ∀ k, MemLp (F k) ∞ M.P,
    (∃ Q, M.IsPricingMeasure T Q ∧ ∀ k, M.price Q (c k) = p k) ↔
    NoFreeLunchWithQuotes (terminalSpace M.P (M.continuousGains T))
      (fun k ↦ (hf k).toLp _) p := by
  intro F hm hf
  let g := fun (Q : Measure Ω) k ↦ ∫ ω, F k ω ∂Q
  have he : g '' M.localPricingLaws T = g '' {Q | M.IsPricingMeasure T Q} := by
    apply image_localPricingLaws_eq hc hb
    intro Q R e
    funext k
    dsimp only [g]
    exact (hm k).stronglyMeasurable.integral_eq_of_trim_eq e
  refine Iff.trans ?_ (exists_localMartingaleLaw_with_prices_iff
    (M.stronglyAdapted_interval T)
    (fun i ω ↦ continuousOn_iff_continuous_domRestrict.mp (hc i ω)) hf p)
  simpa only [mem_image, mem_ofPred_eq, funext_iff] using! (Set.ext_iff.mp he p).symm

variable (hn : NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T))
    (c : C)

include hn

/-- The least capital to cover the aggregate present value of the payments
is the supremum of the claim's market prices. -/
theorem isLeast_superhedge_sSup_price :
    let H := fun ω ↦ HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c
    Measurable[M.𝓕 T] H → MemLp H ∞ M.P →
    IsLeast {b : ℝ | Covered (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ H ω - b)} (sSup ((fun Q ↦ M.price Q c) '' {Q | M.IsPricingMeasure T Q})) := by
  intro H hm hf
  have h := isLeast_superhedge_sSup (M.stronglyAdapted_interval T)
    (fun i ω ↦ continuousOn_iff_continuous_domRestrict.mp (hc i ω)) hn hf
  rw [localMartingaleValues_eq_pricingMeasures hc hb hm] at h
  exact h

omit hb hn in
/-- With continuous deflated assets and at least one pricing measure, a bounded
discounted aggregate measurable at maturity admits bounded replication at a
given capital exactly when every pricing measure assigns it that price. -/
theorem boundedReplication_iff_price_eq (hex : ∃ Q, M.IsPricingMeasure T Q) {a : ℝ} :
    let H := fun ω ↦ HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c
    Measurable[M.𝓕 T] H → MemLp H ∞ M.P →
    (BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ H ω - a) ↔ ∀ Q, M.IsPricingMeasure T Q → M.price Q c = a) := by
  intro H hm hf
  exact boundedReplication_iff_pricingMeasures hc hex hm hf

/-- **Prices of a nonreplicable claim.** The endpoints of the price interval
are excluded and every interior quote is the price under some pricing measure. -/
theorem prices_eq_Ioo_of_not_replicable :
    let H := fun ω ↦ HasCashflows.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) c
    Measurable[M.𝓕 T] H → MemLp H ∞ M.P →
    (¬ ∃ a : ℝ, BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ H ω - a)) →
    let V := (fun Q ↦ M.price Q c) '' {Q | M.IsPricingMeasure T Q}
    V = Ioo (sInf V) (sSup V) := by
  intro H hm hf hnr
  have h := localMartingaleValues_eq_Ioo_of_not_replicable (M.stronglyAdapted_interval T)
    (fun i ω ↦ continuousOn_iff_continuous_domRestrict.mp (hc i ω)) hn hf hnr
  rw [localMartingaleValues_eq_pricingMeasures hc hb hm] at h
  exact h

end Market

end MathFinLib
