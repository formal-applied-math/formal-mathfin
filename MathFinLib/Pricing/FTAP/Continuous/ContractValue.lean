/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.Claims
public import MathFinLib.Contracts.Adapted

/-!
# Replication and the price process of a fixed-dated contract

The library evaluates a contract's discounted cash flows by `Market.price`
and conditions their present value at each date in `Market.priceAt`.
A bounded replication of that present value gives one adapted process with
almost surely continuous paths. Under any pricing measure and at each fixed
date it agrees almost surely with the contract's deflated price. The null
event for this equality may depend on the date and on the measure.

## Main results

* `Market.IsPricingMeasure.replicates_contract` identifies the replicating cost for a
  bounded discounted contract with a unique terminal pricing law.
* `Market.exists_priceAt_of_boundedReplication` gives one version of the deflated price
  process for every pricing measure, even when the law is not unique.

## References

* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

contract pricing, martingale representation, cumulative cash flows, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathFinLib.Contracts
open scoped NNReal ENNReal

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0}
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))

include hc

/-- A martingale for all local pricing laws is also a martingale for
every pricing measure on the interval. Only terminal events matter. -/
theorem IsPricingMeasure.martingale_of_localPricingLaws [IsFiniteMeasure M.P]
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) {V : Icc 0 T → Ω → ℝ}
    (hm : ∀ R ∈ M.localPricingLaws T, Martingale V (M.intervalFiltration T) R) :
    Martingale V (M.intervalFiltration T) Q := by
  obtain ⟨R, hR, he⟩ := hQ.exists_mem_localPricingLaws hc
  have := hQ.isProb
  have := hR.1.isProb
  have hu := martingale_min_of_trim_eq (𝓕 := M.intervalFiltration T) (ν := Q)
    (T := ⊤) he (martingale_min_of_martingale (hm R hR) ⊤)
  simpa only [min_eq_left le_top] using hu

omit hc in
/-- A martingale ending in a terminally measurable payoff gives a version of
its conditional value, even if equivalence holds only through maturity. -/
theorem IsPricingMeasure.condExp_of_martingale
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q) {V : Icc 0 T → Ω → ℝ}
    (hvQ : Martingale V (M.intervalFiltration T) Q)
    {f : Ω → ℝ} (hf : Measurable[M.𝓕 T] f) (htop : V ⊤ =ᵐ[M.P] f) (t : Icc 0 T) :
    Q[f | M.𝓕 t] =ᵐ[Q] V t := by
  have := hQ.isProb
  have heq : V ⊤ =ᵐ[Q] f := ae_eq_of_ae_eq_trim (hQ.ac.ae_eq
    (ae_eq_trim_of_measurable (M.𝓕.le T) (hvQ.stronglyAdapted ⊤).measurable hf htop))
  exact (condExp_congr_ae heq.symm).trans (hvQ.2 t ⊤ le_top)

/-- A hedge supplies the same adapted version of the deflated value for
all pricing laws. The terminal payment is only required to be known by `T`. -/
theorem exists_value_process_of_boundedReplication [IsFiniteMeasure M.P] {a : ℝ}
    {f : Ω → ℝ} (hf : Measurable[M.𝓕 T] f)
    (hr : BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ f ω - a)) :
    ∃ V : Icc 0 T → Ω → ℝ, StronglyAdapted (M.intervalFiltration T) V ∧
      V ⊥ = (fun _ ↦ a) ∧ V ⊤ =ᵐ[M.P] f ∧
      (∀ᵐ ω ∂M.P, Continuous (fun t ↦ V t ω)) ∧
      ∀ Q, M.IsPricingMeasure T Q → Martingale V (M.intervalFiltration T) Q ∧
        ∀ t : Icc 0 T, Q[f | M.𝓕 t] =ᵐ[Q] V t := by
  have hc' (i : ι) (ω : Ω) : Continuous (fun t : Icc 0 T ↦ M.deflated i t ω) :=
    continuousOn_iff_continuous_domRestrict.mp (hc i ω)
  have ha := M.stronglyAdapted_interval T
  have hg := isStableProcessSpace_localizedGains ha hc'
  obtain ⟨X, hx, h₁, hmart⟩ := hr.exists_martingale hg
  let V := (fun _ _ ↦ a) + X
  have hadV : StronglyAdapted (M.intervalFiltration T) V :=
    (stronglyAdapted_const _ a).add hx.adapted
  have htop : V ⊤ =ᵐ[M.P] f := by
    filter_upwards [h₁] with ω hw
    change a + X ⊤ ω = f ω
    rw [hw, add_sub_cancel]
  refine ⟨V, hadV, by simp [V, hx.start], htop,
    (hx.continuous hg).mono fun _ hw ↦ continuous_const.add hw, fun Q hQ ↦ ?_⟩
  have hvQ : Martingale V (M.intervalFiltration T) Q := by
    apply hQ.martingale_of_localPricingLaws hc
    intro R hR
    have := hR.1.isProb
    exact (martingale_const _ _ a).add (hmart R hR.1.isProb hR.1.ac
      ((integral_zero_localizedGains_iff hR.1.ac ha hc').mpr hR.2))
  exact ⟨hvQ, hQ.condExp_of_martingale hvQ hf htop⟩

variable {c : Contract ι} (hfix : c.FixedDated)
    (hobs : ∀ p ∈ c.obsList, p.2 ≤ T) (hdates : ∀ t ∈ c.dates, t ≤ T)

include hfix hobs hdates

omit hc in
/-- A fixed-dated contract with all observations and payments up to `T`
has a present value measurable at `T`. -/
lemma measurable_contractPV (M : Market ι Ω) :
    Measurable[M.𝓕 T] (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) :=
  Contract.measurable_pathPV_of_le (𝓕 := M.𝓕) hfix
    (fun t ↦ (M.stronglyMeasurable_deflator t).measurable)
    (fun i t ↦ (M.asset_adapted i t).measurable) hobs hdates

omit hc in
/-- Agreement on terminal events suffices to compare the values of a fixed-dated
contract whose observations and payments are known by the horizon. Both integrals
are zero off integrability. Financial prices require pricing measures and
integrable discounted payments. -/
theorem price_contract_eq_of_trim_eq (M : Market ι Ω) {Q R : Measure Ω}
    (h : Q.trim (M.𝓕.le T) = R.trim (M.𝓕.le T)) :
    M.price Q c = M.price R c := by
  have hm := (M.measurable_contractPV hfix hobs hdates).stronglyMeasurable
  exact hm.integral_eq_of_trim_eq h

omit hc in
/-- Agreement on the information at maturity gives agreement of conditional
prices at each earlier date. The nonintegrable case gives zero under both laws. -/
theorem priceAt_contract_eq_of_trim_eq (M : Market ι Ω) {Q R : Measure Ω}
    [IsFiniteMeasure Q] [IsFiniteMeasure R] {t : ℝ≥0} (ht : t ≤ T)
    (h : Q.trim (M.𝓕.le T) = R.trim (M.𝓕.le T)) :
    M.priceAt Q t c =ᵐ[R] M.priceAt R t c := by
  let H (ω) := c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
  have hm := (M.measurable_contractPV hfix hobs hdates).stronglyMeasurable
  have he : Q[H | M.𝓕 t] =ᵐ[R] R[H | M.𝓕 t] := by
    by_cases hi : Integrable H Q
    · have hv : Martingale (fun u ↦ Q[H | M.𝓕 u]) M.𝓕 Q :=
        c.value_process_martingale M.deflator M.asset
      have hp := martingale_min_of_trim_eq (S := fun u ↦ Q[H | M.𝓕 u]) h
        (martingale_min_of_martingale hv T)
      have he' : Q[H | M.𝓕 t] =ᵐ[R] R[Q[H | M.𝓕 T] | M.𝓕 t] :=
        ((martingale_min_iff (S := fun u ↦ Q[H | M.𝓕 u])).mp hp).2.2 ht le_rfl
      rwa [condExp_of_stronglyMeasurable (M.𝓕.le T) hm hi] at he'
    · have hi' : ¬ Integrable H R := by
        intro hr
        apply hi
        refine integrable_of_integrable_trim (M.𝓕.le T) ?_
        rw [h]
        exact hr.trim _ hm
      rw [condExp_of_not_integrable hi, condExp_of_not_integrable hi']
  exact he.mono fun ω hw ↦ congrArg (· / M.deflator t ω) hw

/-- In a complete market a fixed-dated contract with bounded discounted
present value has a bounded hedge at its market price. This replicates
the terminal aggregate of discounted payments. -/
theorem IsPricingMeasure.replicates_contract [IsProbabilityMeasure M.P]
    {Q : Measure Ω} (hQ : M.IsPricingMeasure T Q)
    (hu : ∃! ν, ∃ R, M.IsPricingMeasure T R ∧ R.trim (M.𝓕.le T) = ν) :
    let H := fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)
    MemLp H ∞ M.P → Integrable H Q ∧
      BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
        (fun ω ↦ H ω - M.price Q c) := by
  intro H hH
  exact hQ.boundedReplication_of_unique hc (M.measurable_contractPV hfix hobs hdates) hH hu

/-- **A common deflated price process.** A replicable contract has an almost
surely continuous version of its deflated `priceAt` at every date, valid under
all pricing measures. No uniqueness assumption on the law is needed. -/
theorem exists_priceAt_of_boundedReplication [IsFiniteMeasure M.P] {a : ℝ}
    (hr : BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T)
      (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω) - a)) :
    ∃ V : Icc 0 T → Ω → ℝ, StronglyAdapted (M.intervalFiltration T) V ∧
      V ⊥ = (fun _ ↦ a) ∧ (∀ᵐ ω ∂M.P, Continuous (fun t ↦ V t ω)) ∧
      ∀ Q, M.IsPricingMeasure T Q → Martingale V (M.intervalFiltration T) Q ∧
        ∀ t : Icc 0 T, (fun ω ↦ M.deflator t ω * M.priceAt Q t c ω) =ᵐ[Q] V t := by
  obtain ⟨V, had, h₀, _, hpath, hv⟩ := exists_value_process_of_boundedReplication hc
    (M.measurable_contractPV hfix hobs hdates) hr
  refine ⟨V, had, h₀, hpath, fun Q hQ ↦ ⟨(hv Q hQ).1, fun t ↦ ?_⟩⟩
  refine Filter.EventuallyEq.trans ?_ ((hv Q hQ).2 t)
  filter_upwards with ω
  exact M.deflator_mul_priceAt _ _ _ ω

end MathFinLib.Market
