/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.BondPrice
public import MathFinLib.Probability.Brownian.SDE.LipschitzMarkov

/-!
# Prices in a market whose state solves a Lipschitz equation

In a short-rate model or in a local volatility model the market is a function of a state `X` that
solves `dX = b(t, X) dt + σ(t, X) dB`. A desk then computes the price at a later date `s` as a
function of `X s`: one table over the states, whatever the path to `s` was. For Lipschitz
coefficients this file proves that the market price at `s` (`Market.priceAt`, the conditional
expectation given `𝓕 s`) is such a function, and says which one: it is the value of the contract
(`Contract.value`) for the solution started at `X s`.

The function of `x` is the value for the solution that is at `x` at `s`. The theorems are almost
sure statements, so it is the price for almost every `x` under the law of `X s`. For an `x` from
which the cash flows are not integrable it is `0`, Lean's value of the integral.

Only cash flows from `s` on are covered: what the contract reads and the discounting from `s` to
its payment dates are functions of the path after `s`. For a contract that has paid or has read a
price before `s`, the price at `s` depends on that past as well.

As in `Pricing/DiffusionMarket.lean`, `Q` is any probability measure under which `X` solves the
equation. The price is a price in the financial sense if `Q` is a pricing measure of the market,
which is not assumed and not proved.

## Main results

* `Market.priceAt_ae_eq_value_solutionKernel`: the price at `s` is a function of `X s`, for assets
  and discount factors that are functions of the path after `s`.
* `Market.priceAt_ae_eq_value_of_bankAccount`: the case where the assets are functions of time and
  state and the numéraire is a bank account whose rate is a function of time and state.
* `Market.bondPrice_ae_eq_integral_solutionKernel`: the zero-coupon bond in such a market.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  sec. 3.2
* [B. Oksendal, *Stochastic Differential Equations*][Oksendal2003], Theorem 7.1.2

## Tags

pricing functional, Markov property, state variable, short-rate model, zero-coupon bond, local
volatility, MSC 91G20, MSC 91G30, MSC 60J60, JEL G12, JEL G13
-/

@[expose] public section

open MeasureTheory MathFinLib.Contracts Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoIntegralL2 (timeMeasure setIntegral_timeMeasure_add_left)
open scoped NNReal

namespace MathFinLib.Market

variable {ι κ J Ω : Type*} [Fintype ι] [Fintype J] {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
  [IsProbabilityMeasure Q] {M : Market κ Ω} {b : ℝ≥0 → (ι → ℝ) → ι → ℝ}
  {σ : ℝ≥0 → (ι → ℝ) → ι → J → ℝ} {B : J → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B M.𝓕 Q}
  {X : Ω → C(ℝ≥0, ι → ℝ)} {c : Contract κ}

/-- **The price at `s` is a function of the state at `s`.** Let the state `X` solve a Lipschitz
equation under `Q` on the filtration of the market. Let the contract pay at fixed dates, let the
prices it reads be measurable functions `S` of the path of `X` after `s`, and let the ratios
`N_s / N_t` of the numéraire at its payment dates be measurable functions `D t` of that path. If the
deflated cash flows are integrable, the price at `s` is the value of the contract under the law of
the solution from `X s`, for the coefficients moved by `s`. -/
theorem priceAt_ae_eq_value_solutionKernel (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) (s : ℝ≥0)
    {S : κ → ℝ≥0 → C(ℝ≥0, ι → ℝ) → ℝ} {D : ℝ≥0 → C(ℝ≥0, ι → ℝ) → ℝ}
    (hSm : ∀ i t, Measurable (S i t)) (hDm : ∀ t, Measurable (D t)) (hcf : c.FixedDated)
    (hS : ∀ p ∈ c.obsList, M.asset p.1 p.2 =ᵐ[Q] fun ω ↦ S p.1 p.2 (pathAfter s (X ω)))
    (hD : ∀ t ∈ c.dates, (fun ω ↦ M.numeraire s ω / M.numeraire t ω)
      =ᵐ[Q] fun ω ↦ D t (pathAfter s (X ω)))
    (hi : Integrable (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q) :
    M.priceAt Q s c =ᵐ[Q] fun ω ↦ c.value (solutionKernel (hc.shift s) (X ω s)) D S := by
  have h1 : (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) =ᵐ[Q] fun ω ↦
      c.pathPV (fun t ↦ M.deflator s ω * D t (pathAfter s (X ω)))
        fun i t ↦ S i t (pathAfter s (X ω)) := by
    have : Countable {p // p ∈ c.obsList} := c.obsList.finite_toSet.countable.to_subtype
    have : Countable {t // t ∈ c.dates} := c.dates.finite_toSet.countable.to_subtype
    filter_upwards [ae_all_iff.2 fun p : {p // p ∈ c.obsList} ↦ hS p.1 p.2,
      ae_all_iff.2 fun t : {t // t ∈ c.dates} ↦ hD t.1 t.2] with ω h2 h3
    refine c.pathPV_congr hcf (fun t ht ↦ ?_) fun p hp ↦ h2 ⟨p, hp⟩
    rw [← h3 ⟨t, ht⟩, deflator, deflator, div_mul_div_cancel₀ (M.numeraire_pos s ω).ne']
  have hG : Measurable fun p : ℝ × C(ℝ≥0, ι → ℝ) ↦
      c.pathPV (fun t ↦ p.1 * D t p.2) fun i t ↦ S i t p.2 :=
    Contract.measurable_pathPV hcf (fun t ↦ measurable_fst.mul ((hDm t).comp measurable_snd))
      fun i t ↦ (hSm i t).comp measurable_snd
  have h2 := (condExp_congr_ae (m := M.𝓕 s) h1).trans (hX.condExp_prodMk_pathAfter hc hBc s
    (M.stronglyMeasurable_deflator s).measurable hG.stronglyMeasurable (hi.congr h1))
  filter_upwards [h2] with ω h3
  rw [priceAt, h3, div_eq_iff (M.deflator_pos s ω).ne', mul_comm, Contract.value_eq_integral,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [Contract.pathPV, mul_assoc, List.sum_map_mul_left]
  rfl

/-- **The price at `s` in a model with a state-dependent rate.** Let the numéraire be the bank
account at the rate `ρ(t, X t)`, with `ρ` jointly measurable, and integrable in time along almost
every path of `X`. Let the contract pay at fixed dates `t ≥ s` and read only the prices
`a i t (X t)` with `a i t` measurable and `t ≥ s`. If the deflated cash flows are integrable, the
price at `s` is the value of the contract for the solution from `X s`, discounted at the rate along
its own path. -/
theorem priceAt_ae_eq_value_of_bankAccount (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X) {s : ℝ≥0}
    {ρ : ℝ≥0 → (ι → ℝ) → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρi : ∀ᵐ ω ∂Q, ∀ t, IntegrableOn (fun u ↦ ρ u (X ω u)) (Ioc 0 t) timeMeasure)
    (hN : ∀ t, M.numeraire t =ᵐ[Q] fun ω ↦ Real.exp (∫ u in Ioc 0 t, ρ u (X ω u) ∂timeMeasure))
    {a : κ → ℝ≥0 → (ι → ℝ) → ℝ} (ha : ∀ i t, Measurable (a i t)) (hcf : c.FixedDated)
    (hS : ∀ p ∈ c.obsList, s ≤ p.2 ∧ M.asset p.1 p.2 =ᵐ[Q] fun ω ↦ a p.1 p.2 (X ω p.2))
    (hcs : ∀ t ∈ c.dates, s ≤ t)
    (hi : Integrable (fun ω ↦ c.pathPV (fun t ↦ M.deflator t ω) (scenarioAt M.asset ω)) Q) :
    M.priceAt Q s c =ᵐ[Q] fun ω ↦ c.value (solutionKernel (hc.shift s) (X ω s))
      (fun t w ↦ Real.exp (-∫ u in Ioc 0 (t - s), ρ (s + u) (w u) ∂timeMeasure))
      fun i t w ↦ a i t (w (t - s)) := by
  refine priceAt_ae_eq_value_solutionKernel hc hBc hX s
    (fun i t ↦ (ha i t).comp (ContinuousMap.measurable_eval _)) (fun t ↦ ?_) hcf (fun p hp ↦ ?_)
    (fun t ht ↦ ?_) hi
  · have h1 : Measurable fun p : C(ℝ≥0, ι → ℝ) × ℝ≥0 ↦ ρ (s + p.2) (p.1 p.2) :=
      hρ.comp (((measurable_const_add s).comp measurable_snd).prodMk
        (ContinuousEval.continuous_eval).measurable)
    exact Real.measurable_exp.comp h1.stronglyMeasurable.integral_prod_right.measurable.neg
  · filter_upwards [(hS p hp).2] with ω hω
    rw [hω, pathAfter_apply, add_tsub_cancel_of_le (hS p hp).1]
  · filter_upwards [hN s, hN t, hρi] with ω h1 h2 h3
    have h4 := setIntegral_timeMeasure_add_left (r := s) (t := t - s)
      (f := fun u ↦ ρ u (X ω u)) (h3 _)
    rw [add_tsub_cancel_of_le (hcs t ht)] at h4
    simp only [pathAfter_apply]
    rw [h1, h2, h4, ← Real.exp_sub, neg_sub]

/-- **The zero-coupon bond price is a function of the state.** With the numéraire as in
`priceAt_ae_eq_value_of_bankAccount` and an integrable discount factor, for `s ≤ T`

`P(s, T) = ∫ exp (-∫₀^{T - s} ρ(s + u, w u) du) dκ(w)`,

with `κ` the law of the solution from `X s`, for the coefficients moved by `s`. -/
theorem bondPrice_ae_eq_integral_solutionKernel (hc : IsLipschitzCoeff b σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hX : SolvesSDE hB b σ X)
    {ρ : ℝ≥0 → (ι → ℝ) → ℝ} (hρ : Measurable (Function.uncurry ρ))
    (hρi : ∀ᵐ ω ∂Q, ∀ t, IntegrableOn (fun u ↦ ρ u (X ω u)) (Ioc 0 t) timeMeasure)
    (hN : ∀ t, M.numeraire t =ᵐ[Q] fun ω ↦ Real.exp (∫ u in Ioc 0 t, ρ u (X ω u) ∂timeMeasure))
    {s T : ℝ≥0} (hsT : s ≤ T) (hi : Integrable (M.deflator T) Q) :
    bondPrice Q M.𝓕 M.deflator s T =ᵐ[Q] fun ω ↦
      ∫ w, Real.exp (-∫ u in Ioc 0 (T - s), ρ (s + u) (w u) ∂timeMeasure)
        ∂(solutionKernel (hc.shift s) (X ω s)) := by
  rw [bondPrice_deflator_eq_priceAt]
  refine (priceAt_ae_eq_value_of_bankAccount hc hBc hX hρ hρi hN
    (c := zeroCouponBond T) (a := fun _ _ _ ↦ 0)
    (fun _ _ ↦ measurable_const) trivial (by simp [Contract.obsList, Payoff.obsList])
    (by simpa [Contract.dates] using hsT) (by simpa only [pathPV_zeroCouponBond] using hi)).trans
    (ae_of_all _ fun ω ↦ ?_)
  simp [Contract.value_pay, Payoff.eval]

end MathFinLib.Market
