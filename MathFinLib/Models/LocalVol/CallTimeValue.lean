/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.LocalVol.MarketCallSurface
public import MathFinLib.Probability.Martingales.LocalTime.ItoTanaka

/-!
# The time value of a call is half the mean local time at the strike

Let the forward price `F` be a continuous martingale under a pricing measure, with the local time
`L`, and let `C (T, K) = E (F_T - K)⁺` be the call surface (`Dupire.callSurface`). Tanaka's formula
gives

`C (T, K) - C (0, K) = ½ E L^K_T`.

The left side is the time value of the call: its price above the mean `E (F_0 - K)⁺` of the
intrinsic value. So a call has time value only through the local time of the price at the strike.
Dupire's equation in the module
`Models/LocalVol/Dupire` is the statement on the derivative in `T`, tested against smooth functions
of the strike; the equation here holds at every strike, for every continuous martingale, and needs
no volatility.

**The stop-loss start-gain strategy** holds one unit forward while `F > K` and nothing while
`F ≤ K`, and starts with the intrinsic value `(F_0 - K)⁺`. Its value is short of the payoff
`(F_T - K)⁺` by `½ L^K_T`, and the mean of the shortfall is the time value.

**Convex payoffs.** For a convex payoff `f` with `f (F_T)` integrable, the time value
`E f (F_T) - E f (F_0)` is the integral of the time values of the calls against the second
derivative measure of `f`. This is an identity of means, the expected form of the
static replication by calls; `f` need not be differentiable.

**In a market** with unit numéraire, a continuous asset and a pricing measure `Q` up to `T`, the
price of the call less the mean of its intrinsic value is half the mean local time at the strike of
the asset frozen at `T`.

Prices are forward prices: there is no interest. The measure is finite and the filtration complete.

## Main definitions

* `Dupire.stopLossWealth`: the wealth of the stop-loss start-gain strategy.

## Main results

* `Dupire.callSurface_sub_eq_integral_localTime`: `C (T, K) - C (0, K) = ½ E L^K_T`.
* `Dupire.payoff_sub_stopLossWealth`: the strategy is short of the payoff by `½ L^K_t`.
* `Dupire.integral_payoff_sub_stopLossWealth`: the mean of the shortfall is the time value.
* `Dupire.integral_convex_sub_eq`: the time value of a convex payoff.
* `Market.IsPricingMeasure.exists_isLocalTime`: the asset of a market, frozen at `T`, has a local
  time.
* `Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime`: the time value of a call
  in a market.

## References

* [P. Carr and R. Jarrow, *The stop-loss start-gain paradox and option valuation: a new
  decomposition into intrinsic and time value*][CarrJarrow1990]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  chapter 3

## Tags

call option, time value, intrinsic value, local time, Tanaka's formula, stop-loss start-gain
strategy, static replication, MSC 91G20, MSC 60H05, MSC 60J55, JEL G13
-/

@[expose] public section

namespace MathFinLib.Dupire

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {F : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}

/-- The wealth of the **stop-loss start-gain strategy**: the intrinsic value `(F_0 - K)⁺` at time
zero and the gains from one unit forward while the price `F` is above the strike `K`. -/
noncomputable def stopLossWealth (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (F : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (F 0 ω - K) 0 + stochInt 𝓕 P F ({z | K < F z.1 z.2}.indicator 1) t ω

/-- **The shortfall of the stop-loss start-gain strategy is one half of the local time at the
strike**, for every price with a local time. -/
theorem payoff_sub_stopLossWealth (h : IsLocalTime 𝓕 P F L) (K : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, max (F t ω - K) 0 - stopLossWealth 𝓕 P F K t ω = L K t ω / 2 := by
  filter_upwards [h.tanaka K] with ω hω t
  rw [hω t, stopLossWealth]
  ring

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **The time value of a call is half the mean local time at the strike**: for a continuous
martingale `F` with the local time `L`, a finite measure and a complete filtration,
`C (T, K) - C (0, K) = ½ E L^K_T`. -/
theorem callSurface_sub_eq_integral_localTime (h : IsLocalTime 𝓕 P F L) (hF : Martingale F 𝓕 P)
    (hFc : ∀ ω, Continuous (F · ω)) (T : ℝ≥0) (K : ℝ) :
    callSurface P F T K - callSurface P F 0 K = (∫ ω, L K T ω ∂P) / 2 := by
  rw [(h.integral_eq_of_martingale hF hFc K T).2]
  simp only [callSurface, Real.toNNReal_coe, Real.toNNReal_zero]
  ring

/-- **The mean shortfall of the stop-loss start-gain strategy is the time value of the call**, for a
continuous martingale `F`, a finite measure and a complete filtration. -/
theorem integral_payoff_sub_stopLossWealth (hF : Martingale F 𝓕 P)
    (hFc : ∀ ω, Continuous (F · ω)) (T : ℝ≥0) (K : ℝ) :
    ∫ ω, (max (F T ω - K) 0 - stopLossWealth 𝓕 P F K T ω) ∂P
      = callSurface P F T K - callSurface P F 0 K := by
  have hc (ω : Ω) := (hFc ω).isCadlag
  obtain ⟨L, hL, -⟩ := (isSemimartingale_of_isLocalMartingale (.of_prop ⟨hF, hc⟩)
    hF.stronglyAdapted hc).exists_isLocalTime hFc
  rw [callSurface_sub_eq_integral_localTime hL hF hFc, ← integral_div]
  exact integral_congr_ae ((payoff_sub_stopLossWealth hL K).mono fun ω hω ↦ hω T)

/-- **The time value of a convex payoff** is the integral of the time values of the calls against
its second derivative measure: for a continuous martingale `F`, a finite measure, a complete
filtration and a convex `f` with `f (F_T)` integrable,
`E f (F_T) - E f (F_0) = ∫ (C (T, K) - C (0, K)) f'' (dK)`. -/
theorem integral_convex_sub_eq (hF : Martingale F 𝓕 P) (hFc : ∀ ω, Continuous (F · ω))
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {T : ℝ≥0} (hi : Integrable (fun ω ↦ f (F T ω)) P) :
    Integrable (fun K ↦ callSurface P F T K - callSurface P F 0 K) hf.secondDerivMeasure ∧
      ∫ ω, f (F T ω) ∂P - ∫ ω, f (F 0 ω) ∂P
        = ∫ K, (callSurface P F T K - callSurface P F 0 K) ∂hf.secondDerivMeasure := by
  have hc (ω : Ω) := (hFc ω).isCadlag
  have hFs := isSemimartingale_of_isLocalMartingale (.of_prop ⟨hF, hc⟩) hF.stronglyAdapted hc
  obtain ⟨L, hL, -⟩ := hFs.exists_isLocalTime hFc
  obtain ⟨h1, h2⟩ := hL.integral_integral_eq_of_martingale hF hFc hf hi
  have hp : Integrable (fun p : Ω × ℝ ↦ L p.2 T p.1) (P.prod hf.secondDerivMeasure) := by
    refine (integrable_prod_iff ((hL.measurable T).comp measurable_swap).aestronglyMeasurable).2
      ⟨(hL.ito_tanaka_meyer hFs hFc hf).mono fun ω hω ↦ (hω T).1, ?_⟩
    refine h1.congr (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun K ↦ ?_))
    exact (Real.norm_of_nonneg ((hL.increasing K).nonneg T ω)).symm
  simp only [callSurface_sub_eq_integral_localTime hL hF hFc]
  refine ⟨hp.swap.integral_prod_left.div_const 2, ?_⟩
  rw [integral_div, ← integral_integral_swap hp, h2]
  ring

end MathFinLib.Dupire

namespace MathFinLib.Market

open MeasureTheory ProbabilityTheory Contracts
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- With unit numéraire the asset frozen at `T` is a martingale. -/
private theorem IsPricingMeasure.martingale_frozen (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket 0) : Martingale (fun t ↦ M.asset () (min t T)) M.𝓕 Q := by
  have e : M.deflated () = M.asset () := by
    ext t ω
    simp [deflated, hN.numeraire_eq]
  simpa only [e] using hQ.martingale ()

/-- In a market with unit numéraire and a continuous asset, the asset frozen at `T` has a local time
under every pricing measure up to `T` for which the filtration is complete. -/
theorem IsPricingMeasure.exists_isLocalTime (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0)
    [M.𝓕.IsComplete Q] (hSc : ∀ ω, Continuous (M.asset () · ω)) :
    ∃ L, IsLocalTime M.𝓕 Q (fun t ↦ M.asset () (min t T)) L := by
  have := hQ.isProb
  have hS := hQ.martingale_frozen hN
  have hc (ω : Ω) : Continuous fun t ↦ M.asset () (min t T) ω :=
    (hSc ω).comp (continuous_id.min continuous_const)
  obtain ⟨L, hL, -⟩ := (isSemimartingale_of_isLocalMartingale
    (.of_prop ⟨hS, fun ω ↦ (hc ω).isCadlag⟩) hS.stronglyAdapted
      fun ω ↦ (hc ω).isCadlag).exists_isLocalTime hc
  exact ⟨L, hL⟩

/-- **The time value of a call in a market.** In a market with unit numéraire and a continuous
asset, let `Q` be a pricing measure up to `T` for which the filtration is complete, and let `L` be
the local time under `Q` of the asset frozen at `T`. Then `L^K_T` is integrable, and the price of
the call with the strike `K` and the maturity `T`, less the mean of the intrinsic value
`(S_0 - K)⁺`, is `½ E_Q L^K_T`. -/
theorem IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0) [M.𝓕.IsComplete Q]
    (hSc : ∀ ω, Continuous (M.asset () · ω)) {L : ℝ → ℝ≥0 → Ω → ℝ}
    (h : IsLocalTime M.𝓕 Q (fun t ↦ M.asset () (min t T)) L) (K : ℝ) :
    Integrable (L K T) Q ∧ M.price Q (europeanCall K T) - ∫ ω, max (M.asset () 0 ω - K) 0 ∂Q
      = (∫ ω, L K T ω ∂Q) / 2 := by
  have := hQ.isProb
  have hS := hQ.martingale_frozen hN
  have hc (ω : Ω) : Continuous fun t ↦ M.asset () (min t T) ω :=
    (hSc ω).comp (continuous_id.min continuous_const)
  refine ⟨(h.integral_eq_of_martingale hS hc K T).1, ?_⟩
  rw [price_europeanCall_eq_callSurface hN,
    ← Dupire.callSurface_sub_eq_integral_localTime h hS hc T K]
  simp [Dupire.callSurface]

end MathFinLib.Market
