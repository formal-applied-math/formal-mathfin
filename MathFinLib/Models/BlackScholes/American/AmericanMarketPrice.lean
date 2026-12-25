/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.Completeness
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Pricing.AmericanPrice
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.IndependentIncrements
public import MathFinLib.Models.BlackScholes.American.Stopping.Bermudan.PricePhysicalUnits

/-!
# The Black–Scholes market's American put

The Black–Scholes market (`Models/BlackScholes/Market.lean`) is a `Market`, so it prices an
American exercise right by `Market.americanPrice`: the supremum, over the stopping rules of the
information of `W`, of the expected deflated exercise value. This file computes it for the put, at
every pricing measure, and finds the American put price of the free-boundary problem,
`K · canonicalPrice`.

Three steps chain. `Q` is the Girsanov pricing measure of the market price of risk `θ = (m − r)/σ`.
The driver `W_u + θ min(u, H)` (`girsanovDriver`) is a filtered pre-Brownian motion under `Q`, with
continuous paths wherever `W` has them.

* **The exercise value is the discounted payoff of the risk-neutral asset, path by path.** Up to
  `H`, the physical asset `S₀ exp((m − σ²/2)u + σW_u)` is `S₀ exp((r − σ²/2)u + σ(W_u + θu))`
  (`asset_market_eq_gbmValue`). So the deflated value of exercising a payoff of the spot is the
  discounted payoff of the risk-neutral asset of `girsanovDriver`, at every time and on every path
  (`exerciseValue_market`), with no null set to remove.
* **Every pricing measure gives the price that `Q` gives**
  (`americanPrice_eq_stoppingValue_of_isPricingMeasure`), because pricing measures agree on the
  information at the maturity (`trim_eq_of_isPricingMeasure`).
* **The American put value is law-invariant** (`americanPutValue_eq_brownianAmericanPut`): over any
  filtered pre-Brownian motion with continuous paths it is the canonical value
  `brownianAmericanPut`, which normalizes to `K · canonicalPrice`
  (`brownianAmericanPut_normalization`).

## Main results

* `asset_market_eq_gbmValue`: for `σ ≠ 0` and up to `H`, the physical asset is the risk-neutral
  asset driven by `girsanovDriver`, on every path.
* `exerciseValue_market`: for `σ ≠ 0` and up to `H`, the deflated value of exercising a payoff of
  the spot is the discounted payoff of the risk-neutral asset, on every path.
* `americanPrice_eq_stoppingValue_of_isPricingMeasure`: for `S₀, σ > 0`, continuous paths of `W` and
  a payoff continuous on `(0, ∞)`, the American price under every pricing measure is the value of
  stopping the discounted payoff of the risk-neutral asset.
* `americanPrice_market_europeanPutPayoff`: for `S₀, σ > 0`, continuous paths of `W` and any real
  strike and rate, the American price of the put in `BlackScholes.market` under every pricing
  measure up to `T` is `brownianAmericanPut K r 0 σ S₀ T`.
* `americanPrice_market_europeanPutPayoff_eq_canonicalPrice`: for `K, σ > 0` the Girsanov
  measure is a pricing measure up to `T`, and the price is `K · canonicalPrice` at the normalized
  rate `2r/σ²`, log-moneyness `log(S₀/K)` and normalized time `σ²T/2`.

## References

* [I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*][KaratzasShreve1998], §2.5
* [G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*][PeskirShiryaev2006]

## Tags

American put, Black–Scholes market, Girsanov measure, optimal stopping, law invariance,
continuous modification, MSC 91G20, MSC 60G40, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
open MathFinLib MathFinLib.BlackScholes.AmericanPut.Stopping
    MathFinLib.BlackScholes.AmericanPut.Boundary
  ItoIntegralL2

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

variable (hWmeas : ∀ t, Measurable (W t))

variable (hW : IsPreBrownianReal W μ)

omit [IsProbabilityMeasure μ] in
/-- **The physical asset is the risk-neutral asset of `B^θ`**, at every time up to the horizon `H`
and on every path: `S₀ exp((m − σ²/2)t + σW_t) = S₀ exp((r − σ²/2)t + σ(W_t + θt))` for
`θ = (m − r)/σ`. -/
theorem asset_market_eq_gbmValue {S_0 m r σ : ℝ} (hσ : σ ≠ 0) {H t : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).asset () t ω =
      gbmValue S_0 r σ t (girsanovDriver W ((m - r) / σ) H t ω) := by
  change S_0 * Real.exp ((m - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω) = _
  rw [gbmValue, girsanovDriver, min_eq_left ht]
  congr 2
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- **The deflated exercise value is the discounted payoff of the risk-neutral asset**, at every
time up to the horizon `H` and on every path (`asset_market_eq_gbmValue`), if exercise at the time
`t` pays `G` of the spot at `t`. -/
theorem exerciseValue_market {S_0 m r σ : ℝ} (hσ : σ ≠ 0) {g : ℝ≥0 → Payoff Unit} {G : ℝ → ℝ}
    {H t : ℝ≥0} (ht : t ≤ H) (hg : ∀ s : Scenario Unit, (g t).eval s = G (s () t)) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).exerciseValue g t ω =
      Real.exp (-r * t) * G (gbmValue S_0 r σ t (girsanovDriver W ((m - r) / σ) H t ω)) := by
  rw [Market.exerciseValue, deflator_market, hg]
  simp only [scenarioAt, asset_market_eq_gbmValue hWmeas hσ ht]

/-- **Every pricing measure of the Black–Scholes market gives an American claim the same price.**
Let `W` have continuous paths, `S₀ > 0` and `σ > 0`. Let exercise at a time `t ≤ T` pay `G` of the
spot at `t`, where `G` is continuous on `(0, ∞)`. Under every pricing measure up to `T` the American
price is the value of stopping the discounted payoff of the risk-neutral geometric Brownian motion.
Both sides are prices when the expected exercise values are integrable and bounded above, for
instance for bounded `G`. -/
theorem americanPrice_eq_stoppingValue_of_isPricingMeasure
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {S_0 m r σ : ℝ} {T : ℝ≥0} (hσ : 0 < σ) (hS : 0 < S_0)
    {g : ℝ≥0 → Payoff Unit} {G : ℝ → ℝ}
    (hg : ∀ t ≤ T, ∀ s : Scenario Unit, (g t).eval s = G (s () t))
    (hG : Continuous fun x ↦ G (Real.exp x)) {Q : Measure Ω}
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    (market μ hWmeas S_0 m r σ).americanPrice Q g T =
      stoppingValue (constGirsanovMeasure hW hWmeas ((m - r) / σ) T) (natFiltration hWmeas)
        (fun (t : ℝ≥0) ω ↦ Real.exp (-r * t) *
          G (gbmValue S_0 r σ t (girsanovDriver W ((m - r) / σ) T t ω))) T := by
  rw [Market.americanPrice_eq_stoppingValue]
  refine (stoppingValue_congr fun t ht ω ↦
    exerciseValue_market hWmeas hσ.ne' ht (hg t ht) ω).trans (stoppingValue_eq_of_trim_eq
      (StronglyAdapted.isStronglyProgressive_of_continuous (fun t ↦ ?_) fun ω ↦ ?_)
      (trim_eq_of_isPricingMeasure hW hWmeas hpaths hS.ne' hσ.ne' le_rfl hQ))
  · have h1 : StronglyMeasurable[natFiltration hWmeas t] (girsanovDriver W ((m - r) / σ) T t) :=
      ((stronglyAdapted_natFiltration hWmeas t).measurable.add_const _).stronglyMeasurable
    have h2 : Continuous fun x ↦ Real.exp (-r * t) * G (gbmValue S_0 r σ t x) := by
      simp only [gbmValue]
      conv => enter [1, x, 2, 1]; rw [← Real.exp_log hS, ← Real.exp_add]
      exact continuous_const.mul (hG.comp (by fun_prop))
    exact h2.comp_stronglyMeasurable h1
  · have h1 := continuous_girsanovDriver (hpaths ω) ((m - r) / σ) T
    simp only [gbmValue]
    conv => enter [1, t, 2, 1]; rw [← Real.exp_log hS, ← Real.exp_add]
    exact (by fun_prop : Continuous fun t : ℝ≥0 ↦ Real.exp (-r * t)).mul (hG.comp (by fun_prop))

include hW in
/-- **The American put of the Black–Scholes market.** Let `W` have continuous paths, `S₀ > 0` and
`σ > 0`; the strike `K`, the rate `r` and the physical drift `m` are any real numbers. Under every
pricing measure of `BlackScholes.market` up to `T` the American price of the put
(`Market.americanPrice` of the exercise right `europeanPutPayoff K`) is the canonical American put
value `brownianAmericanPut K r 0 σ S₀ T`. For `K ≤ 0` the claim pays nothing and both sides are
`0`. -/
theorem americanPrice_market_europeanPutPayoff (hpaths : ∀ ω, Continuous fun t ↦ W t ω)
    {S_0 m r σ : ℝ} {T : ℝ≥0} (hσ : 0 < σ) (hS : 0 < S_0) (K : ℝ) {Q : Measure Ω}
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    (market μ hWmeas S_0 m r σ).americanPrice Q (europeanPutPayoff K) T =
      brownianAmericanPut K r 0 σ S_0 T := by
  rw [americanPrice_eq_stoppingValue_of_isPricingMeasure hWmeas hW hpaths hσ hS
      (G := fun S ↦ max (K - S) 0) (fun _ _ _ ↦ rfl) (by fun_prop) hQ,
    ← americanPutValue_eq_brownianAmericanPut
      (isFilteredPreBrownian_girsanovDriver hW hWmeas ((m - r) / σ) T)
      (fun ω ↦ continuous_girsanovDriver (hpaths ω) _ T) hS T, americanPutValue]
  exact stoppingValue_congr fun t _ ω ↦ by simp only [putRewardAt, putReward, sub_zero]

/-- **The American put of the Black–Scholes market in normalized coordinates.** For `K, σ > 0`
the Girsanov measure is a pricing measure of the market up to `T`, and the American price of the
put under it is `K · canonicalPrice` of the normalized rates, log-moneyness `log(S₀/K)` and
normalized time `σ²T/2`: the value of the canonical free-boundary problem. -/
theorem americanPrice_market_europeanPutPayoff_eq_canonicalPrice
    (hpaths : ∀ ω, Continuous fun t ↦ W t ω) {S_0 m r σ K : ℝ} {T H : ℝ≥0} (hσ : 0 < σ)
    (hTH : T ≤ H) (hK : 0 < K) (hr : 0 ≤ r) (hS : 0 < S_0) :
    (market μ hWmeas S_0 m r σ).IsPricingMeasure T
        (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) ∧
      (market μ hWmeas S_0 m r σ).americanPrice (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (europeanPutPayoff K) T =
        K * canonicalPrice (normalizedRate r σ) (normalizedRate 0 σ) (Real.log (S_0 / K))
          (σ ^ 2 / 2 * (T : ℝ)).toNNReal :=
  ⟨isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH, by
    rw [americanPrice_market_europeanPutPayoff hWmeas hW hpaths hσ hS K
        (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH),
      brownianAmericanPut_normalization hK hr hσ hS T]⟩

end MathFinLib.Contracts.BlackScholes
