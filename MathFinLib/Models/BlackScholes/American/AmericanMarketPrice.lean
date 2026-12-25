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

Four steps chain. `Q` is the Girsanov pricing measure of the market price of risk `θ = (m − r)/σ`.

* **A continuous version of `B^θ`.** The Girsanov drift is frozen after the horizon `H`
  (`driftContinuousMod_of_ge`), so at every time `u`, almost surely,
  `B^θ_u = W_u + θ min(u, H)` (`constBtheta_ae_eq_path`). The right side, `constBthetaPath`, is
  adapted to the information of `W` and has continuous paths wherever `W` does, and as an adapted
  modification of `B^θ` it is a filtered pre-Brownian motion under `Q`
  (`isFilteredPreBrownian_constBthetaPath`, through `IsFilteredPreBrownian.congr`).
* **The exercise value is the discounted payoff of the risk-neutral asset, path by path.** Up to
  `H`, the physical asset `S₀ exp((m − σ²/2)u + σW_u)` is `S₀ exp((r − σ²/2)u + σ(W_u + θu))`
  (`asset_market_eq_gbmValue`). So the deflated value of exercising a payoff of the spot is the
  discounted payoff of the risk-neutral asset of `constBthetaPath`, at every time and on every path
  (`exerciseValue_market`), with no null set to remove.
* **Every pricing measure gives the price that `Q` gives**
  (`americanPrice_eq_stoppingValue_of_isPricingMeasure`), because pricing measures agree on the
  information at the maturity (`trim_eq_of_isPricingMeasure`).
* **The American put value is law-invariant** (`americanPutValue_eq_brownianAmericanPut`): over any
  filtered pre-Brownian motion with continuous paths it is the canonical value
  `brownianAmericanPut`, which normalizes to `K · canonicalPrice`
  (`brownianAmericanPut_normalization`).

## Main definitions

* `constBthetaPath`: `W_u + θ min(u, H)`, the pathwise version of the Girsanov Brownian motion.

## Main results

* `isFilteredPreBrownian_constBthetaPath`: it is a filtered pre-Brownian motion under the Girsanov
  measure.
* `asset_market_eq_gbmValue`: for `σ ≠ 0` and up to `H`, the physical asset is the risk-neutral
  asset driven by `constBthetaPath`, on every path.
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
  ItoIntegralL2 ItoIntegralProcessContinuousModification

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- The Girsanov Brownian motion of a constant market price of risk `θ` with horizon `H`, read path
by path: `W_u + θ min(u, H)`. -/
noncomputable def constBthetaPath (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (H u : ℝ≥0) (ω : Ω) : ℝ :=
  W u ω + θ * ((min u H : ℝ≥0) : ℝ)

omit mΩ in
/-- The pathwise `B^θ` has continuous paths wherever `W` does. -/
theorem continuous_constBthetaPath {ω : Ω} (hpaths : Continuous fun t ↦ W t ω) (θ : ℝ)
    (H : ℝ≥0) : Continuous fun u ↦ constBthetaPath W θ H u ω :=
  hpaths.add (continuous_const.mul
    (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

variable (hWmeas : ∀ t, Measurable (W t))

/-- **`B^θ` is `W_u + θ min(u, H)` at each time.** Up to `H` this is `constBtheta_drift_ae`; after
`H` the drift is frozen at its value at `H` (`driftContinuousMod_of_ge`). -/
theorem constBtheta_ae_eq_path (θ : ℝ) (H u : ℝ≥0) :
    constBtheta (μ := μ) hWmeas θ H u =ᵐ[μ] constBthetaPath W θ H u := by
  rcases le_total u H with hu | hu
  · filter_upwards [constBtheta_drift_ae (μ := μ) hWmeas θ H hu] with ω hω
    rw [hω, constBthetaPath, min_eq_left hu]
  · filter_upwards [constBtheta_drift_ae (μ := μ) hWmeas θ H le_rfl] with ω hω
    have hfreeze : constBtheta (μ := μ) hWmeas θ H u ω - W u ω
        = constBtheta (μ := μ) hWmeas θ H H ω - W H ω := by
      simp only [constBtheta, BthetaPred, add_sub_cancel_left]
      exact driftContinuousMod_of_ge _ _ _ hu ω
    rw [constBthetaPath, min_eq_right hu]
    linarith

variable (hW : IsPreBrownianReal W μ)

/-- **The pathwise `B^θ` is a Brownian motion for the information of `W` under `Q`**: an adapted
modification of `B^θ` (`isFilteredPreBrownian_constBtheta`, `IsFilteredPreBrownian.congr`). -/
theorem isFilteredPreBrownian_constBthetaPath (θ : ℝ) (H : ℝ≥0) :
    IsFilteredPreBrownian (constBthetaPath W θ H) (natFiltration hWmeas)
      (constGirsanovMeasure hW hWmeas θ H) :=
  (isFilteredPreBrownian_constBtheta hW hWmeas θ H).congr
    (fun u ↦ ((stronglyAdapted_natFiltration hWmeas u).measurable.add_const _).stronglyMeasurable)
    fun u ↦ (withDensity_absolutelyContinuous _ _).ae_le (constBtheta_ae_eq_path hWmeas θ H u)

omit [IsProbabilityMeasure μ] in
/-- **The physical asset is the risk-neutral asset of `B^θ`**, at every time up to the horizon `H`
and on every path: `S₀ exp((m − σ²/2)t + σW_t) = S₀ exp((r − σ²/2)t + σ(W_t + θt))` for
`θ = (m − r)/σ`. -/
theorem asset_market_eq_gbmValue {S_0 m r σ : ℝ} (hσ : σ ≠ 0) {H t : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).asset () t ω =
      gbmValue S_0 r σ t (constBthetaPath W ((m - r) / σ) H t ω) := by
  change S_0 * Real.exp ((m - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω) = _
  rw [gbmValue, constBthetaPath, min_eq_left ht]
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
      Real.exp (-r * t) * G (gbmValue S_0 r σ t (constBthetaPath W ((m - r) / σ) H t ω)) := by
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
          G (gbmValue S_0 r σ t (constBthetaPath W ((m - r) / σ) T t ω))) T := by
  rw [Market.americanPrice_eq_stoppingValue]
  refine (stoppingValue_congr fun t ht ω ↦
    exerciseValue_market hWmeas hσ.ne' ht (hg t ht) ω).trans (stoppingValue_eq_of_trim_eq
      (StronglyAdapted.isStronglyProgressive_of_continuous (fun t ↦ ?_) fun ω ↦ ?_)
      (trim_eq_of_isPricingMeasure hW hWmeas hpaths hS hσ le_rfl hQ))
  · have h1 : StronglyMeasurable[natFiltration hWmeas t] (constBthetaPath W ((m - r) / σ) T t) :=
      ((stronglyAdapted_natFiltration hWmeas t).measurable.add_const _).stronglyMeasurable
    have h2 : Continuous fun x ↦ Real.exp (-r * t) * G (gbmValue S_0 r σ t x) := by
      simp only [gbmValue]
      conv => enter [1, x, 2, 1]; rw [← Real.exp_log hS, ← Real.exp_add]
      exact continuous_const.mul (hG.comp (by fun_prop))
    exact h2.comp_stronglyMeasurable h1
  · have h1 := continuous_constBthetaPath (hpaths ω) ((m - r) / σ) T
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
      (isFilteredPreBrownian_constBthetaPath hWmeas hW ((m - r) / σ) T)
      (fun ω ↦ continuous_constBthetaPath (hpaths ω) _ T) hS T, americanPutValue]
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
          (σ ^ 2 / 2 * (T : ℝ)) :=
  ⟨isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH, by
    rw [americanPrice_market_europeanPutPayoff hWmeas hW hpaths hσ hS K
        (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH),
      brownianAmericanPut_normalization hK hr hσ hS T]⟩

end MathFinLib.Contracts.BlackScholes
