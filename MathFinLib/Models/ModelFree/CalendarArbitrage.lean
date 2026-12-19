/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.ImpliedVolatility
public import MathFinLib.Models.BlackScholes.ScalingInvariance
public import MathFinLib.Models.ModelFree.SVI.Durrleman.BlackScholesBridge
public import MathFinLib.Probability.Martingales.CondExpCallJensen
public import Mathlib.Probability.Martingale.Basic

/-!
# Calendar arbitrage: Gatheral–Jacquier Lemma 2.1

Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces* (Quantitative Finance 14(1),
2014), §2.1, Lemma 2.1: an implied total-variance surface `w(k, t)` is free of calendar spread
arbitrage iff `t ↦ w(k, t)` is non-decreasing for every log-moneyness `k`. The proof runs in two
steps, both proved here with zero rates, for maturities `t > 0`.

1. **Martingale step.** If the (forward) price `X_t` is a martingale, then for every level `L`
   the undiscounted call value `t ↦ E[(X_t − L)⁺]` is non-decreasing: by conditional Jensen,
   `(X_s − L)⁺ = (E[X_t | ℱ_s] − L)⁺ ≤ E[(X_t − L)⁺ | ℱ_s]` for `s ≤ t`.
2. **Black–Scholes step.** With zero rates the Black–Scholes call depends on volatility and
   maturity only through the total variance `w = σ²T` (for `σ, T > 0`; `totalVarianceCall` is
   the call at unit maturity and volatility `√w`), and for strike and spot `K, S > 0` it is
   strictly increasing in `w > 0` (positive vega, `strictMonoOn_bsCallFormula_sigma`). So call
   prices are
   non-decreasing in maturity at every strike iff total variance is non-decreasing in maturity
   at every log-moneyness.

## Main definitions

* `totalVarianceCall`: the zero-rate, unit-maturity Black–Scholes call `bsCallPrice K 0 (√w) S 1`
at
  strike `K` and spot (forward) `S`, parametrised by total variance `w = σ²T`.

## Main results

* `integral_posPart_sub_mono_of_martingale`: `s ≤ t → E[(X_s − L)⁺] ≤ E[(X_t − L)⁺]`.
* `deriv_integral_posPart_sub_nonneg`: the maturity derivative of that call value is
  nonnegative (`∂_T C ≥ 0`, as a `deriv`).
* `bsCallPrice_eq_totalVarianceCall`: the zero-rate call value is a function of `σ²T`.
* `strictMonoOn_totalVarianceCall`: it is strictly increasing in total variance.
* `calendar_free_iff`: call prices non-decreasing in maturity on `t > 0` at every strike ⟺
  `t ↦ w(k, t)` non-decreasing on `t > 0` at every `k` (the price form of Lemma 2.1).
* `monotone_totalVariance_of_martingale`: a total-variance surface whose Black–Scholes prices
  are the call values of a martingale is non-decreasing in maturity on `t > 0`.
* `SVI.bsSmile_calendar_free_iff`: the same equivalence for a maturity-indexed family of raw
  SVI slices, on the SVI library's `bsSmile` price.

**Scope.** Rates and dividends are zero and the forward is the spot `S`. In the last three
results the total variance is assumed positive on maturities `t > 0` and the monotonicity is on
`t > 0` (`MonotoneOn … (Ioi 0)`); nothing is assumed at `t ≤ 0`, so surfaces with
`w(k, t) → 0` as `t → 0⁺`, such as the flat `w = σ²t`, are covered. The local-variance
characterisation (crossed total-variance lines ⟺ negative local variance) is not formalised
here.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014], Section
  2.1, Lemma 2.1

## Tags

calendar spread arbitrage, total variance surface, Gatheral–Jacquier, SVI,
implied volatility surface, static arbitrage, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib
open MeasureTheory Set

/-! ### Martingale step -/

/-- **Calls on a martingale are non-decreasing in maturity** (Gatheral–Jacquier 2014,
Lemma 2.1, martingale half). For a real martingale `X` on a finite measure space and any level
`L`, `s ≤ t` implies `∫ (X_s − L)⁺ ≤ ∫ (X_t − L)⁺`. The proof is conditional Jensen
(`integral_posPart_sub_condExp_le`, Mathlib's `ConvexOn.map_condExp_le` at the convex payoff
`x ↦ (x − L)⁺`). -/
theorem integral_posPart_sub_mono_of_martingale {Ω ι : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ι mΩ} {X : ι → Ω → ℝ}
    (hX : Martingale X ℱ μ) (L : ℝ) {s t : ι} (hst : s ≤ t) :
    ∫ ω, (X s ω - L)⁺ ∂μ ≤ ∫ ω, (X t ω - L)⁺ ∂μ :=
  (integral_congr_ae (by filter_upwards [hX.2 s t hst] with ω hω; rw [hω])).trans_le
    (integral_posPart_sub_condExp_le (ℱ.le s) (hX.integrable t) L)

/-- **`∂_T C ≥ 0`**: the maturity derivative of the undiscounted call value on a real-indexed
martingale is nonnegative wherever it is taken (Mathlib's `deriv`, which is `0` where the
function is not differentiable). -/
theorem deriv_integral_posPart_sub_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℝ mΩ} {X : ℝ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (L t : ℝ) :
    0 ≤ deriv (fun u ↦ ∫ ω, (X u ω - L)⁺ ∂μ) t :=
  Monotone.deriv_nonneg fun _ _ h ↦ integral_posPart_sub_mono_of_martingale hX L h

/-! ### Black–Scholes step -/

/-- With zero rates the Black–Scholes call depends on `σ` and `T` only through the total
variance `σ²T`, for `σ > 0` and `T > 0`. -/
theorem bsCallFormula_of_totalVariance {K S σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    bsCallFormula K 0 σ S T = bsCallFormula K 0 (Real.sqrt (σ ^ 2 * T)) S 1 := by
  have hs : Real.sqrt (σ ^ 2 * T) = σ * Real.sqrt T := by
    rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have h := bsCallFormula_timeScale (K := K) (r := 0) (σ := σ) (S := S) (τ := T) hT
  rw [mul_zero, div_self hT.ne'] at h
  rw [hs]
  exact h.symm

/-- The zero-rate value of a call is determined by total variance at positive inputs. -/
theorem bsCallPrice_eq_totalVarianceCall {K S σ T : ℝ} (hK : 0 < K) (hS : 0 < S)
    (hσ : 0 < σ) (hT : 0 < T) :
    bsCallPrice K 0 σ S T = totalVarianceCall K S (σ ^ 2 * T) := by
  rw [bsCallPrice_eq_formula hS hK hσ hT, totalVarianceCall_eq_formula hK hS (by positivity)]
  exact bsCallFormula_of_totalVariance hσ hT

/-- The total-variance call is strictly increasing in total variance on `(0, ∞)`, for strike
and spot `K, S > 0`. -/
theorem strictMonoOn_totalVarianceCall {K S : ℝ} (hK : 0 < K) (hS : 0 < S) :
    StrictMonoOn (totalVarianceCall K S) (Ioi 0) := by
  intro a ha b hb hab
  rw [totalVarianceCall_eq_formula hK hS ha, totalVarianceCall_eq_formula hK hS hb]
  exact strictMonoOn_bsCallFormula_sigma hK one_pos hS (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
    (Real.sqrt_lt_sqrt (le_of_lt ha) hab)

/-- **Gatheral–Jacquier 2014, Lemma 2.1 (price form).** Let `w(k, t) > 0` be a total-variance
surface over log-moneyness `k` and maturity `t > 0`, priced with zero rates at forward `S > 0`:
the call at strike `K > 0` and maturity `t` is `totalVarianceCall K S (w (log (K / S)) t)`. Call
prices are non-decreasing in maturity on `t > 0` at every strike iff `t ↦ w(k, t)` is
non-decreasing on `t > 0` at every `k`. Nothing is assumed about `w` at `t ≤ 0`, so the flat
surface `w = σ²t` is covered. -/
theorem calendar_free_iff {S : ℝ} (hS : 0 < S) (w : ℝ → ℝ → ℝ)
    (hw : ∀ k, ∀ t, 0 < t → 0 < w k t) :
    (∀ K, 0 < K →
        MonotoneOn (fun t ↦ totalVarianceCall K S (w (Real.log (K / S)) t)) (Ioi 0)) ↔
      ∀ k, MonotoneOn (w k) (Ioi 0) := by
  constructor
  · intro h k a ha b hb hab
    have hK : 0 < S * Real.exp k := mul_pos hS (Real.exp_pos k)
    have hk : Real.log (S * Real.exp k / S) = k := by
      rw [mul_div_cancel_left₀ _ hS.ne', Real.log_exp]
    have := h _ hK ha hb hab
    simp only [hk] at this
    exact ((strictMonoOn_totalVarianceCall hK hS).le_iff_le (hw k a ha) (hw k b hb)).mp this
  · intro h K hK a ha b hb hab
    exact ((strictMonoOn_totalVarianceCall hK hS).le_iff_le (hw _ a ha) (hw _ b hb)).mpr
      (h _ ha hb hab)

/-- **Gatheral–Jacquier 2014, Lemma 2.1 (martingale direction).** If, at every strike `K > 0`
and maturity `t > 0`, the zero-rate Black–Scholes price of a total-variance surface `w`,
positive on `t > 0`, is the call value `∫ (X_t − K)⁺` of a real-indexed martingale `X`, then
`t ↦ w(k, t)` is non-decreasing on `t > 0` at every log-moneyness `k`. -/
theorem monotone_totalVariance_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℝ mΩ} {X : ℝ → Ω → ℝ}
    (hX : Martingale X ℱ μ) {S : ℝ} (hS : 0 < S) (w : ℝ → ℝ → ℝ)
    (hw : ∀ k, ∀ t, 0 < t → 0 < w k t)
    (hprice : ∀ K, 0 < K → ∀ t, 0 < t →
      ∫ ω, (X t ω - K)⁺ ∂μ = totalVarianceCall K S (w (Real.log (K / S)) t)) :
    ∀ k, MonotoneOn (w k) (Ioi 0) :=
  (calendar_free_iff hS w hw).mp fun K hK a ha b hb hab ↦ by
    simpa only [hprice K hK a ha, hprice K hK b hb] using
      integral_posPart_sub_mono_of_martingale hX K hab

namespace SVI

/-- **No calendar arbitrage for a family of raw SVI slices.** For raw SVI parameters `p t`
indexed by maturity `t > 0`, with positive variance, the SVI-smiled Black–Scholes price
`bsSmile` (spot, maturity and discount normalised to one) is non-decreasing in maturity on
`t > 0` at every strike iff the SVI total variance `t ↦ variance (p t) k` is non-decreasing on
`t > 0` at every log-moneyness `k` (Gatheral–Jacquier 2014, Lemma 2.1, specialised to the raw
SVI slices of their §3.1). -/
theorem bsSmile_calendar_free_iff (p : ℝ → Params)
    (hw : ∀ t, 0 < t → ∀ k, 0 < variance (p t) k) :
    (∀ K, 0 < K → MonotoneOn (fun t ↦ bsSmile (p t) K) (Ioi 0)) ↔
      ∀ k, MonotoneOn (fun t ↦ variance (p t) k) (Ioi 0) := by
  have := calendar_free_iff one_pos (fun k t ↦ variance (p t) k) fun k t ht ↦ hw t ht k
  simpa only [div_one, bsSmile] using this

end SVI

end MathFinLib
