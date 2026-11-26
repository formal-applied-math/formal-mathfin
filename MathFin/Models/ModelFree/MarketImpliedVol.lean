/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Models.ModelFree.ImpliedVolLargeStrike
public import MathFin.Pricing.OneDateMarket

/-!
# The implied volatility of a market's calls

In a market with one asset and the money-market numéraire `e^{rt}`, a measure `Q` prices the call
struck at `K` and paid at `T` at `e^{−rT} 𝔼_Q[(S_T − K)⁺]`, and the asset delivered at `T` at
`e^{−rT} 𝔼_Q[S_T]`. A Black–Scholes implied volatility of the call is a volatility at which the
Black–Scholes price, with the second as spot, is the first.

Under a pricing measure for which the asset at `T` is positive, the implied volatility exists and
is unique at every positive strike that the asset at `T` falls below and rises above with positive
probability: there the call is worth more than its intrinsic value and less than the asset
(`Market.IsPricingMeasure.existsUnique_impliedVol`). When the asset is unbounded this covers all
large strikes (`Market.IsPricingMeasure.exists_isLargeStrikeImpliedVol`), and there the decay rate
of the call fixes the growth of the implied volatility (`Market.limsup_impliedVol_eq`).

Every integrable law on the line is the law of the asset at `T` in such a market, under a pricing
measure (`Market.exists_isPricingMeasure_asset_eq`): the one-date market on the line whose asset
at `T` is the coordinate. So a statement about the implied volatility of a terminal law is a
statement about a market.

## Main definitions

* `Market.IsLargeStrikeImpliedVol`: `I` is a Black–Scholes implied volatility of the calls of a
  market at all large strikes.

## Main results

* `Market.price_pay_obs_of_numeraire_exp`, `Market.price_europeanCall_of_numeraire_exp`: under
  the money-market numéraire the asset delivered at `T` and the call are worth the discounted
  `Q`-integrals of their payoffs.
* `Market.IsPricingMeasure.price_europeanCall_lt_price_pay_obs`,
  `Market.IsPricingMeasure.price_pay_obs_pos`: when the asset is positive at `T`, a call struck
  at `K > 0` is worth less than the asset, and the asset has a positive price.
* `Market.IsPricingMeasure.existsUnique_impliedVol`: existence and uniqueness of the implied
  volatility of a call struck inside the range of the asset.
* `Market.IsPricingMeasure.exists_isLargeStrikeImpliedVol`: an unbounded positive asset has an
  implied volatility at all large strikes.
* `Market.limsup_impliedVol_eq`: if the call prices decay like `exp (−ℓ · w K)`, then
  `limsup I K · √(w K) / log K = 1 / √(2 T ℓ)`.
* `Market.exists_isPricingMeasure_asset_eq`: an integrable law on the line is the law of the asset
  of a one-date market under a pricing measure.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 19.10
* [J. Gatheral, *The Volatility Surface: A Practitioner's Guide*][Gatheral2006]
* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Sections 2 and 4
* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]

## Tags

implied volatility, pricing measure, call price, large strike, existence and uniqueness,
one-date market, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.Market

open Filter MeasureTheory ProbabilityTheory Real Set MathFin.Contracts
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Prices under the money-market numéraire -/

/-- **The asset delivered at `T`, under the money-market numéraire**, is worth the discounted mean
`e^{−rT} 𝔼_Q[S_T]`, under any measure `Q`. -/
theorem price_pay_obs_of_numeraire_exp {ι : Type*} {M : Market ι Ω} {r : ℝ}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (Q : Measure Ω) (i : ι) (T : ℝ≥0) :
    M.price Q (.pay T (.obs i T)) = rexp (-r * T) * ∫ ω, M.asset i T ω ∂Q := by
  rw [price, Contract.value_pay, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [Payoff.eval, scenarioAt, deflator_of_numeraire_exp hN]

/-- **The call under the money-market numéraire** is worth `e^{−rT} 𝔼_Q[(S_T − K)⁺]`, under any
measure `Q`. -/
theorem price_europeanCall_of_numeraire_exp {M : Market Unit Ω} {r : ℝ}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (Q : Measure Ω) (K : ℝ) (T : ℝ≥0) :
    M.price Q (europeanCall K T) = rexp (-r * T) * ∫ ω, max (M.asset () T ω - K) 0 ∂Q := by
  rw [price, europeanCall, Contract.value_pay, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [europeanCallPayoff, Payoff.eval, scenarioAt, deflator_of_numeraire_exp hN]

variable {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ} {T : ℝ≥0}

/-- Under the money-market numéraire the asset at `T` is integrable for a pricing measure up to
`T`: its discounted value is a `Q`-martingale. -/
theorem IsPricingMeasure.integrable_asset_of_numeraire_exp (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) : Integrable (M.asset () T) Q := by
  have h := hQ.integrable_deflator_mul_asset (hN 0) ()
  simp only [deflator_of_numeraire_exp hN] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (exp_pos _).ne') _).1 h

/-- **The call is worth less than the asset.** Under the money-market numéraire and a pricing
measure `Q` up to `T`, if the asset at `T` is positive `Q`-almost surely then the call struck at
`K > 0` is worth less than the asset delivered at `T`: the difference of their payoffs is
`min S_T K`, positive almost surely. -/
theorem IsPricingMeasure.price_europeanCall_lt_price_pay_obs (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hpos : ∀ᵐ ω ∂Q, 0 < M.asset () T ω)
    {K : ℝ} (hK : 0 < K) :
    M.price Q (europeanCall K T) < M.price Q (.pay T (.obs () T)) := by
  have := hQ.isProb
  have hint : Integrable (M.asset () T) Q := hQ.integrable_asset_of_numeraire_exp hN
  have hcall : Integrable (fun ω ↦ max (M.asset () T ω - K) 0) Q :=
    (hint.sub (integrable_const K)).pos_part
  have hae : ∀ᵐ ω ∂Q, 0 < M.asset () T ω - max (M.asset () T ω - K) 0 := by
    filter_upwards [hpos] with ω hω
    rcases le_or_gt (M.asset () T ω) K with h | h
    · rw [max_eq_right (sub_nonpos.2 h)]
      linarith
    · rw [max_eq_left (sub_pos.2 h).le]
      linarith
  have hmin : 0 < ∫ ω, (M.asset () T ω - max (M.asset () T ω - K) 0) ∂Q := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (f := fun ω ↦ M.asset () T ω - max (M.asset () T ω - K) 0)
      (hae.mono fun ω hω ↦ hω.le) (hint.sub hcall)).2 ?_
    rw [measure_congr (hae.mono fun ω hω ↦ by
      simpa [Function.mem_support, eq_iff_iff] using hω.ne' :
      Function.support (fun ω ↦ M.asset () T ω - max (M.asset () T ω - K) 0) =ᵐ[Q] univ),
      measure_univ]
    exact one_pos
  rw [integral_sub hint hcall] at hmin
  rw [price_europeanCall_of_numeraire_exp hN, price_pay_obs_of_numeraire_exp hN]
  exact mul_lt_mul_of_pos_left (by linarith) (exp_pos _)

/-- **An asset that is positive at `T` has a positive price.** Under the money-market numéraire
and a pricing measure `Q` up to `T`, if the asset at `T` is positive `Q`-almost surely then the
claim that delivers it at `T` is worth more than a call on it, hence more than `0`. -/
theorem IsPricingMeasure.price_pay_obs_pos (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hpos : ∀ᵐ ω ∂Q, 0 < M.asset () T ω) :
    0 < M.price Q (.pay T (.obs () T)) := by
  refine lt_of_le_of_lt ?_ (hQ.price_europeanCall_lt_price_pay_obs hN hpos one_pos)
  rw [price_europeanCall_of_numeraire_exp hN]
  exact mul_nonneg (exp_pos _).le (integral_nonneg fun ω ↦ le_max_right _ _)

/-! ### The implied volatility of a call -/

/-- **An implied volatility at large strikes.** `I K` is, at every large strike `K`, a positive
volatility at which the Black–Scholes price at the rate `r`, with the `Q`-price of the asset
delivered at `T` as spot, is the `Q`-price of the call struck at `K` and paid at `T`. Read it with
`Q` a pricing measure and `e^{rt}` the numéraire of the market. -/
def IsLargeStrikeImpliedVol (M : Market Unit Ω) (Q : Measure Ω) (r : ℝ) (T : ℝ≥0) (I : ℝ → ℝ) :
    Prop :=
  ∀ᶠ K in atTop, 0 < I K ∧
    bsV K r (I K) (M.price Q (.pay T (.obs () T))) T = M.price Q (europeanCall K T)

/-- **The implied volatility of a market's call exists and is unique.** In a market with the
money-market numéraire `e^{rt}`, let `Q` be a pricing measure up to `T > 0` under which the asset
at `T` is positive almost surely. At a strike `K > 0` that the asset at `T` falls below and rises
above with positive `Q`-probability, the call is worth more than its intrinsic value and less
than the asset, so exactly one positive volatility makes the Black–Scholes price, with the price
of the asset delivered at `T` as spot, equal to the price of the call. -/
theorem IsPricingMeasure.existsUnique_impliedVol (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hpos : ∀ᵐ ω ∂Q, 0 < M.asset () T ω)
    (hT : 0 < T) {K : ℝ} (hK : 0 < K) (hlo : Q {ω | M.asset () T ω < K} ≠ 0)
    (hhi : Q {ω | K < M.asset () T ω} ≠ 0) :
    ∃! σ, 0 < σ ∧
      bsV K r σ (M.price Q (.pay T (.obs () T))) T = M.price Q (europeanCall K T) := by
  have := hQ.isProb
  have hint : Integrable (M.asset () T) Q := hQ.integrable_asset_of_numeraire_exp hN
  have hcall : Integrable (fun ω ↦ max (M.asset () T ω - K) 0) Q :=
    (hint.sub (integrable_const K)).pos_part
  have hput : Integrable (fun ω ↦ max (K - M.asset () T ω) 0) Q :=
    ((integrable_const K).sub hint).pos_part
  -- the call and the put are worth something
  have hC0 : 0 < ∫ ω, max (M.asset () T ω - K) 0 ∂Q := by
    refine (integral_pos_iff_support_of_nonneg (f := fun ω ↦ max (M.asset () T ω - K) 0)
      (fun ω ↦ le_max_right _ _) hcall).2 (pos_iff_ne_zero.2 ?_)
    convert hhi using 2
    ext ω
    simp [Function.mem_support]
  have hP0 : 0 < ∫ ω, max (K - M.asset () T ω) 0 ∂Q := by
    refine (integral_pos_iff_support_of_nonneg (f := fun ω ↦ max (K - M.asset () T ω) 0)
      (fun ω ↦ le_max_right _ _) hput).2 (pos_iff_ne_zero.2 ?_)
    convert hlo using 2
    ext ω
    simp [Function.mem_support]
  -- put–call parity
  have hpar : ∫ ω, max (M.asset () T ω - K) 0 ∂Q - ∫ ω, max (K - M.asset () T ω) 0 ∂Q
      = ∫ ω, M.asset () T ω ∂Q - K := by
    have h : ∫ ω, (M.asset () T ω - K) ∂Q = ∫ ω, M.asset () T ω ∂Q - K := by
      rw [integral_sub hint (integrable_const K)]
      simp
    rw [← integral_sub hcall hput, ← h]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    change max (M.asset () T ω - K) 0 - max (K - M.asset () T ω) 0 = M.asset () T ω - K
    rcases le_total (M.asset () T ω) K with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      ring
  have he : 0 < rexp (-(r * T)) := exp_pos _
  refine MathFin.existsUnique_impliedVol hK (NNReal.coe_pos.2 hT) (hQ.price_pay_obs_pos hN hpos)
    (max_lt ?_ ?_) (hQ.price_europeanCall_lt_price_pay_obs hN hpos hK)
  · -- the call is worth more than the forward contract struck at `K`, by the put
    rw [price_pay_obs_of_numeraire_exp hN, price_europeanCall_of_numeraire_exp hN, neg_mul]
    calc rexp (-(r * T)) * ∫ ω, M.asset () T ω ∂Q - K * rexp (-(r * T))
        = rexp (-(r * T)) * (∫ ω, M.asset () T ω ∂Q - K) := by ring
      _ < rexp (-(r * T)) * ∫ ω, max (M.asset () T ω - K) 0 ∂Q :=
          mul_lt_mul_of_pos_left (by linarith) he
  · rw [price_europeanCall_of_numeraire_exp hN]
    exact mul_pos (exp_pos _) hC0

/-- **An unbounded positive asset has an implied volatility at all large strikes.** Under the
money-market numéraire and a pricing measure `Q` up to `T > 0`, if the asset at `T` is positive
almost surely and exceeds every level with positive `Q`-probability, then the calls have a
Black–Scholes implied volatility at every large strike. -/
theorem IsPricingMeasure.exists_isLargeStrikeImpliedVol (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hpos : ∀ᵐ ω ∂Q, 0 < M.asset () T ω)
    (hT : 0 < T) (hsupp : ∀ K, Q {ω | K < M.asset () T ω} ≠ 0) :
    ∃ I, M.IsLargeStrikeImpliedVol Q r T I := by
  have := hQ.isProb
  -- a level the asset falls below with positive probability
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q {ω | M.asset () T ω < n} ≠ 0 := by
    by_contra h
    have h0 : Q (⋃ n : ℕ, {ω | M.asset () T ω < n}) = 0 :=
      measure_iUnion_null fun n ↦ not_not.1 (not_exists.1 h n)
    have huniv : (⋃ n : ℕ, {ω | M.asset () T ω < n}) = univ :=
      eq_univ_of_forall fun ω ↦
        let ⟨n, hn⟩ := exists_nat_gt (M.asset () T ω)
        mem_iUnion.2 ⟨n, hn⟩
    rw [huniv, measure_univ] at h0
    exact one_ne_zero h0
  have h (K : ℝ) (hK : max (n : ℝ) 1 ≤ K) :=
    (hQ.existsUnique_impliedVol hN hpos hT (one_pos.trans_le ((le_max_right _ _).trans hK))
      (fun h0 ↦ hn (measure_mono_null
        (fun ω hω ↦ lt_of_lt_of_le hω ((le_max_left _ _).trans hK)) h0)) (hsupp K)).exists
  choose! I hI using h
  exact ⟨I, (eventually_ge_atTop _).mono hI⟩

/-- **The large-strike `limsup` of the implied volatility of a market's calls.** Let
`w K / log K → ∞`, let the asset delivered at `T > 0` have a positive price, and let `I` be an
implied volatility of the calls at all large strikes. If the call prices are `O(exp (−p · w K))`
for every `0 < p < ℓ`, and frequently at least a positive multiple of `exp (−p · w K)` for every
`p > ℓ`, then `limsup I K · √(w K) / log K = 1 / √(2 T ℓ)`. This is the market reading of
`MathFin.limsup_impliedVol_eq`. -/
theorem limsup_impliedVol_eq {w I : ℝ → ℝ} {ℓ : ℝ}
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hT : 0 < T)
    (hS : 0 < M.price Q (.pay T (.obs () T))) (hℓ : 0 < ℓ)
    (hI : M.IsLargeStrikeImpliedVol Q r T I)
    (hle : ∀ p, 0 < p → p < ℓ →
      ∃ A, ∀ᶠ K in atTop, M.price Q (europeanCall K T) ≤ A * rexp (-p * w K))
    (hge : ∀ p > ℓ, ∃ a > 0,
      ∃ᶠ K in atTop, a * rexp (-p * w K) ≤ M.price Q (europeanCall K T)) :
    limsup (fun K ↦ I K * √(w K) / Real.log K) atTop = 1 / √(2 * T * ℓ) :=
  MathFin.limsup_impliedVol_eq hw (NNReal.coe_pos.2 hT) hS hℓ hI hle hge

/-! ### The market of a law -/

/-- **Every integrable law on the line is the law of the asset of a market under a pricing
measure.** For a probability measure `ρ` on the line with a finite mean, a rate `r` and a date
`T`, the one-date market on the line whose asset at `T` is the coordinate, quoted before `T` at
the discounted mean of `ρ`, has the money-market numéraire `e^{rt}` and `ρ` as a pricing measure
up to `T`. -/
theorem exists_isPricingMeasure_asset_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ ↦ x) ρ) (r : ℝ) (T : ℝ≥0) :
    ∃ M : Market Unit ℝ, (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ M.IsPricingMeasure T ρ ∧
      ∀ ω, M.asset () T ω = ω := by
  refine ⟨oneDate ρ measurable_id (rexp (-r * T) * ∫ x, x ∂ρ) r T, fun _ _ ↦ rfl,
    isPricingMeasure_oneDate .rfl .rfl hint ?_, fun ω ↦ asset_oneDate_self ..⟩
  rw [mul_right_comm, ← Real.exp_add]
  simp

end MathFin.Market
