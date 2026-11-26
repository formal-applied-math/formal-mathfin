/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Models.ModelFree.ImpliedVolLargeStrike
public import MathFin.Pricing.OneDateMarket
public import MathFin.Pricing.Parity
public import MathFin.Probability.Laws.CallTransform

/-!
# The implied volatility of a market's calls

In a market with one asset and the money-market numéraire `e^{rt}`, a measure `Q` prices the call
struck at `K` and paid at `T` at `e^{−rT} 𝔼_Q[(S_T − K)⁺]`, and the asset delivered at `T` at
`e^{−rT} 𝔼_Q[S_T]` (`Market.price_europeanCall_of_numeraire_exp`,
`Market.price_pay_obs_of_numeraire_exp`). A Black–Scholes implied volatility of the call is a
volatility at which the Black–Scholes price, with the second as spot, is the first. Under a
pricing measure the second is the `Q`-mean of the asset at time `0`
(`Market.IsPricingMeasure.price_pay_obs`), the spot when the asset is quoted at a known price.

Under a pricing measure for which the asset at `T` is nonnegative, the implied volatility exists
and is unique at every positive strike that the asset at `T` falls below and rises above with
positive probability: there the call is worth more than its intrinsic value and less than the
asset (`Market.IsPricingMeasure.existsUnique_impliedVol`). When the asset is unbounded this covers
all large strikes (`Market.IsPricingMeasure.exists_isLargeStrikeImpliedVol`), and there the decay
rate of the call fixes the growth of the implied volatility (`Market.limsup_impliedVol_eq`).

Every integrable law on the line is the law of the asset at `T` in such a market, under a pricing
measure (`Market.exists_isPricingMeasure_asset_eq`): the one-date market on the line whose asset
at `T` is the coordinate. So a statement about the implied volatility of a terminal law is a
statement about a market.

## Main definitions

* `Market.IsLargeStrikeImpliedVol`: `I` is a Black–Scholes implied volatility of the calls of a
  market at all large strikes.

## Main results

* `Market.IsPricingMeasure.price_pay_obs_pos`,
  `Market.IsPricingMeasure.price_europeanCall_lt_price_pay_obs`: when the asset at `T` is
  nonnegative and can be positive, it has a positive price and a call struck at `K > 0` is worth
  less than it.
* `Market.IsPricingMeasure.existsUnique_impliedVol`: existence and uniqueness of the implied
  volatility of a call struck inside the range of the asset.
* `Market.IsPricingMeasure.exists_isLargeStrikeImpliedVol`: an unbounded nonnegative asset has an
  implied volatility at all large strikes.
* `Market.limsup_impliedVol_eq`: if the call prices decay like `exp (−ℓ · w K)`, then
  `limsup I K · √(w K) / log K = 1 / √(2 T ℓ)`.
* `Market.IsLargeStrikeImpliedVol.eventuallyEq`: two implied volatilities at large strikes agree
  eventually.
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

variable {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ} {T : ℝ≥0}

/-! ### The asset and the call -/

/-- **An asset that can be worth something has a positive price.** Under the money-market
numéraire and a pricing measure `Q` up to `T`, if the asset at `T` is nonnegative `Q`-almost
surely and positive with positive `Q`-probability, then the claim that delivers it at `T` is worth
`e^{−rT} 𝔼_Q[S_T] > 0`. -/
theorem IsPricingMeasure.price_pay_obs_pos (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (h0 : Q {ω | 0 < M.asset () T ω} ≠ 0) : 0 < M.price Q (.pay T (.obs () T)) := by
  rw [price_pay_obs_of_numeraire_exp hN]
  exact mul_pos (exp_pos _) ((integral_pos_iff_support_of_nonneg_ae hnn
    (hQ.integrable_asset_of_numeraire_exp hN)).2 ((pos_iff_ne_zero.2 h0).trans_le
      (measure_mono fun ω hω ↦ (ne_of_gt hω : M.asset () T ω ≠ 0))))

/-- An asset that is positive at `T` almost surely has a positive price. -/
theorem IsPricingMeasure.price_pay_obs_pos_of_ae_pos (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hpos : ∀ᵐ ω ∂Q, 0 < M.asset () T ω) :
    0 < M.price Q (.pay T (.obs () T)) := by
  have := hQ.isProb
  refine hQ.price_pay_obs_pos hN (hpos.mono fun _ h ↦ h.le) fun h ↦ ?_
  have hu : Q univ = 0 := measure_mono_null (fun ω _ ↦ em (0 < M.asset () T ω))
    (measure_union_null h (ae_iff.1 hpos))
  rw [measure_univ] at hu
  exact one_ne_zero hu

/-- **The call is worth less than the asset.** Under the money-market numéraire and a pricing
measure `Q` up to `T`, if the asset at `T` is nonnegative `Q`-almost surely and positive with
positive `Q`-probability, then the call struck at `K > 0` is worth less than the asset delivered
at `T`: the difference of their payoffs is `min S_T K`, positive where the asset is. -/
theorem IsPricingMeasure.price_europeanCall_lt_price_pay_obs (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (h0 : Q {ω | 0 < M.asset () T ω} ≠ 0) {K : ℝ} (hK : 0 < K) :
    M.price Q (europeanCall K T) < M.price Q (.pay T (.obs () T)) := by
  have := hQ.isProb
  have hint : Integrable (M.asset () T) Q := hQ.integrable_asset_of_numeraire_exp hN
  have hcall : Integrable (fun ω ↦ max (M.asset () T ω - K) 0) Q :=
    (hint.sub (integrable_const K)).pos_part
  -- the asset less the call pays `min S_T K`
  have hpay (ω : Ω) : M.asset () T ω - max (M.asset () T ω - K) 0 = min (M.asset () T ω) K := by
    rcases le_total (M.asset () T ω) K with h | h
    · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_zero]
    · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h, sub_sub_cancel]
  have hmin : 0 < ∫ ω, (M.asset () T ω - max (M.asset () T ω - K) 0) ∂Q := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (f := fun ω ↦ M.asset () T ω - max (M.asset () T ω - K) 0)
      (hnn.mono fun ω hω ↦ ?_) (hint.sub hcall)).2 ((pos_iff_ne_zero.2 h0).trans_le
        (measure_mono fun ω hω ↦ ?_))
    · simp only [Pi.zero_apply, hpay]
      exact le_min hω hK.le
    · simp only [Function.mem_support, hpay]
      exact (lt_min hω hK).ne'
  rw [integral_sub hint hcall] at hmin
  rw [price_europeanCall_of_numeraire_exp hN, price_pay_obs_of_numeraire_exp hN]
  exact mul_lt_mul_of_pos_left (by linarith) (exp_pos _)

/-! ### The implied volatility of a call -/

/-- **An implied volatility at large strikes.** `I K` is, at every large strike `K`, a positive
volatility at which the Black–Scholes price at the rate `r`, with the `Q`-price of the asset
delivered at `T` as spot, is the `Q`-price of the call struck at `K` and paid at `T`. Read it with
`Q` a pricing measure and `e^{rt}` the numéraire of the market. -/
def IsLargeStrikeImpliedVol (M : Market Unit Ω) (Q : Measure Ω) (r : ℝ) (T : ℝ≥0) (I : ℝ → ℝ) :
    Prop :=
  ∀ᶠ K in atTop, 0 < I K ∧
    bsV K r (I K) (M.price Q (.pay T (.obs () T))) T = M.price Q (europeanCall K T)

/-- **The implied volatility at large strikes is unique**: two functions that are implied
volatilities of the calls at all large strikes agree at all large strikes, because the
Black–Scholes price is strictly increasing in the volatility. -/
theorem IsLargeStrikeImpliedVol.eventuallyEq {I I' : ℝ → ℝ} (hT : 0 < T)
    (hS : 0 < M.price Q (.pay T (.obs () T))) (h : M.IsLargeStrikeImpliedVol Q r T I)
    (h' : M.IsLargeStrikeImpliedVol Q r T I') : I =ᶠ[atTop] I' := by
  filter_upwards [h, h', eventually_gt_atTop 0] with K hK hK' hK0
  exact implied_volatility_unique hK0 (NNReal.coe_pos.2 hT) hS hK.1 hK'.1 (hK.2.trans hK'.2.symm)

/-- **The implied volatility of a market's call exists and is unique.** In a market with the
money-market numéraire `e^{rt}`, let `Q` be a pricing measure up to `T > 0` under which the asset
at `T` is nonnegative almost surely. At a strike `K > 0` that the asset at `T` falls below and
rises above with positive `Q`-probability, the call is worth more than its intrinsic value and
less than the asset, so exactly one positive volatility makes the Black–Scholes price, with the
price of the asset delivered at `T` as spot, equal to the price of the call. The asset may vanish
with positive probability. -/
theorem IsPricingMeasure.existsUnique_impliedVol (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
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
  have hC0 : 0 < ∫ ω, max (M.asset () T ω - K) 0 ∂Q := (integral_call_pos_iff hcall).2 hhi
  have hP0 : 0 < ∫ ω, max (K - M.asset () T ω) 0 ∂Q := (integral_put_pos_iff hput).2 hlo
  -- put–call parity for the payoffs
  have hpar : ∫ ω, max (M.asset () T ω - K) 0 ∂Q - ∫ ω, max (K - M.asset () T ω) 0 ∂Q
      = ∫ ω, M.asset () T ω ∂Q - K := by
    simpa using integral_call_sub_put hint 1 K
  have he : 0 < rexp (-(r * T)) := exp_pos _
  have h0 : Q {ω | 0 < M.asset () T ω} ≠ 0 := fun h ↦
    hhi (measure_mono_null (fun ω hω ↦ hK.trans hω) h)
  refine MathFin.existsUnique_impliedVol hK (NNReal.coe_pos.2 hT) (max_lt ?_ ?_)
    (hQ.price_europeanCall_lt_price_pay_obs hN hnn h0 hK)
  · -- the call is worth more than the forward contract struck at `K`, by the put
    rw [price_pay_obs_of_numeraire_exp hN, price_europeanCall_of_numeraire_exp hN, neg_mul]
    calc rexp (-(r * T)) * ∫ ω, M.asset () T ω ∂Q - K * rexp (-(r * T))
        = rexp (-(r * T)) * (∫ ω, M.asset () T ω ∂Q - K) := by ring
      _ < rexp (-(r * T)) * ∫ ω, max (M.asset () T ω - K) 0 ∂Q :=
          mul_lt_mul_of_pos_left (by linarith) he
  · rw [price_europeanCall_of_numeraire_exp hN]
    exact mul_pos (exp_pos _) hC0

/-- **An unbounded nonnegative asset has an implied volatility at all large strikes.** Under the
money-market numéraire and a pricing measure `Q` up to `T > 0`, if the asset at `T` is nonnegative
almost surely and exceeds every level with positive `Q`-probability, then the calls have a
Black–Scholes implied volatility at every large strike. -/
theorem IsPricingMeasure.exists_isLargeStrikeImpliedVol (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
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
    (hQ.existsUnique_impliedVol hN hnn hT (one_pos.trans_le ((le_max_right _ _).trans hK))
      (fun h0 ↦ hn (measure_mono_null
        (fun ω hω ↦ lt_of_lt_of_le hω ((le_max_left _ _).trans hK)) h0)) (hsupp K)).exists
  choose! I hI using h
  exact ⟨I, (eventually_ge_atTop _).mono hI⟩

/-- **The large-strike `limsup` of the implied volatility of a market's calls.** Let
`w K / log K → ∞`, let the asset delivered at `T > 0` have a positive price, and let `I` be an
implied volatility of the calls at all large strikes. If the call prices are `O(exp (−p · w K))`
for every `0 < p < ℓ`, and frequently at least a positive multiple of `exp (−p · w K)` for every
`p > ℓ`, then `limsup I K · √(w K) / log K = 1 / √(2 T ℓ)`. This is the market reading of
`MathFin.limsup_impliedVol_eq`. `Q` is any measure and `r` any rate: `M.price Q` is a price when
`Q` is a pricing measure, and `r` is the market's rate when its numéraire is `e^{rt}`; neither is
used. -/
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
up to `T`. The `ρ`-law of its asset at `T` is then `ρ` itself (`Measure.map_id`). -/
theorem exists_isPricingMeasure_asset_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ ↦ x) ρ) (r : ℝ) (T : ℝ≥0) :
    ∃ M : Market Unit ℝ, (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ M.IsPricingMeasure T ρ ∧
      M.asset () T = id := by
  refine ⟨oneDate ρ measurable_id (rexp (-r * T) * ∫ x, x ∂ρ) r T, fun _ _ ↦ rfl,
    isPricingMeasure_oneDate .rfl .rfl hint ?_, funext fun ω ↦ asset_oneDate_self ..⟩
  rw [mul_right_comm, ← Real.exp_add]
  simp

end MathFin.Market
