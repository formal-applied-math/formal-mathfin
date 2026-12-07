/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo, Raphael Coelho
-/
module

public import MathFin.Contracts.Instruments.Options
public import MathFin.Models.BlackScholes.ImpliedVolExistence
public import MathFin.Models.ModelFree.LargeStrike.ImpliedVolLargeStrike
public import MathFin.Pricing.Market
public import MathFin.Pricing.StockPriceModel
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
(`Market.IsPricingMeasure.price_pay_obs`), the spot `x₀` when the asset is quoted at a known
price `x₀` (`Market.IsPricingMeasure.price_pay_obs_of_ae_eq`).

Under a pricing measure for which the asset at `T` is nonnegative, the implied volatility exists
and is unique at every positive strike that the asset at `T` falls below and rises above with
positive probability: there the call is worth more than its intrinsic value and less than the
asset (`Market.IsPricingMeasure.existsUnique_impliedVol`). When the asset is unbounded this covers
all large strikes (`Market.IsPricingMeasure.exists_isLargeStrikeImpliedVol`), in particular in a
stock-price model at every positive maturity
(`Market.IsStockPriceModel.exists_isLargeStrikeImpliedVol`), and there the decay
rate of the call fixes the growth of the implied volatility (`Market.limsup_impliedVol_eq`; in
terms of the law of the asset, `Market.limsup_impliedVol_eq_piterbargValue` in
`PiterbargConjecture.lean`).

Every law on the nonnegative reals with a finite mean and unbounded support is, for every `T > 0`
and every rate, the law of the asset at `T` in a stock-price model
(`Market.exists_isStockPriceModel_map_asset_eq`, `Pricing/RevealedMarket.lean`). So a statement
about the implied volatility of a terminal law is a statement about a market.

## Main definitions

* `Market.IsLargeStrikeImpliedVol`: `I` is a Black–Scholes implied volatility of the calls of a
  market at all large strikes.

## Main results

* `Market.IsPricingMeasure.price_europeanCall_lt_price_pay_obs`: when the asset at `T` is
  nonnegative and can be positive (so it has a positive price,
  `Market.IsPricingMeasure.price_pay_obs_pos`), a call struck at `K > 0` is worth less than it.
* `Market.IsPricingMeasure.existsUnique_impliedVol`: existence and uniqueness of the implied
  volatility of a call struck inside the range of the asset.
* `Market.IsPricingMeasure.isLargeStrikeImpliedVol_impliedVol`,
  `Market.IsStockPriceModel.isLargeStrikeImpliedVol_impliedVol`: for an unbounded nonnegative
  asset, and for the asset of a stock-price model at every positive maturity, the library's
  `impliedVol` of the calls is an implied volatility at all large strikes;
  `Market.IsPricingMeasure.exists_isLargeStrikeImpliedVol` and
  `Market.IsStockPriceModel.exists_isLargeStrikeImpliedVol` state that one exists.
* `Market.limsup_impliedVol_eq`: if the call prices decay like `exp (−ℓ · w K)`, then
  `limsup I K · √(w K) / log K = 1 / √(2 T ℓ)`.
* `Market.IsLargeStrikeImpliedVol.eventuallyEq`: two implied volatilities at large strikes agree
  eventually.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 19.10
* [J. Gatheral, *The Volatility Surface: A Practitioner's Guide*][Gatheral2006]
* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Sections 1 and 4
* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]

## Tags

implied volatility, pricing measure, call price, large strike, existence and uniqueness,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.Market

open Filter MeasureTheory ProbabilityTheory Real Set MathFin.Contracts
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ} {T : ℝ≥0}

/-! ### The asset and the call -/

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
  -- existence and uniqueness for every price strictly inside the no-arbitrage bounds
  have key : ∀ {S C : ℝ}, max (S - K * rexp (-(r * T))) 0 < C → C < S →
      ∃! σ, 0 < σ ∧ bsV K r σ S T = C := fun {S C} hlo hhi ↦ by
    obtain ⟨σ, hσ, hC, hu⟩ := MathFin.exists_impliedVol_of_lt hK (NNReal.coe_pos.2 hT)
      ((le_max_right _ _).trans_lt (hlo.trans hhi)) ⟨hlo, hhi⟩
    exact ⟨σ, ⟨hσ, hC⟩, fun σ' h ↦ hu σ' h.1 h.2⟩
  refine key (max_lt ?_ ?_) (hQ.price_europeanCall_lt_price_pay_obs hN hnn h0 hK)
  · -- the call is worth more than the forward contract struck at `K`, by the put
    rw [price_pay_obs_of_numeraire_exp hN, price_europeanCall_of_numeraire_exp hN, neg_mul]
    calc rexp (-(r * T)) * ∫ ω, M.asset () T ω ∂Q - K * rexp (-(r * T))
        = rexp (-(r * T)) * (∫ ω, M.asset () T ω ∂Q - K) := by ring
      _ < rexp (-(r * T)) * ∫ ω, max (M.asset () T ω - K) 0 ∂Q :=
          mul_lt_mul_of_pos_left (by linarith) he
  · rw [price_europeanCall_of_numeraire_exp hN]
    exact mul_pos (exp_pos _) hC0

/-- **The canonical implied volatility is an implied volatility at all large strikes.** Under the
money-market numéraire and a pricing measure `Q` up to `T > 0`, if the asset at `T` is nonnegative
almost surely and exceeds every level with positive `Q`-probability, then at every large strike
the library's `impliedVol` of the call price, with the price of the asset delivered at `T` as spot,
is a positive volatility that prices the call: `IsLargeStrikeImpliedVol` holds for it. The
statements about an arbitrary `I` with `IsLargeStrikeImpliedVol` therefore apply to it
(`IsLargeStrikeImpliedVol.eventuallyEq`: it is the only one, at large strikes). -/
theorem IsPricingMeasure.isLargeStrikeImpliedVol_impliedVol (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (hT : 0 < T) (hsupp : ∀ K, Q {ω | K < M.asset () T ω} ≠ 0) :
    M.IsLargeStrikeImpliedVol Q r T fun K ↦
      MathFin.impliedVol K r (M.price Q (.pay T (.obs () T))) T (M.price Q (europeanCall K T)) := by
  have := hQ.isProb
  -- a level the asset falls below with positive probability
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < Q {ω | M.asset () T ω < n} :=
    exists_measure_pos_of_not_measure_iUnion_null (by
      rw [show (⋃ n : ℕ, {ω | M.asset () T ω < n}) = univ from eq_univ_of_forall fun ω ↦
        let ⟨n, hn⟩ := exists_nat_gt (M.asset () T ω)
        mem_iUnion.2 ⟨n, hn⟩, measure_univ]
      exact one_ne_zero)
  refine (eventually_ge_atTop (max (n : ℝ) 1)).mono fun K hK ↦ ?_
  obtain ⟨σ, ⟨hσ, hC⟩, hu⟩ :=
    (hQ.existsUnique_impliedVol hN hnn hT (one_pos.trans_le ((le_max_right _ _).trans hK))
      (fun h0 ↦ hn.ne' (measure_mono_null
        (fun ω hω ↦ hω.trans_le ((le_max_left _ _).trans hK)) h0)) (hsupp K))
  dsimp only
  rw [MathFin.impliedVol_eq_of_existsUnique hσ hC fun σ' h1 h2 ↦ hu σ' ⟨h1, h2⟩]
  exact ⟨hσ, hC⟩

/-- **An unbounded nonnegative asset has an implied volatility at all large strikes**: the
canonical one (`IsPricingMeasure.isLargeStrikeImpliedVol_impliedVol`). -/
theorem IsPricingMeasure.exists_isLargeStrikeImpliedVol (hQ : M.IsPricingMeasure T Q)
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (hT : 0 < T) (hsupp : ∀ K, Q {ω | K < M.asset () T ω} ≠ 0) :
    ∃ I, M.IsLargeStrikeImpliedVol Q r T I :=
  ⟨_, hQ.isLargeStrikeImpliedVol_impliedVol hN hnn hT hsupp⟩

/-- **A stock-price model has an implied volatility at all large strikes, at every positive
maturity**, the canonical one. Its asset is nonnegative, and at the maturity it exceeds every
level with positive probability, because every call is worth something
(`IsStockPriceModel.measure_lt_asset_ne_zero`). -/
theorem IsStockPriceModel.isLargeStrikeImpliedVol_impliedVol {x₀ : ℝ}
    (h : M.IsStockPriceModel Q r x₀) (hT : 0 < T) :
    M.IsLargeStrikeImpliedVol Q r T fun K ↦
      MathFin.impliedVol K r (M.price Q (.pay T (.obs () T))) T (M.price Q (europeanCall K T)) :=
  (h.isPricingMeasure T).isLargeStrikeImpliedVol_impliedVol h.numeraire_eq
    (.of_forall (h.asset_nonneg T)) hT (h.measure_lt_asset_ne_zero hT)

/-- A stock-price model has an implied volatility at all large strikes, at every positive
maturity. -/
theorem IsStockPriceModel.exists_isLargeStrikeImpliedVol {x₀ : ℝ}
    (h : M.IsStockPriceModel Q r x₀) (hT : 0 < T) : ∃ I, M.IsLargeStrikeImpliedVol Q r T I :=
  ⟨_, h.isLargeStrikeImpliedVol_impliedVol hT⟩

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

end MathFin.Market
