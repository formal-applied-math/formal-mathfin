/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev, Yang Ye
-/
module

public import MathFinLib.Models.ModelFree.LargeStrike.MarketImpliedVol
public import MathFinLib.Pricing.RevealedMarket
public import MathFinLib.Probability.Laws.ExpMoment.SharpRises
public import MathFinLib.Models.ModelFree.LargeStrike.TriplingScale

/-!
# Piterbarg's conjecture on implied volatility when all moments are finite

Take a market with the money-market numéraire `e^{rt}` and a pricing measure `Q`, and let `ρ` be
the `Q`-law of the asset at the maturity `T`. The calls are worth `C K = e^{−rT} ∫ (x − K)⁺ dρ`
(`Market.price_europeanCall_eq_integral_map`), the asset delivered at `T` is worth
`e^{−rT} ∫ x dρ` (`Market.price_pay_obs_eq_integral_map`), and `I` is the implied volatility. When
every moment of `ρ` is finite, Lee's moment formula only says `I(K)² T / log K → 0`. For a scale
`w` that is positive and increasing with `w K / log K → ∞`, Piterbarg's conjecture, in the form
given to it by Gulisashvili (formula (55)), is

`limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p̃_w)`,

where `p̃_w = expMomentIndex ρ w` is the supremum of the `p` for which `exp (p · w)` is
`ρ`-integrable (for `w` `ρ`-almost everywhere measurable; for a `w` that is not, `expMomentIndex`
is `0`, and `Market.piterbargFormula_iff` and `Market.not_piterbargFormula_of_lt` then compare the
quantities as defined). Gulisashvili proved the formula with `p̂_w = tailExpMomentIndex ρ w` in
place of `p̃_w` (his Theorem 4.2), showed `p̃_w ≤ p̂_w`, observed that (55) is therefore
equivalent to `p̂_w ≤ p̃_w`, and proved that inequality under a regularity condition (57) on `w`.
He closes the section with a scale of flats and steep ramps for which (57) fails; whether (55)
fails there, his paper does not say.

This file proves a generalisation of his Theorem 4.2 (no `p̃ = ∞`, no `r ≥ 0`, and `w` only
nondecreasing on `(0, ∞)`) and decides formula (55): it holds in a market exactly when the two
indices agree, and, for a scale `w` nondecreasing and nonnegative on `(0, ∞)` with
`w(K) / log K → ∞`, in every market of his class at a rate `r ≥ 0` whose asset has all moments
finite at the maturity exactly when the scale satisfies (57). So it is Piterbarg's conjecture in the
form of Gulisashvili's formula (55) that is refuted for one admissible scale, not the conjecture of
the working paper, which was not read.

* The `limsup` is `1 / √(2 T p̂_w)` for every scale that is nondecreasing on `(0, ∞)` with
  `w K / log K → ∞` (`Market.limsup_impliedVol_eq_piterbargValue`, his Theorem 4.2): the tail
  index is the rate at which the call prices decay in the scale `w`, and the decay rate of the
  call fixes the growth of the implied volatility (`limsup_impliedVol_eq_piterbargValue`).
* So Piterbarg's formula holds exactly when the two indices agree (`Market.piterbargFormula_iff`).
* It holds when the scale has no sharp rises, his condition (57), in every market with the
  money-market numéraire and a pricing measure up to `T` in which the asset at `T` is nonnegative
  and the asset delivered at `T` has a positive price
  (`Market.piterbargFormula_of_hasNoSharpRises`), for instance in the scale `w x = x` of
  exponential tails (`Market.piterbargFormula_id`). The asset may vanish at the maturity with
  positive probability. And only then: if a scale that is nondecreasing and nonnegative on
  `(0, ∞)` with `w K / log K → ∞` has sharp rises, some law with a density and all moments
  finite refutes the formula in a stock-price model
  (`exists_not_piterbargFormula_of_not_hasNoSharpRises`,
  `forall_piterbargFormula_iff_hasNoSharpRises`).
* The universal claim, that formula (55) holds for every positive increasing `w` with
  `w K / log K → ∞`, is therefore false: for one such `w` it fails. The counterexample is
  explicit. The tripling scale is continuous and strictly increasing, with steep ramps, and it
  fails (57) (`TriplingScale.not_hasNoSharpRises_scale`). For the law with mass proportional to
  `exp (−w n)` at `n = 1, 2, 3, …` the two indices are `1` and `3` (`TriplingScale.lean`), and in
  every market with the money-market numéraire whose asset has that law at `T > 0` under a
  pricing measure the `limsup` is `1 / √(6T)`, not the `1 / √(2T)` the formula predicts
  (`TriplingScale.limsup_impliedVol`). The same masses spread over the intervals of width
  `min (1/2) (exp (−c · w (n + 1)))` after the atoms give laws with a density
  (`TriplingScale.spreadLaw c`) for which, when `c ≥ 0`, the `limsup` is
  `1 / √(2 T · min (3, 1 + c))` (`TriplingScale.limsup_impliedVol_spreadLaw`), where the formula
  predicts `1 / √(2T)` for each of them. The law at `c = 2`, with the indices `1` and `3`, is the
  law of the statement of record (`exists_not_piterbargFormula`).

The markets. Gulisashvili's standing assumptions are a nonnegative price process that starts at a
constant `x₀ > 0`, almost surely, and whose discounted price is a martingale under the pricing
measure, at a rate `r ≥ 0`; his class `PF_∞` asks for calls with a positive price at every positive
maturity and every large strike. `Market.IsStockPriceModel` is the bundle of these conditions
(`Pricing/StockPriceModel.lean`),
without the sign of the rate; it asks the calls at every strike, which asks no more than arbitrarily
large strikes (`Market.IsStockPriceModel.of_frequently_price_europeanCall_pos`). Formula (55) at the
maturity `T` reads the law of the asset at `T` alone, so the theorem and the equivalence with the
equality of the indices are stated for a pricing measure up to `T` and a positive price of the asset
delivered at `T` (the spot `x₀`, `Market.IsStockPriceModel.price_pay_obs`), and the sufficiency of
(57) asks in addition that the asset at `T` be nonnegative, almost surely. Every refuting market,
that of the counterexample and those of the necessity half of the criterion, is a stock-price model,
at every real rate: the positive part of the terminal value is revealed at an independent time,
uniform on `(0, T]`, and the asset is quoted at its discounted mean before
(`Market.exists_isStockPriceModel_map_asset_eq`); its price starts at `x₀` in every scenario. The
criterion quantifies over the stock-price models with `r ≥ 0`, the markets of his class. The
refuting market is a pure-law model (the value revealed at one random time, deterministic before),
so nothing is claimed for diffusion or local-volatility models.

One limit of what is stated: formula numbers are those of arXiv:1007.5353v1, and (55) is
Gulisashvili's adaptation of the conjecture of Piterbarg's working paper, which was not
available.

## Main definitions

* `Market.PiterbargFormula`: formula (55) for the law of the asset at `T`.

## Main results

* `Market.limsup_impliedVol_eq_piterbargValue`: Gulisashvili's formula, the `limsup` is the value
  at the tail index.
* `Market.limsup_impliedVol_eq_of_tailExpMomentIndex_eq`: as a real number, `1 / √(2 T p)`, when
  the tail index is a finite positive `p`.
* `Market.piterbargFormula_iff`: Piterbarg's formula holds if and only if
  `expMomentIndex ρ w = tailExpMomentIndex ρ w`.
* `Market.not_piterbargFormula_of_lt`: it fails when `expMomentIndex ρ w < tailExpMomentIndex ρ w`,
  under weaker hypotheses on the measure.
* `Market.piterbargFormula_of_hasNoSharpRises`, `Market.piterbargFormula_id`: it holds for a scale
  with no sharp rises, for instance for `w x = x`, when the asset at the maturity is nonnegative
  and, delivered at the maturity, has a positive price.
* `exists_market_not_piterbargFormula_of_lt`: for a scale that is nondecreasing on `(0, ∞)` with
  `w K / log K → ∞`, a law on the nonnegative reals with a finite mean, unbounded support and
  `p̃_w < p̂_w` refutes the formula, at every rate and maturity `T > 0`, in a stock-price model
  whose asset has that law at `T`.
* `exists_not_piterbargFormula_of_not_hasNoSharpRises`: if a scale that is nondecreasing and
  nonnegative on `(0, ∞)` with `w K / log K → ∞` has sharp rises, some law with a density and all
  moments finite refutes the formula in such a market, at every rate and maturity `T > 0`.
* `forall_piterbargFormula_iff_hasNoSharpRises`: for a scale that is nondecreasing and
  nonnegative on `(0, ∞)` with `w K / log K → ∞`, the formula holds in every stock-price model at
  a rate `r ≥ 0` (the markets of Gulisashvili's class), at every maturity `T > 0` at which the
  asset has all moments finite, if and only if the scale has no sharp rises.
* `TriplingScale.limsup_impliedVol_of_tailExpMomentIndex_eq`, `TriplingScale.limsup_impliedVol`:
  in a market with the money-market numéraire whose asset at `T > 0` has, under a pricing measure
  up to `T`, a law of tail index `3` in the tripling scale and a positive price when delivered at
  `T`, the normalised implied volatility has `limsup` equal to `1 / √(6T)`; so it does for the
  law on the ramps.
* `TriplingScale.limsup_impliedVol_spreadLaw`: when the asset at `T > 0` has the law
  `spreadLaw c`, `c ≥ 0`, under a pricing measure up to `T` in a market with the money-market
  numéraire, the `limsup` is `1 / √(2 T · min (3, 1 + c))`.
* `PiterbargCounterexample`: the counterexample as one object — the law and the scale as
  data fields, and the twelve properties of the statement of record as fields.
* `exists_not_piterbargFormula`: the statement of record, `Nonempty PiterbargCounterexample`.
  There are a probability law with a
  density, all moments finite and unbounded support, and a continuous, strictly increasing scale
  `w`, positive on `(0, ∞)` with `w K / log K → ∞` and with sharp rises, such that `exp (p · w)`
  is integrable exactly for `p < 1`, and at every rate and maturity `T > 0` there is a
  stock-price model (a market of Gulisashvili's class when `r ≥ 0`) whose asset starts at its
  initial price in every scenario and has that law at `T`, with an implied volatility at large
  strikes; every such implied volatility has `limsup` equal to `1 / √(6T)` and not the
  `1 / √(2T)` of Piterbarg's formula.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 1 (the standing assumptions and the class
  `PF_∞`) and Section 4
* [Piterbarg, *Implied volatility smile asymptotics when all moments are finite*][Piterbarg2004]
* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]
* [Lucic, *A general moment formula*][Lucic2025]
* [Gusev, *Gulisashvili's form of Piterbarg's formula fails without condition (57): a
  counterexample and a criterion, formalized in Lean 4*][Gusev2026], the preprint of this work

## Tags

Piterbarg's conjecture, implied volatility asymptotics, large strike, all moments finite,
exponential moment, counterexample, moment formula, MSC 91G20, MSC 60E05, JEL G13
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory ProbabilityTheory Real Set MathFinLib.Contracts
open scoped ENNReal NNReal Topology

namespace Market

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ}
  {T : ℝ≥0}

/-- **Piterbarg's formula** (Gulisashvili's formula (55)) for a function `I`, read as an implied
volatility of the calls of maturity `T` that `Q` prices in the market `M`
(`IsLargeStrikeImpliedVol`; the definition does not ask this of `I`; the library's `impliedVol` is
one, `Market.IsPricingMeasure.isLargeStrikeImpliedVol_impliedVol`):
`limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p̃_w)`, where `p̃_w` is the exponential-moment
index (`expMomentIndex`) of the `Q`-law of the asset at `T`, the supremum of the `p` for which
`exp (p · w)` is integrable when `w` is almost everywhere measurable for that law (`0` otherwise).
It is an identity in `ℝ≥0∞`
(`piterbargValue`): for `T > 0` the right side is `∞` when `p̃_w = 0` and `0` when `p̃_w = ∞`. -/
def PiterbargFormula (M : Market Unit Ω) (Q : Measure Ω) (w : ℝ → ℝ) (T : ℝ≥0) (I : ℝ → ℝ) :
    Prop :=
  limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop
    = piterbargValue T (expMomentIndex (Q.map (M.asset () T)) w)

/-! ### Gulisashvili's formula: the `limsup` is the value at the tail index -/

/-- **The upper half of Gulisashvili's formula.** In a market with the money-market numéraire
`e^{rt}`, let `ρ` be the `Q`-law of the asset at `T > 0` and let the asset delivered at `T` have a
positive price. For a scale `w` nondecreasing on `(0, ∞)` with `w K / log K → ∞`,
`limsup I K · √(w K) / log K ≤ 1 / √(2 T p̂_w)`: a finite tail integral of `ρ` at `q` bounds the
call prices by a multiple of `exp (−q · w K)` (`integral_call_le_mul_exp`), which is the
hypothesis of `MathFinLib.limsup_impliedVol_le_piterbargValue` at the rate `p̂_w`. -/
theorem limsup_impliedVol_le_piterbargValue {w I : ℝ → ℝ}
    (hN : M.IsMoneyMarket r) (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hT : 0 < T)
    (hS : 0 < M.price Q (.pay T (.obs () T))) (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop
      ≤ piterbargValue T (tailExpMomentIndex (Q.map (M.asset () T)) w) := by
  refine MathFinLib.limsup_impliedVol_le_piterbargValue (r := r) hw (NNReal.coe_pos.2 hT) hS hI
    fun p _ hp ↦ ?_
  -- an exponent `q > p` with a finite tail integral
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 hp
  obtain ⟨hqfin, hq⟩ := lt_iSup_iff.1 hq
  have hpq : (p : ℝ) ≤ q := by exact_mod_cast hq.le
  refine ⟨rexp (-r * T) * (∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y)))
    ∂Q.map (M.asset () T)).toReal, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_atTop_of_tendsto_div_log hw).eventually_ge_atTop 0] with K hK hWK
  rw [price_europeanCall_eq_integral_map hN, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((integral_call_le_mul_exp hmono q.2 hK hqfin.ne).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg)) (exp_pos _).le
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hpq hWK

/-- **The lower half of Gulisashvili's formula.** Under a pricing measure,
`1 / √(2 T p̂_w) ≤ limsup I K · √(w K) / log K`: for `p > p̂_w` the call prices are at least
`e^{−rT} exp (−p · w K)` at arbitrarily large strikes (`frequently_exp_le_integral_call`), which
is the hypothesis of `MathFinLib.piterbargValue_le_limsup_impliedVol` at the rate `p̂_w`. -/
theorem piterbargValue_le_limsup_impliedVol {w I : ℝ → ℝ}
    (hN : M.IsMoneyMarket r) (hQ : M.IsPricingMeasure T Q)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    piterbargValue T (tailExpMomentIndex (Q.map (M.asset () T)) w)
      ≤ limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop := by
  have := hQ.isProb
  have : IsProbabilityMeasure (Q.map (M.asset () T)) :=
    inferInstanceAs (IsProbabilityMeasure (Q.map (M.asset () T)))
  have hint : Integrable (fun x : ℝ ↦ x) (Q.map (M.asset () T)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (M.measurable_asset () T).aemeasurable).2 (hQ.integrable_asset_of_numeraire_exp hN)
  refine MathFinLib.piterbargValue_le_limsup_impliedVol (r := r) hw (NNReal.coe_pos.2 hT) hS hI
    fun p hp ↦ ⟨rexp (-r * T), exp_pos _,
      (frequently_exp_le_integral_call hmono hint hp).mono fun K hK ↦ ?_⟩
  rw [price_europeanCall_eq_integral_map hN]
  exact mul_le_mul_of_nonneg_left hK (exp_pos _).le

/-- **Gulisashvili's formula** (his Theorem 4.2). In a market with the money-market numéraire
`e^{rt}` and a pricing measure `Q` up to `T > 0`, let `ρ` be the `Q`-law of the asset at `T`, let
the asset delivered at `T` have a positive price, and let `I` be an implied volatility of the
calls at all large strikes. For every scale `w` that is nondecreasing on `(0, ∞)` with
`w K / log K → ∞`, `limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p̂_w)`, where
`p̂_w = tailExpMomentIndex ρ w`; the identity is in `ℝ≥0∞` and includes `p̂_w = 0` and
`p̂_w = ∞`. -/
theorem limsup_impliedVol_eq_piterbargValue {w I : ℝ → ℝ}
    (hN : M.IsMoneyMarket r) (hQ : M.IsPricingMeasure T Q)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop
      = piterbargValue T (tailExpMomentIndex (Q.map (M.asset () T)) w) :=
  le_antisymm (limsup_impliedVol_le_piterbargValue hN hmono hw hT hS hI)
    (piterbargValue_le_limsup_impliedVol hN hQ hmono hw hT hS hI)

/-- **Gulisashvili's formula as a real number.** Under the hypotheses of
`limsup_impliedVol_eq_piterbargValue`, if the tail index of the law of the asset at `T` is a
finite positive number `p`, then `limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p)`, a `limsup`
of real numbers. -/
theorem limsup_impliedVol_eq_of_tailExpMomentIndex_eq {w I : ℝ → ℝ}
    (hN : M.IsMoneyMarket r) (hQ : M.IsPricingMeasure T Q)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hI : M.IsLargeStrikeImpliedVol Q r T I) {p : ℝ≥0} (hp : 0 < p)
    (hidx : tailExpMomentIndex (Q.map (M.asset () T)) w = p) :
    limsup (fun K ↦ I K * √(w K) / Real.log K) atTop = 1 / √(2 * T * p) := by
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have hp' : (0 : ℝ) < p := NNReal.coe_pos.2 hp
  have h := limsup_impliedVol_eq_piterbargValue hN hQ hmono hw hT hS hI
  rw [hidx, piterbargValue_coe hT' hp] at h
  exact limsup_eq_of_limsup_ofReal_eq (by positivity) h

/-! ### Piterbarg's formula holds exactly when the two indices agree -/

/-- **Piterbarg's formula holds if and only if the two indices agree** (Gulisashvili's remark
after his Theorem 4.2): by his formula the `limsup` is the value at `p̂_w`, and the value is
strictly decreasing in the index. -/
theorem piterbargFormula_iff {w I : ℝ → ℝ}
    (hN : M.IsMoneyMarket r) (hQ : M.IsPricingMeasure T Q)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    M.PiterbargFormula Q w T I ↔
      expMomentIndex (Q.map (M.asset () T)) w = tailExpMomentIndex (Q.map (M.asset () T)) w := by
  rw [PiterbargFormula, limsup_impliedVol_eq_piterbargValue hN hQ hmono hw hT hS hI,
    (strictAnti_piterbargValue (NNReal.coe_pos.2 hT)).injective.eq_iff, eq_comm]

/-- **Piterbarg's formula fails when `p̃_w < p̂_w`.** This needs only the upper half of
Gulisashvili's formula, so `Q` is any measure (a pricing measure in the intended reading) and the
hypothesis used is the positive value of the asset delivered at `T`: the `limsup` is at most the
value at `p̂_w`, which is strictly below the value at `p̃_w`. -/
theorem not_piterbargFormula_of_lt {w I : ℝ → ℝ} (hN : M.IsMoneyMarket r)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hI : M.IsLargeStrikeImpliedVol Q r T I)
    (hlt : expMomentIndex (Q.map (M.asset () T)) w
      < tailExpMomentIndex (Q.map (M.asset () T)) w) :
    ¬M.PiterbargFormula Q w T I := fun hP ↦
  ((limsup_impliedVol_le_piterbargValue hN hmono hw hT hS hI).trans_lt
    (strictAnti_piterbargValue (NNReal.coe_pos.2 hT) hlt)).ne hP

/-- **Piterbarg's formula holds for a scale with no sharp rises** (Gulisashvili's Remark 4.5).
In a market with the money-market numéraire and a pricing measure `Q` up to `T > 0`, let the asset
at `T` be nonnegative `Q`-almost surely and let the asset delivered at `T` have a positive price.
If the scale `w` is nondecreasing on `(0, ∞)`, dominates the logarithm and satisfies
Gulisashvili's condition (57), then every implied volatility of the calls at large strikes
satisfies Piterbarg's formula: under (57) the two indices agree
(`tailExpMomentIndex_le_expMomentIndex`). The asset may vanish at `T` with positive
probability. -/
theorem piterbargFormula_of_hasNoSharpRises {w I : ℝ → ℝ}
    (hN : M.IsMoneyMarket r) (hQ : M.IsPricingMeasure T Q)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (h57 : HasNoSharpRises w) (hT : 0 < T) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (hS : 0 < M.price Q (.pay T (.obs () T))) (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    M.PiterbargFormula Q w T I := by
  have := hQ.isProb
  have hρ : ∀ᵐ x ∂Q.map (M.asset () T), 0 ≤ x :=
    (ae_map_iff (M.measurable_asset () T).aemeasurable measurableSet_Ici).2 hnn
  exact (piterbargFormula_iff hN hQ hmono hw hT hS hI).2
    (le_antisymm (expMomentIndex_le_tailExpMomentIndex hmono hw)
      (tailExpMomentIndex_le_expMomentIndex hmono hw hρ h57))

/-- **Piterbarg's formula holds in the scale of exponential tails**, `w x = x`: the identity has
no sharp rises (`hasNoSharpRises_id`). In a market with the money-market numéraire and a pricing
measure up to `T > 0`, let the asset at `T` be nonnegative almost surely and let the asset
delivered at `T` have a positive price. Then every implied volatility of the calls at large
strikes has `limsup I K · √K / log K = 1 / √(2 T p̃)`, where `p̃` is the supremum of the `p` with
`𝔼_Q[exp (p · S_T)] < ∞`. -/
theorem piterbargFormula_id {I : ℝ → ℝ} (hN : M.IsMoneyMarket r)
    (hQ : M.IsPricingMeasure T Q) (hT : 0 < T) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (hS : 0 < M.price Q (.pay T (.obs () T))) (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    M.PiterbargFormula Q id T I :=
  piterbargFormula_of_hasNoSharpRises hN hQ (monotone_id.monotoneOn _) tendsto_div_log_atTop
    hasNoSharpRises_id hT hnn hS hI

end Market

/-! ### Laws with an index gap -/

/-- **A law with `p̃_w < p̂_w` refutes Piterbarg's formula in a stock-price model.**
Let `ρ` be a probability law on the nonnegative reals with a finite mean and unbounded support,
and let `w` be nondecreasing on `(0, ∞)` with `w K / log K → ∞`. If
`expMomentIndex ρ w < tailExpMomentIndex ρ w`, then at every rate `r` and maturity `T > 0` there
are a market, a measure `Q` and a number `x₀` such that

* the market is a stock-price model at the rate `r` with the initial price `x₀` under `Q`
  (`Market.IsStockPriceModel`; Gulisashvili's standing assumptions and his class `PF_∞` when
  `r ≥ 0`);
* the asset is `x₀` at time `0` in every scenario;
* the `Q`-law of the asset at `T` is `ρ`;
* the calls of maturity `T` have an implied volatility at all large strikes, and no such implied
  volatility satisfies Piterbarg's formula.

The market is that of `Market.exists_isStockPriceModel_map_asset_eq`: the upper half of
Gulisashvili's formula puts the `limsup` at or below the value at `p̂_w`, strictly below the value
at `p̃_w` (`Market.not_piterbargFormula_of_lt`). -/
theorem exists_market_not_piterbargFormula_of_lt {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {w : ℝ → ℝ} (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hint : Integrable (fun x : ℝ ↦ x) ρ)
    (hnn : ∀ᵐ x ∂ρ, 0 ≤ x) (hsupp : ∀ K, ρ (Ioi K) ≠ 0)
    (hlt : expMomentIndex ρ w < tailExpMomentIndex ρ w) (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)) (x₀ : ℝ),
      M.IsStockPriceModel Q r x₀ ∧ (∀ ω, M.asset () 0 ω = x₀) ∧ Q.map (M.asset () T) = ρ ∧
      (∃ I, M.IsLargeStrikeImpliedVol Q r T I) ∧
      ∀ I, M.IsLargeStrikeImpliedVol Q r T I → ¬M.PiterbargFormula Q w T I := by
  obtain ⟨M, Q, x₀, hM, h0, hlaw⟩ :=
    Market.exists_isStockPriceModel_map_asset_eq ρ hint hnn hsupp r hT
  exact ⟨M, Q, x₀, hM, h0, hlaw, hM.exists_isLargeStrikeImpliedVol hT, fun I hI ↦
    Market.not_piterbargFormula_of_lt hM.isMoneyMarket hmono hw hT (hM.price_pay_obs_pos T) hI
      (by rwa [hlaw])⟩

/-- **Gulisashvili's condition is necessary for Piterbarg's formula to hold for every law.** Let
the scale `w` be nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm. If `w` has
sharp rises, that is, if it fails Gulisashvili's condition (57), then there is a probability law
on the positive reals, with a density, all moments finite and unbounded support, that refutes
Piterbarg's formula at every rate `r` and maturity `T > 0` in a market of Gulisashvili's class
when `r ≥ 0`, and with the same properties at a negative rate: a stock-price model
(`Market.IsStockPriceModel`) whose asset is the initial price at time `0` in every scenario and
has that law at `T`, in which the calls of maturity `T` have an implied volatility at all large
strikes, and none satisfies the formula. The law is that of
`exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`, with indices `1` and more
than `1`; the statement asserts that such a law exists, not its form. -/
theorem exists_not_piterbargFormula_of_not_hasNoSharpRises {w : ℝ → ℝ}
    (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (h : ¬HasNoSharpRises w) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ ≪ volume ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      ∀ (r : ℝ) (T : ℝ≥0), 0 < T →
        ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)) (x₀ : ℝ),
          M.IsStockPriceModel Q r x₀ ∧ (∀ ω, M.asset () 0 ω = x₀) ∧
          Q.map (M.asset () T) = ρ ∧ (∃ I, M.IsLargeStrikeImpliedVol Q r T I) ∧
          ∀ I, M.IsLargeStrikeImpliedVol Q r T I → ¬M.PiterbargFormula Q w T I := by
  obtain ⟨ρ, hρ, hac, hae, hmom, hsupp, hidx, htail⟩ :=
    exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises hmono hpos hw h
  exact ⟨ρ, hρ, hac, hae, hmom, hsupp, fun r T hT ↦
    exists_market_not_piterbargFormula_of_lt hmono hw (by simpa using hmom 1)
      (hae.mono fun _ h ↦ h.le) hsupp (hidx.trans_lt htail) r hT⟩

/-! ### The criterion -/

/-- **Piterbarg's formula holds in every market of Gulisashvili's class exactly when the scale has
no sharp rises.** Let `w` be nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm.
Consider the stock-price models at a rate `r ≥ 0` (`Market.IsStockPriceModel`): the markets with
the money-market numéraire `e^{rt}` and a measure `Q` that prices them up to every horizon, whose
asset is `Q`-almost surely a constant `x₀ > 0` at time `0` and nonnegative at every date, and in
which every call of positive maturity, at every strike, has a positive price. These are
Gulisashvili's standing assumptions and his class `PF_∞`. Piterbarg's formula holds for every
such market, every maturity `T > 0` at which the asset has all moments finite and every implied
volatility of the calls of that maturity at large strikes, if and only if `w` satisfies
Gulisashvili's condition (57).

Sufficiency is `Market.piterbargFormula_of_hasNoSharpRises`, which needs less: any real rate, a
pricing measure up to `T`, an asset that is almost surely nonnegative at `T` and a positive price
of the asset delivered at `T`. For necessity, a scale with sharp rises carries a law with all
moments finite that refutes the formula in a market of the class
(`exists_not_piterbargFormula_of_not_hasNoSharpRises`); the proof takes the rate `0` and the
maturity `1`, and that theorem gives such a market at every rate and maturity. -/
theorem forall_piterbargFormula_iff_hasNoSharpRises {w : ℝ → ℝ} (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (M : Market Unit Ω) (Q : Measure Ω) (r x₀ : ℝ)
        (T : ℝ≥0) (I : ℝ → ℝ), 0 ≤ r → M.IsStockPriceModel Q r x₀ → 0 < T →
        (∀ k : ℕ, Integrable (fun ω ↦ M.asset () T ω ^ k) Q) →
        M.IsLargeStrikeImpliedVol Q r T I → M.PiterbargFormula Q w T I) ↔
      HasNoSharpRises w := by
  refine ⟨fun h ↦ by_contra fun hns ↦ ?_,
    fun h57 Ω _ M Q r x₀ T I _ hM hT _ hI ↦
      Market.piterbargFormula_of_hasNoSharpRises hM.isMoneyMarket (hM.isPricingMeasure T) hmono
        hw h57 hT (.of_forall (hM.asset_nonneg T)) (hM.price_pay_obs_pos T) hI⟩
  obtain ⟨ρ, _, -, -, hmom, -, hmk⟩ :=
    exists_not_piterbargFormula_of_not_hasNoSharpRises hmono hpos hw hns
  obtain ⟨M, Q, x₀, hM, -, hlaw, ⟨I, hI⟩, hnot⟩ := hmk 0 1 one_pos
  -- the moments of the asset at the maturity are those of the law
  exact hnot I hI (h (ℝ × ℝ) M Q 0 x₀ 1 I le_rfl hM one_pos (fun k ↦
    (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable
      (M.measurable_asset () 1).aemeasurable).1 (hlaw ▸ hmom k)) hI)

/-! ### The counterexample -/

/-- **A counterexample to Piterbarg's formula in Gulisashvili's generality**, as one object: a
probability law `law` on the positive reals, with a density with respect to Lebesgue measure, all
moments finite and unbounded support, and a scale `scale` — continuous, strictly increasing,
positive on `(0, ∞)`, dominating the logarithm, with sharp rises and with `exp (p · scale)`
integrable exactly for `p < 1` — such that at every rate `r` and maturity `T > 0` there are a
stock-price model (`Market.IsStockPriceModel`, Gulisashvili's standing assumptions and his class
`PF_∞` when `r ≥ 0`), a measure `Q` and a number `x₀` whose asset is `x₀` at time `0` in every
scenario, has the law `law` at `T` under `Q`, and whose calls of maturity `T` have an implied
volatility at large strikes — every such implied volatility has `limsup` equal to `1 / √(6T)`,
and none satisfies Piterbarg's formula, whose right side is `1 / √(2T)`.

The witness is `exists_not_piterbargFormula`: the law `TriplingScale.spreadLaw 2` on the scale
`TriplingScale.scale`, each mass spread over a short interval to the right of its atom, and the
market in which the discounted value is revealed at an independent time, uniform on `(0, T]`. -/
structure PiterbargCounterexample : Type where
  /-- The law of the asset at maturity that the markets below realise. -/
  law : Measure ℝ
  /-- The scale read by Piterbarg's formula, with sharp rises. -/
  scale : ℝ → ℝ
  law_isProbabilityMeasure : IsProbabilityMeasure law
  law_absolutelyContinuous : law ≪ volume
  law_ae_pos : ∀ᵐ x ∂law, 0 < x
  law_integrable_pow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) law
  law_Ioi_ne_zero : ∀ K, law (Ioi K) ≠ 0
  scale_continuous : Continuous scale
  scale_strictMono : StrictMono scale
  scale_pos : ∀ u, 0 < u → 0 < scale u
  scale_div_log_tendsto : Tendsto (fun K ↦ scale K / Real.log K) atTop atTop
  scale_not_hasNoSharpRises : ¬HasNoSharpRises scale
  integrable_exp_iff : ∀ p : ℝ, Integrable (fun x ↦ rexp (p * scale x)) law ↔ p < 1
  refutes : ∀ (r : ℝ) (T : ℝ≥0), 0 < T →
    ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)) (x₀ : ℝ),
      M.IsStockPriceModel Q r x₀ ∧ (∀ ω, M.asset () 0 ω = x₀) ∧
        Q.map (M.asset () T) = law ∧ (∃ I, M.IsLargeStrikeImpliedVol Q r T I) ∧
          ∀ I, M.IsLargeStrikeImpliedVol Q r T I →
            limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(6 * T) ∧
              ¬M.PiterbargFormula Q scale T I

namespace TriplingScale

/-- **The `limsup` at the tail index `3`.** In a market with the money-market numéraire `e^{rt}`
and a pricing measure `Q` up to `T > 0`, in which the asset delivered at `T` has a positive
price, if the law of the asset at `T` has tail index `3` in the tripling scale, then the
normalised implied volatility of the calls has `limsup` equal to `1 / √(6T)`, as a real number:
Gulisashvili's formula at `p̂ = 3` (`Market.limsup_impliedVol_eq_of_tailExpMomentIndex_eq`). -/
theorem limsup_impliedVol_of_tailExpMomentIndex_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ} {T : ℝ≥0}
    (hN : M.IsMoneyMarket r) (hQ : M.IsPricingMeasure T Q) (hT : 0 < T)
    (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hidx : tailExpMomentIndex (Q.map (M.asset () T)) scale = 3) {I : ℝ → ℝ}
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(6 * T) := by
  rw [Market.limsup_impliedVol_eq_of_tailExpMomentIndex_eq hN hQ
    (strictMono_scale.monotone.monotoneOn _) tendsto_scale_div_log hT hS hI (p := 3)
    (by norm_num) (by rw [hidx]; rfl)]
  congr 2
  push_cast
  ring

/-- **The `limsup` of the counterexample, for the atoms.** In a market with the money-market
numéraire `e^{rt}` whose asset at `T > 0` has, under a pricing measure `Q`, the law on the ramps
of the tripling scale, the normalised implied volatility of the calls has `limsup` equal to
`1 / √(6T)`, as a real number: Gulisashvili's formula at the tail index `3` of that law
(`tailExpMomentIndex_law`). -/
theorem limsup_impliedVol {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω}
    {Q : Measure Ω} {r : ℝ} {T : ℝ≥0} (hN : M.IsMoneyMarket r)
    (hQ : M.IsPricingMeasure T Q) (hlaw : Q.map (M.asset () T) = law) (hT : 0 < T) {I : ℝ → ℝ}
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(6 * T) :=
  limsup_impliedVol_of_tailExpMomentIndex_eq hN hQ hT
    (by rw [Market.price_pay_obs_eq_integral_map hN, hlaw]
        exact mul_pos (exp_pos _) integral_id_law_pos)
    (by rw [hlaw, tailExpMomentIndex_law]) hI

/-- **The `limsup` for the laws with a density.** In a market with the money-market numéraire
`e^{rt}` whose asset at `T > 0` has, under a pricing measure `Q`, the law `spreadLaw c` with
`c ≥ 0` (the masses of the law on the ramps, spread over the intervals of width
`min (1/2) (exp (−c · scale (n + 1)))` to the right of the atoms), the normalised implied
volatility of the calls has `limsup` equal to `1 / √(2 T · min (3, 1 + c))`, as a real number:
Gulisashvili's formula at the tail index of that law (`tailExpMomentIndex_spreadLaw`). Its
exponential-moment index is `1` for every `c` (`expMomentIndex_spreadLaw`), so Piterbarg's
formula would give `1 / √(2T)`: the two agree at `c = 0` only. -/
theorem limsup_impliedVol_spreadLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω}
    {Q : Measure Ω} {r : ℝ} {T : ℝ≥0} (hN : M.IsMoneyMarket r)
    (hQ : M.IsPricingMeasure T Q) {c : ℝ} (hc : 0 ≤ c)
    (hlaw : Q.map (M.asset () T) = spreadLaw c) (hT : 0 < T) {I : ℝ → ℝ}
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(2 * T * min 3 (1 + c)) := by
  have hpos : (0 : ℝ) < min 3 (1 + c) := lt_min (by norm_num) (by linarith)
  have h := Market.limsup_impliedVol_eq_of_tailExpMomentIndex_eq hN hQ
    (strictMono_scale.monotone.monotoneOn _) tendsto_scale_div_log hT
    (by rw [Market.price_pay_obs_eq_integral_map hN, hlaw]
        exact mul_pos (exp_pos _) (integral_id_spreadLaw_pos c)) hI
    (p := Real.toNNReal (min 3 (1 + c))) (Real.toNNReal_pos.2 hpos)
    (by rw [hlaw, tailExpMomentIndex_spreadLaw hc, ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_min,
      ENNReal.ofReal_ofNat])
  rwa [Real.coe_toNNReal _ hpos.le] at h

end TriplingScale

open TriplingScale in
/-- **Formula (55) fails in the generality in which Gulisashvili states it**: a
`PiterbargCounterexample` exists. The witnesses are the tripling scale, with the masses of the
law on its ramps each spread over a short interval to the right of its atom
(`TriplingScale.spreadLaw 2`, with indices `1` and `3` like the atomic `TriplingScale.law`), and
the market in which the discounted value `e^{−rT} X`, for `X` of the law, is revealed at an
independent time, uniform on `(0, T]`: a pure-law model, so nothing is claimed for diffusion or
local-volatility models. -/
theorem exists_not_piterbargFormula : Nonempty PiterbargCounterexample := by
  refine ⟨⟨spreadLaw 2, scale, inferInstance, spreadLaw_absolutelyContinuous 2,
    ae_spreadLaw_pos 2, integrable_pow_spreadLaw 2, spreadLaw_Ioi_ne_zero 2, continuous_scale,
    strictMono_scale, fun u hu ↦ scale_pos hu, tendsto_scale_div_log, not_hasNoSharpRises_scale,
    fun p ↦ integrable_exp_spreadLaw_iff 2, fun r T hT ↦ ?_⟩⟩
  have hidx : tailExpMomentIndex (spreadLaw 2) scale = 3 :=
    tailExpMomentIndex_spreadLaw_of_two_le le_rfl
  obtain ⟨M, Q, x₀, hM, h0, hlaw, hex, hnot⟩ :=
    exists_market_not_piterbargFormula_of_lt (strictMono_scale.monotone.monotoneOn _)
      tendsto_scale_div_log (integrable_id_spreadLaw 2) ((ae_spreadLaw_pos 2).mono fun _ h ↦ h.le)
      (spreadLaw_Ioi_ne_zero 2) (by rw [expMomentIndex_spreadLaw, hidx]; norm_num) r hT
  exact ⟨M, Q, x₀, hM, h0, hlaw, hex, fun I hI ↦
    ⟨limsup_impliedVol_of_tailExpMomentIndex_eq hM.isMoneyMarket (hM.isPricingMeasure T) hT
      (hM.price_pay_obs_pos T) (by rw [hlaw, hidx]) hI, hnot I hI⟩⟩

end MathFinLib
