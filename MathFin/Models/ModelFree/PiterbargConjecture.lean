/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Models.ModelFree.MarketImpliedVol
public import MathFin.Pricing.RevealedMarket
public import MathFin.Probability.Laws.SharpRises
public import MathFin.Probability.Laws.TriplingScale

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
`ρ`-integrable. Gulisashvili proved the formula with `p̂_w = tailExpMomentIndex ρ w` in place of
`p̃_w` (his Theorem 4.2), showed `p̃_w ≤ p̂_w`, observed that (55) is therefore equivalent to
`p̂_w ≤ p̃_w`, and proved that inequality under a regularity condition (57) on `w`. He closes the
section with a scale of flats and steep ramps for which (57) fails; whether (55) fails there, his
paper does not say.

This file proves his theorem and decides formula (55): it holds in a market exactly when the two
indices agree, and in every market of his class whose asset has all moments finite at the maturity
exactly when the scale satisfies (57).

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
  positive probability. And only then: for every scale with sharp rises some law with all moments
  finite refutes it (`exists_not_piterbargFormula_of_not_hasNoSharpRises`,
  `forall_piterbargFormula_iff_hasNoSharpRises`).
* The universal claim, that formula (55) holds for every positive increasing `w` with
  `w K / log K → ∞`, is therefore false: for one such `w` it fails. The counterexample is
  explicit. The tripling scale is continuous and strictly increasing, with steep ramps, and it
  fails (57) (`TriplingScale.not_hasNoSharpRises_scale`). For the law with mass proportional to
  `exp (−w n)` at `n = 1, 2, 3, …` the two indices are `1` and `3` (`TriplingScale.lean`), and in
  every market with the money-market numéraire whose asset has that law at `T > 0` under a
  pricing measure the `limsup` is `1 / √(6T)`, not the `1 / √(2T)` the formula predicts
  (`TriplingScale.limsup_impliedVol`). The same masses spread over short intervals give a law
  with a density and the same two indices (`TriplingScale.spreadLaw`,
  `TriplingScale.limsup_impliedVol_spreadLaw`), and that is the law of the statement of record
  (`exists_not_piterbargFormula`).

The markets. Gulisashvili's standing assumptions are a nonnegative price process that starts at a
constant `x₀ > 0`, almost surely, and whose discounted price is a martingale under the pricing
measure, at a rate `r ≥ 0`; his class `PF_∞` asks for calls with a positive price at every
positive maturity and every large strike. Formula (55) at the maturity `T` reads the law of the
asset at `T` alone, so the theorem and the equivalence with the equality of the indices are stated
for a pricing measure up to `T` and a positive price of the asset delivered at `T` (the spot `x₀`,
`Market.IsPricingMeasure.price_pay_obs_of_ae_eq`), and the sufficiency of (57) asks in addition
that the asset at `T` be nonnegative, almost surely. Every refuting market, that of the
counterexample and those of the necessity half of the criterion, satisfies all of his assumptions
at every rate `r ≥ 0`, and the same conditions at a negative rate: the positive part of the
terminal value is revealed at an independent time, uniform on `(0, T]`, and the asset is quoted at
its discounted mean before (`Market.exists_isPricingMeasure_forall_maturity`); its price starts at
`x₀` and is nonnegative in every scenario. The criterion quantifies over the markets of his class,
with `r ≥ 0` and the start at `x₀` almost sure, as he has it.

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
* `exists_market_not_piterbargFormula_of_lt`: a law on the nonnegative reals with a finite mean,
  unbounded support and `p̃_w < p̂_w` refutes the formula, at every rate and maturity `T > 0`, in a
  market of Gulisashvili's class.
* `exists_not_piterbargFormula_of_not_hasNoSharpRises`: if the scale has sharp rises, some law
  with all moments finite refutes the formula in such a market, at every rate and maturity
  `T > 0`.
* `forall_piterbargFormula_iff_hasNoSharpRises`: the formula holds in every market of
  Gulisashvili's class whose asset at the maturity has all moments finite if and only if the scale
  has no sharp rises.
* `TriplingScale.limsup_impliedVol_of_tailExpMomentIndex_eq`, `TriplingScale.limsup_impliedVol`,
  `TriplingScale.limsup_impliedVol_spreadLaw`: in a market with the money-market numéraire whose
  asset at `T > 0` has, under a pricing measure up to `T`, a law of tail index `3` in the tripling
  scale and a positive price when delivered at `T`, the normalised implied volatility has `limsup`
  equal to `1 / √(6T)`; so it does for the law on the ramps and for the same masses spread over
  short intervals.
* `exists_not_piterbargFormula`: the statement of record. There are a probability law with a
  density, all moments finite and unbounded support, and a continuous, strictly increasing scale
  `w`, positive on `(0, ∞)` with `w K / log K → ∞` and with sharp rises, such that `exp (p · w)`
  is integrable exactly for `p < 1`, and at every rate and maturity `T > 0` there is a market
  with the properties of Gulisashvili's class (of the class when `r ≥ 0`) whose asset has that
  law at `T`, with an implied volatility at large strikes; every such implied volatility has
  `limsup` equal to `1 / √(6T)` and not the `1 / √(2T)` of Piterbarg's formula.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 1 (the standing assumptions and the class
  `PF_∞`) and Section 4
* [Piterbarg, *Implied volatility smile asymptotics when all moments are finite*][Piterbarg2004]
* [Lee, *The moment formula for implied volatility at extreme strikes*][Lee2004]

## Tags

Piterbarg's conjecture, implied volatility asymptotics, large strike, all moments finite,
exponential moment, counterexample, moment formula, MSC 91G20, MSC 60E05, JEL G13
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set MathFin.Contracts
open scoped ENNReal NNReal Topology

namespace Market

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ}
  {T : ℝ≥0}

/-- **Piterbarg's formula** (Gulisashvili's formula (55)) for a function `I`, read as an implied
volatility of the calls of maturity `T` that `Q` prices in the market `M`
(`IsLargeStrikeImpliedVol`; the definition does not ask this of `I`):
`limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p̃_w)`, where `p̃_w` is the exponential-moment
index (`expMomentIndex`) of the `Q`-law of the asset at `T`. It is an identity in `ℝ≥0∞`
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
hypothesis of `MathFin.limsup_impliedVol_le_piterbargValue` at the rate `p̂_w`. -/
theorem limsup_impliedVol_le_piterbargValue {w I : ℝ → ℝ}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hT : 0 < T)
    (hS : 0 < M.price Q (.pay T (.obs () T))) (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop
      ≤ piterbargValue T (tailExpMomentIndex (Q.map (M.asset () T)) w) := by
  refine MathFin.limsup_impliedVol_le_piterbargValue (r := r) hw (NNReal.coe_pos.2 hT) hS hI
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
is the hypothesis of `MathFin.piterbargValue_le_limsup_impliedVol` at the rate `p̂_w`. -/
theorem piterbargValue_le_limsup_impliedVol {w I : ℝ → ℝ}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q)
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
  refine MathFin.piterbargValue_le_limsup_impliedVol (r := r) hw (NNReal.coe_pos.2 hT) hS hI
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
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q)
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
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q)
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
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q)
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
theorem not_piterbargFormula_of_lt {w I : ℝ → ℝ} (hN : ∀ t ω, M.numeraire t ω = rexp (r * t))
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
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q)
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
theorem piterbargFormula_id {I : ℝ → ℝ} (hN : ∀ t ω, M.numeraire t ω = rexp (r * t))
    (hQ : M.IsPricingMeasure T Q) (hT : 0 < T) (hnn : ∀ᵐ ω ∂Q, 0 ≤ M.asset () T ω)
    (hS : 0 < M.price Q (.pay T (.obs () T))) (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    M.PiterbargFormula Q id T I :=
  piterbargFormula_of_hasNoSharpRises hN hQ (monotone_id.monotoneOn _) tendsto_div_log_atTop
    hasNoSharpRises_id hT hnn hS hI

end Market

/-! ### Laws with an index gap -/

/-- **A law with `p̃_w < p̂_w` refutes Piterbarg's formula in a market of Gulisashvili's class.**
Let `ρ` be a probability law on the nonnegative reals with a finite mean and unbounded support,
and let `w` be nondecreasing on `(0, ∞)` with `w K / log K → ∞`. If
`expMomentIndex ρ w < tailExpMomentIndex ρ w`, then at every rate `r` and maturity `T > 0` there
are a market with the money-market numéraire `e^{rt}` and a measure `Q` such that

* `Q` is a pricing measure up to every horizon;
* the asset is a constant `x₀ > 0` at time `0` and nonnegative at every date, in every scenario;
* the `Q`-law of the asset at `T` is `ρ`;
* every call of positive maturity, at every strike, has a positive price;
* the calls of maturity `T` have an implied volatility at all large strikes, and no such implied
  volatility satisfies Piterbarg's formula.

The market is that of `Market.exists_isPricingMeasure_forall_maturity`: the upper half of
Gulisashvili's formula puts the `limsup` at or below the value at `p̂_w`, strictly below the value
at `p̃_w` (`Market.not_piterbargFormula_of_lt`). -/
theorem exists_market_not_piterbargFormula_of_lt {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {w : ℝ → ℝ} (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hint : Integrable (fun x : ℝ ↦ x) ρ)
    (hnn : ∀ᵐ x ∂ρ, 0 ≤ x) (hsupp : ∀ K, ρ (Ioi K) ≠ 0)
    (hlt : expMomentIndex ρ w < tailExpMomentIndex ρ w) (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)),
      (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ (∀ T', M.IsPricingMeasure T' Q) ∧
      (∃ x₀, 0 < x₀ ∧ ∀ ω, M.asset () 0 ω = x₀) ∧ (∀ t ω, 0 ≤ M.asset () t ω) ∧
      Q.map (M.asset () T) = ρ ∧
      (∀ (t : ℝ≥0) (K : ℝ), 0 < t → 0 < M.price Q (europeanCall K t)) ∧
      (∃ I, M.IsLargeStrikeImpliedVol Q r T I) ∧
      ∀ I, M.IsLargeStrikeImpliedVol Q r T I → ¬M.PiterbargFormula Q w T I := by
  obtain ⟨M, Q, hN, hQ, ⟨x₀, hx₀, h0⟩, hnnM, hlaw, hC⟩ :=
    Market.exists_isPricingMeasure_forall_maturity ρ hint hnn hsupp r hT
  have hS : 0 < M.price Q (.pay T (.obs () T)) := by
    rwa [(hQ T).price_pay_obs_of_ae_eq (hN 0) () (.of_forall h0) le_rfl]
  have hsupp' (K : ℝ) : Q (M.asset () T ⁻¹' Ioi K) ≠ 0 := by
    rw [← Measure.map_apply (M.measurable_asset () T) measurableSet_Ioi, hlaw]
    exact hsupp K
  exact ⟨M, Q, hN, hQ, ⟨x₀, hx₀, h0⟩, hnnM, hlaw, hC,
    (hQ T).exists_isLargeStrikeImpliedVol hN (.of_forall (hnnM T)) hT hsupp', fun I hI ↦
      Market.not_piterbargFormula_of_lt hN hmono hw hT hS hI (by rwa [hlaw])⟩

/-- **Gulisashvili's condition is necessary for Piterbarg's formula to hold for every law.** Let
the scale `w` be nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm. If `w` has
sharp rises, that is, if it fails Gulisashvili's condition (57), then there is a probability law
on the positive reals, with all moments finite and unbounded support, that refutes Piterbarg's
formula at every rate `r` and maturity `T > 0` in a market with the properties of Gulisashvili's
class, and of the class when `r ≥ 0`: a market with the money-market numéraire `e^{rt}` and a
measure `Q` that prices it up to every horizon, whose asset is a constant `x₀ > 0` at time `0`,
is nonnegative at every date and has that law at `T`, in which every call of positive maturity
has a positive price, the calls of maturity `T` have an implied volatility at all large strikes,
and none satisfies the formula. In
the proof the law has its atoms at sharp rises of the scale; the statement asserts that such a
law exists, not its form. -/
theorem exists_not_piterbargFormula_of_not_hasNoSharpRises {w : ℝ → ℝ}
    (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (h : ¬HasNoSharpRises w) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      ∀ (r : ℝ) (T : ℝ≥0), 0 < T → ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)),
        (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ (∀ T', M.IsPricingMeasure T' Q) ∧
        (∃ x₀, 0 < x₀ ∧ ∀ ω, M.asset () 0 ω = x₀) ∧ (∀ t ω, 0 ≤ M.asset () t ω) ∧
        Q.map (M.asset () T) = ρ ∧
        (∀ (t : ℝ≥0) (K : ℝ), 0 < t → 0 < M.price Q (europeanCall K t)) ∧
        (∃ I, M.IsLargeStrikeImpliedVol Q r T I) ∧
        ∀ I, M.IsLargeStrikeImpliedVol Q r T I → ¬M.PiterbargFormula Q w T I := by
  obtain ⟨ε, hε, hfreq⟩ := not_hasNoSharpRises_iff.1 h
  obtain ⟨x, hxw, hx1, hmom, htail⟩ := exists_atoms_tailExpMomentIndex_ge hmono hpos hw hε hfreq
  have := isProbabilityMeasure_expAtomLaw hxw
  have hae : ∀ᵐ y ∂expAtomLaw w x, 0 < y :=
    ae_expAtomLaw_of_forall fun n ↦ (by positivity : (0 : ℝ) < n + 1).trans_le (hx1 n)
  refine ⟨expAtomLaw w x, inferInstance, hae, hmom, expAtomLaw_Ioi_ne_zero hxw hx1, fun r T hT ↦
    exists_market_not_piterbargFormula_of_lt hmono hw (by simpa using hmom 1)
      (hae.mono fun _ h ↦ h.le) (expAtomLaw_Ioi_ne_zero hxw hx1) ?_ r hT⟩
  rw [expMomentIndex_expAtomLaw hxw]
  exact (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε).ne').trans_le htail

/-! ### The criterion -/

/-- **Piterbarg's formula holds in every market of Gulisashvili's class exactly when the scale has
no sharp rises.** Let `w` be nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm.
Consider the markets with the money-market numéraire `e^{rt}` at a rate `r ≥ 0` and a measure `Q`
that prices them up to every horizon, whose asset is `Q`-almost surely a constant `x₀ > 0` at
time `0` and nonnegative at every date, and in which every call of positive maturity, at every
strike, has a positive price: Gulisashvili's standing assumptions and his class `PF_∞`.
Piterbarg's formula holds for every such market, every maturity `T > 0` at which the asset has all
moments finite and every implied volatility of the calls of that maturity at large strikes, if
and only if `w` satisfies Gulisashvili's condition (57).

Sufficiency is `Market.piterbargFormula_of_hasNoSharpRises`, which needs less: any real rate, a
pricing measure up to `T`, an asset that is almost surely nonnegative at `T` and a positive price
of the asset delivered at `T`. For necessity, a scale with sharp rises carries a law with all
moments finite that refutes the formula in a market of the class
(`exists_not_piterbargFormula_of_not_hasNoSharpRises`); the proof takes the rate `0` and the
maturity `1`, and that theorem gives such a market at every rate and maturity. -/
theorem forall_piterbargFormula_iff_hasNoSharpRises {w : ℝ → ℝ} (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (M : Market Unit Ω) (Q : Measure Ω) (r : ℝ) (T : ℝ≥0)
        (I : ℝ → ℝ), 0 ≤ r → (∀ t ω, M.numeraire t ω = rexp (r * t)) →
        (∀ T', M.IsPricingMeasure T' Q) → (∃ x₀, 0 < x₀ ∧ ∀ᵐ ω ∂Q, M.asset () 0 ω = x₀) →
        (∀ t ω, 0 ≤ M.asset () t ω) →
        (∀ (t : ℝ≥0) (K : ℝ), 0 < t → 0 < M.price Q (europeanCall K t)) → 0 < T →
        (∀ k : ℕ, Integrable (fun ω ↦ M.asset () T ω ^ k) Q) →
        M.IsLargeStrikeImpliedVol Q r T I → M.PiterbargFormula Q w T I) ↔
      HasNoSharpRises w := by
  refine ⟨fun h ↦ by_contra fun hns ↦ ?_,
    fun h57 Ω _ M Q r T I _ hN hQ ⟨x₀, hx₀, h0⟩ hnn _ hT _ hI ↦
      Market.piterbargFormula_of_hasNoSharpRises hN (hQ T) hmono hw h57 hT (.of_forall (hnn T))
        (by rwa [(hQ T).price_pay_obs_of_ae_eq (hN 0) () h0 le_rfl]) hI⟩
  obtain ⟨ρ, _, -, hmom, -, hmk⟩ :=
    exists_not_piterbargFormula_of_not_hasNoSharpRises hmono hpos hw hns
  obtain ⟨M, Q, hN, hQ, hx₀, hnn, hlaw, hC, ⟨I, hI⟩, hnot⟩ := hmk 0 1 one_pos
  -- the moments of the asset at the maturity are those of the law
  exact hnot I hI (h (ℝ × ℝ) M Q 0 1 I le_rfl hN hQ
    (hx₀.imp fun _ hx ↦ ⟨hx.1, .of_forall hx.2⟩) hnn hC one_pos (fun k ↦
    (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable
      (M.measurable_asset () 1).aemeasurable).1 (hlaw ▸ hmom k)) hI)

/-! ### The counterexample -/

namespace TriplingScale

/-- **The `limsup` at the tail index `3`.** In a market with the money-market numéraire `e^{rt}`
and a pricing measure `Q` up to `T > 0`, in which the asset delivered at `T` has a positive
price, if the law of the asset at `T` has tail index `3` in the tripling scale, then the
normalised implied volatility of the calls has `limsup` equal to `1 / √(6T)`, as a real number:
Gulisashvili's formula at `p̂ = 3` (`Market.limsup_impliedVol_eq_of_tailExpMomentIndex_eq`). -/
theorem limsup_impliedVol_of_tailExpMomentIndex_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ} {T : ℝ≥0}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q) (hT : 0 < T)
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
    {Q : Measure Ω} {r : ℝ} {T : ℝ≥0} (hN : ∀ t ω, M.numeraire t ω = rexp (r * t))
    (hQ : M.IsPricingMeasure T Q) (hlaw : Q.map (M.asset () T) = law) (hT : 0 < T) {I : ℝ → ℝ}
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(6 * T) :=
  limsup_impliedVol_of_tailExpMomentIndex_eq hN hQ hT
    (by rw [Market.price_pay_obs_eq_integral_map hN, hlaw]
        exact mul_pos (exp_pos _) integral_id_law_pos)
    (by rw [hlaw, tailExpMomentIndex_law]) hI

/-- **The `limsup` of the counterexample, for the law with a density.** The same conclusion when
the asset at `T` has the law `spreadLaw`, the masses of the law on the ramps spread over short
intervals to the right of the atoms: its tail index is `3` too (`tailExpMomentIndex_spreadLaw`). -/
theorem limsup_impliedVol_spreadLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω}
    {Q : Measure Ω} {r : ℝ} {T : ℝ≥0} (hN : ∀ t ω, M.numeraire t ω = rexp (r * t))
    (hQ : M.IsPricingMeasure T Q) (hlaw : Q.map (M.asset () T) = spreadLaw) (hT : 0 < T)
    {I : ℝ → ℝ} (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(6 * T) :=
  limsup_impliedVol_of_tailExpMomentIndex_eq hN hQ hT
    (by rw [Market.price_pay_obs_eq_integral_map hN, hlaw]
        exact mul_pos (exp_pos _) integral_id_spreadLaw_pos)
    (by rw [hlaw, tailExpMomentIndex_spreadLaw]) hI

end TriplingScale

open TriplingScale in
/-- **Piterbarg's conjecture fails in the generality of formula (55).** There are a probability
law `ρ` on the positive reals, with a density with respect to Lebesgue measure, all moments finite
and unbounded support, and a scale `w`, continuous, strictly increasing, positive on `(0, ∞)`,
with `w K / log K → ∞` and with sharp rises (it fails Gulisashvili's condition (57)), such that
`exp (p · w)` is `ρ`-integrable exactly for `p < 1`, and for every rate `r` and maturity `T > 0`
there are a market with the money-market numéraire `e^{rt}` and a measure `Q` such that

* `Q` is a pricing measure up to every horizon;
* the asset is a constant `x₀ > 0` at time `0` and nonnegative at every date, in every scenario;
* the `Q`-law of the asset at `T` is `ρ`;
* every call of positive maturity, at every strike, has a positive price;
* the calls of maturity `T` have a Black–Scholes implied volatility at all large strikes, every
  such implied volatility `I` has `limsup I K · √(w K) / log K = 1 / √(6T)`, and none satisfies
  Piterbarg's formula, whose right side is `1 / √(2T)`.

The first, second and fourth, with the money-market numéraire, are Gulisashvili's standing
assumptions and his class `PF_∞` when `r ≥ 0`; the third says which law the market realises. The
witnesses are the tripling scale, the masses of the law on its ramps, each spread over a short
interval to the right of its atom (`TriplingScale.spreadLaw`, with indices `1` and `3` like the
atomic `TriplingScale.law`), and the market in which the discounted value `e^{−rT} X`, for `X` of
that law, is revealed at an independent time, uniform on `(0, T]`. The statement asserts that such
a law and scale exist, not their form. -/
theorem exists_not_piterbargFormula :
    ∃ (ρ : Measure ℝ) (w : ℝ → ℝ), IsProbabilityMeasure ρ ∧ ρ ≪ volume ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      Continuous w ∧ StrictMono w ∧ (∀ u, 0 < u → 0 < w u) ∧
      Tendsto (fun K ↦ w K / Real.log K) atTop atTop ∧ ¬HasNoSharpRises w ∧
      (∀ p : ℝ, Integrable (fun x ↦ rexp (p * w x)) ρ ↔ p < 1) ∧
      ∀ (r : ℝ) (T : ℝ≥0), 0 < T → ∃ (M : Market Unit (ℝ × ℝ)) (Q : Measure (ℝ × ℝ)),
        (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ (∀ T', M.IsPricingMeasure T' Q) ∧
        (∃ x₀, 0 < x₀ ∧ ∀ ω, M.asset () 0 ω = x₀) ∧ (∀ t ω, 0 ≤ M.asset () t ω) ∧
        Q.map (M.asset () T) = ρ ∧
        (∀ (t : ℝ≥0) (K : ℝ), 0 < t → 0 < M.price Q (europeanCall K t)) ∧
        (∃ I, M.IsLargeStrikeImpliedVol Q r T I) ∧
        ∀ I, M.IsLargeStrikeImpliedVol Q r T I →
          limsup (fun K ↦ I K * √(w K) / Real.log K) atTop = 1 / √(6 * T) ∧
            ¬M.PiterbargFormula Q w T I := by
  refine ⟨spreadLaw, scale, inferInstance, spreadLaw_absolutelyContinuous, ae_spreadLaw_pos,
    integrable_pow_spreadLaw, spreadLaw_Ioi_ne_zero, continuous_scale, strictMono_scale,
    fun u hu ↦ scale_pos hu, tendsto_scale_div_log, not_hasNoSharpRises_scale,
    fun p ↦ integrable_exp_spreadLaw_iff, fun r T hT ↦ ?_⟩
  obtain ⟨M, Q, hN, hQ, hx₀, hnn, hlaw, hC, hex, hnot⟩ :=
    exists_market_not_piterbargFormula_of_lt (strictMono_scale.monotone.monotoneOn _)
      tendsto_scale_div_log integrable_id_spreadLaw (ae_spreadLaw_pos.mono fun _ h ↦ h.le)
      spreadLaw_Ioi_ne_zero
      (by rw [expMomentIndex_spreadLaw, tailExpMomentIndex_spreadLaw]; norm_num) r hT
  exact ⟨M, Q, hN, hQ, hx₀, hnn, hlaw, hC, hex, fun I hI ↦
    ⟨limsup_impliedVol_spreadLaw hN (hQ T) hlaw hT hI, hnot I hI⟩⟩

end MathFin
