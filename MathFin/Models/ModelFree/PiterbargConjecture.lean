/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Models.ModelFree.MarketImpliedVol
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
`p̃_w`, showed `p̃_w ≤ p̂_w`, and proved `p̂_w = p̃_w` under a regularity condition (57) on `w`.

This file proves his theorem and settles the conjecture.

* The `limsup` is `1 / √(2 T p̂_w)` for every scale that is nondecreasing on `(0, ∞)` with
  `w K / log K → ∞` (`Market.limsup_impliedVol_eq_piterbargValue`, his Theorem 4.2): the tail
  index is the rate at which the call prices decay in the scale `w`, and the decay rate of the
  call fixes the growth of the implied volatility.
* So Piterbarg's formula holds exactly when the two indices agree (`Market.piterbargFormula_iff`).
* It holds in every market when the scale has no sharp rises, his condition (57)
  (`Market.piterbargFormula_of_hasNoSharpRises`), and only then: for every scale with sharp rises
  some law with all moments finite refutes it
  (`exists_not_piterbargFormula_of_not_hasNoSharpRises`,
  `forall_piterbargFormula_iff_hasNoSharpRises`).
* The universal claim, that formula (55) holds for every positive increasing `w` with
  `w K / log K → ∞`, is therefore false: for one such `w` it fails. The counterexample is
  explicit. The tripling scale is continuous and strictly increasing, with steep ramps, and it
  fails (57) (`TriplingScale.not_hasNoSharpRises`). For the law with mass proportional to
  `exp (−w n)` at `n = 1, 2, 3, …` the two indices are `1` and `3` (`TriplingScale.lean`), and in
  every market with that terminal law the `limsup` is `1 / √(6T)`, not the `1 / √(2T)` the
  formula predicts (`TriplingScale.limsup_impliedVol`, `exists_not_piterbargFormula`).

Two limits of what is stated. The market of the counterexample is a one-date market
(`Market.exists_isPricingMeasure_asset_eq`): before `T` its asset is quoted at its discounted
mean, so only the calls of maturity `T` are concerned, while Gulisashvili's class `PF_∞` asks for
calls that are worth something at every maturity. Formula (55) at `T` reads the law of the asset
at `T` alone, and a price process with that law at `T` and such calls at every maturity exists
(let the discounted asset jump from its mean to its terminal value at an independent uniform
time before `T`); it is not constructed here. And formula numbers are those of
arXiv:1007.5353v1: (55) is Gulisashvili's adaptation of the conjecture of Piterbarg's working
paper, which was not available.

## Main definitions

* `piterbargValue`: the value `1 / √(2 T p)` of the formula at an index `p ∈ [0, ∞]`, in `ℝ≥0∞`.
* `Market.PiterbargFormula`: formula (55) for the law of the asset at `T`.

## Main results

* `Market.limsup_impliedVol_eq_piterbargValue`: Gulisashvili's formula, the `limsup` is the value
  at the tail index.
* `Market.piterbargFormula_iff`: Piterbarg's formula holds if and only if
  `expMomentIndex ρ w = tailExpMomentIndex ρ w`.
* `Market.not_piterbargFormula_of_lt`: it fails when `expMomentIndex ρ w < tailExpMomentIndex ρ w`,
  under weaker hypotheses on the measure.
* `Market.piterbargFormula_of_hasNoSharpRises`: it holds for a scale with no sharp rises.
* `exists_not_piterbargFormula_of_not_hasNoSharpRises`: if the scale has sharp rises, some law
  with all moments finite refutes the formula in its market.
* `forall_piterbargFormula_iff_hasNoSharpRises`: the formula holds in every market if and only if
  the scale has no sharp rises.
* `TriplingScale.limsup_impliedVol`: in a market whose asset at `T` has the tripling law, the
  normalised implied volatility has `limsup` equal to `1 / √(6T)`.
* `exists_not_piterbargFormula`: the statement of record. There are a probability law with all
  moments finite and unbounded support, and a continuous, strictly increasing scale `w`, positive
  on `(0, ∞)` with `w K / log K → ∞`, such that `exp (p · w)` is integrable exactly for `p < 1`,
  and at every rate and maturity the market of that law has an implied volatility at large
  strikes, with `limsup` equal to `1 / √(6T)` and not the `1 / √(2T)` of Piterbarg's formula.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4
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

/-! ### The value of the formula -/

/-- **The value of Piterbarg's formula** at an index `p ∈ [0, ∞]`: `1 / √(2 T p)` as an element
of `ℝ≥0∞`, which is `∞` at `p = 0` and `0` at `p = ∞`. Piterbarg's formula reads it at the
exponential-moment index and Gulisashvili's at the tail index. -/
noncomputable def piterbargValue (T : ℝ≥0) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ((ENNReal.ofReal (2 * T) * p) ^ (1 / 2 : ℝ))⁻¹

theorem piterbargValue_coe {T p : ℝ≥0} (hT : 0 < T) (hp : 0 < p) :
    piterbargValue T p = ENNReal.ofReal (1 / √(2 * T * p)) := by
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have hp' : (0 : ℝ) < p := NNReal.coe_pos.2 hp
  rw [piterbargValue, ← ENNReal.ofReal_coe_nnreal (p := p), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.sqrt_eq_rpow, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity)]

@[simp] theorem piterbargValue_zero (T : ℝ≥0) : piterbargValue T 0 = ∞ := by
  simp [piterbargValue]

theorem piterbargValue_top {T : ℝ≥0} (hT : 0 < T) : piterbargValue T ∞ = 0 := by
  simp [piterbargValue, ENNReal.mul_top, hT.ne']

/-- The value of the formula is strictly decreasing in the index: a faster decay of the tail
means a smaller implied volatility. -/
theorem strictAnti_piterbargValue {T : ℝ≥0} (hT : 0 < T) : StrictAnti (piterbargValue T) :=
  fun _ _ hxy ↦ ENNReal.inv_lt_inv.2 (ENNReal.rpow_lt_rpow
    (ENNReal.mul_lt_mul_right (by simpa using hT.ne') ENNReal.ofReal_ne_top hxy) (by norm_num))

theorem continuous_piterbargValue (T : ℝ≥0) : Continuous (piterbargValue T) :=
  continuous_inv.comp
    (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top))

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
call prices by `A · exp (−q · w K)`, so the normalised implied volatility is eventually at most
`1 / √(2Tp)` for every `p < q`. -/
theorem limsup_impliedVol_le_piterbargValue {w I : ℝ → ℝ}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hT : 0 < T)
    (hS : 0 < M.price Q (.pay T (.obs () T))) (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop
      ≤ piterbargValue T (tailExpMomentIndex (Q.map (M.asset () T)) w) := by
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  set ρ := Q.map (M.asset () T)
  -- it is enough to bound the `limsup` by the value at every index below `p̂_w`
  suffices h : ∀ p : ℝ≥0, 0 < p → (p : ℝ≥0∞) < tailExpMomentIndex ρ w →
      limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop ≤ piterbargValue T p by
    rcases eq_or_ne (tailExpMomentIndex ρ w) 0 with h0 | h0
    · rw [h0, piterbargValue_zero]
      exact le_top
    · have : NeZero (tailExpMomentIndex ρ w) := ⟨h0⟩
      refine ge_of_tendsto (x := 𝓝[<] tailExpMomentIndex ρ w)
        (((continuous_piterbargValue T).tendsto _).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [piterbargValue_zero]
        exact le_top
      · lift x to ℝ≥0 using (hx.trans_le le_top).ne
        exact h x (pos_iff_ne_zero.2 (by simpa using hx0)) hx
  intro p hp0 hp
  have hp0' : (0 : ℝ) < p := NNReal.coe_pos.2 hp0
  -- an exponent `q > p` with a finite tail integral
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 hp
  obtain ⟨hqfin, hq⟩ := lt_iSup_iff.1 hq
  have hpq : (p : ℝ) < q := by exact_mod_cast hq
  set c := 1 / √(2 * T * p) with hc
  have hc0 : 0 < c := by positivity
  have hcq : 1 / (2 * c ^ 2 * T) < q := by
    have : 1 / (2 * c ^ 2 * T) = p := by
      rw [hc, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [this]
    exact hpq
  -- the call prices are `O(exp (−q w))`
  have hC : ∀ᶠ K in atTop, M.price Q (europeanCall K T) ≤
      rexp (-(r * T)) *
        (∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))) ∂ρ).toReal *
          rexp (-q * w K) := by
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [price_europeanCall_eq_integral_map hN, neg_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_call_le_mul_exp hmono q.2 hK hqfin.ne)
      (exp_pos _).le
  rw [piterbargValue_coe hT hp0]
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_impliedVol_le (r := r) hw hc0 hT' hS hI hC hcq,
    (tendsto_atTop_of_tendsto_div_log hw).eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with K hK hWK hLK
  apply ENNReal.ofReal_le_ofReal
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  rw [div_le_iff₀ hLK]
  calc I K * √(w K) ≤ c * Real.log K / √(w K) * √(w K) := by gcongr
    _ = c * Real.log K := by field_simp

/-- **The lower half of Gulisashvili's formula.** Under a pricing measure,
`1 / √(2 T p̂_w) ≤ limsup I K · √(w K) / log K`: for `p > p̂_w` the call prices are at least
`e^{−rT} exp (−p · w K)` at arbitrarily large strikes (`frequently_exp_le_integral_call`), so the
normalised implied volatility is frequently at least `c` for every `c < 1 / √(2Tp)`. -/
theorem piterbargValue_le_limsup_impliedVol {w I : ℝ → ℝ}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    piterbargValue T (tailExpMomentIndex (Q.map (M.asset () T)) w)
      ≤ limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop := by
  have := hQ.isProb
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have hX := M.measurable_asset () T
  set ρ := Q.map (M.asset () T)
  have : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (Q.map (M.asset () T)))
  have hintρ : Integrable (fun x : ℝ ↦ x) ρ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hX.aemeasurable).2
      (hQ.integrable_asset_of_numeraire_exp hN)
  -- it is enough to bound the `limsup` below by the value at every index above `p̂_w`
  suffices h : ∀ p : ℝ≥0, tailExpMomentIndex ρ w < p → piterbargValue T p
      ≤ limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop by
    rcases eq_or_ne (tailExpMomentIndex ρ w) ∞ with h0 | h0
    · rw [h0, piterbargValue_top hT]
      exact zero_le
    · have : (𝓝[>] tailExpMomentIndex ρ w).NeBot :=
        nhdsGT_neBot_of_exists_gt ⟨∞, lt_top_iff_ne_top.2 h0⟩
      refine le_of_tendsto (x := 𝓝[>] tailExpMomentIndex ρ w)
        (((continuous_piterbargValue T).tendsto _).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rcases eq_or_ne x ∞ with rfl | hx0
      · rw [piterbargValue_top hT]
        exact zero_le
      · lift x to ℝ≥0 using hx0
        exact h x hx
  intro p hp
  have hp0 : 0 < p := by exact_mod_cast (zero_le (a := tailExpMomentIndex ρ w)).trans_lt hp
  have hp0' : (0 : ℝ) < p := NNReal.coe_pos.2 hp0
  -- the call prices are frequently at least `e^{−rT} exp (−p w)`
  have hfreq : ∃ᶠ K in atTop,
      rexp (-(r * T)) * rexp (-(p : ℝ) * w K) ≤ M.price Q (europeanCall K T) := by
    refine (frequently_exp_le_integral_call hmono hintρ (p := p)
      (by rwa [ENNReal.ofReal_coe_nnreal])).mono fun K hK ↦ ?_
    rw [price_europeanCall_eq_integral_map hN, show -r * (T : ℝ) = -(r * T) from neg_mul _ _]
    exact mul_le_mul_of_nonneg_left hK (exp_pos _).le
  have hposw : ∀ᶠ K in atTop, 0 < w K ∧ 0 < Real.log K := by
    filter_upwards [(tendsto_atTop_of_tendsto_div_log hw).eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with K h1 h2 using ⟨h1, h2⟩
  rw [piterbargValue_coe hT hp0]
  -- every `c` below `1 / √(2Tp)` is frequently below the normalised implied volatility
  refine ENNReal.le_of_forall_pos_nnreal_lt fun c hc0 hc ↦ ?_
  have hc0' : (0 : ℝ) < c := NNReal.coe_pos.2 hc0
  have hc' : (c : ℝ) < 1 / √(2 * T * p) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hc
  have hcp : (p : ℝ) < 1 / (2 * (c : ℝ) ^ 2 * T) := by
    have h1 : (c : ℝ) ^ 2 < 1 / (2 * T * p) := by
      have := pow_lt_pow_left₀ hc' hc0'.le two_ne_zero
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
    rw [lt_div_iff₀ (by positivity)]
    calc (p : ℝ) * (2 * (c : ℝ) ^ 2 * T) = (c : ℝ) ^ 2 * (2 * T * p) := by ring
      _ < 1 := (lt_div_iff₀ (by positivity)).1 h1
  rw [← ENNReal.ofReal_coe_nnreal]
  refine le_limsup_of_frequently_le' (((frequently_le_impliedVol (r := r) hw hc0' hT' hS
    (exp_pos _) hI hfreq hcp).and_eventually hposw).mono ?_)
  rintro K ⟨hK, hWK, hLK⟩
  apply ENNReal.ofReal_le_ofReal
  have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
  rw [le_div_iff₀ hLK]
  calc (c : ℝ) * Real.log K = c * Real.log K / √(w K) * √(w K) := by field_simp
    _ ≤ I K * √(w K) := by gcongr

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

/-! ### Piterbarg's formula holds exactly when the two indices agree -/

/-- **Piterbarg's formula holds if and only if the two indices agree**: by Gulisashvili's formula
the `limsup` is the value at `p̂_w`, and the value is strictly decreasing in the index. -/
theorem piterbargFormula_iff {w I : ℝ → ℝ}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    M.PiterbargFormula Q w T I ↔
      expMomentIndex (Q.map (M.asset () T)) w = tailExpMomentIndex (Q.map (M.asset () T)) w := by
  rw [PiterbargFormula, limsup_impliedVol_eq_piterbargValue hN hQ hmono hw hT hS hI,
    (strictAnti_piterbargValue hT).injective.eq_iff, eq_comm]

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
    (strictAnti_piterbargValue hT hlt)).ne hP

/-- **Piterbarg's formula holds for a scale with no sharp rises** (Gulisashvili's Remark 4.5).
In a market with the money-market numéraire and a pricing measure `Q` up to `T > 0` under which
the asset at `T` is positive almost surely, if the scale `w` is nondecreasing on `(0, ∞)`,
dominates the logarithm and satisfies Gulisashvili's condition (57), then every implied
volatility of the calls at large strikes satisfies Piterbarg's formula: under (57) the two
indices agree (`tailExpMomentIndex_le_expMomentIndex`). -/
theorem piterbargFormula_of_hasNoSharpRises {w I : ℝ → ℝ}
    (hN : ∀ t ω, M.numeraire t ω = rexp (r * t)) (hQ : M.IsPricingMeasure T Q)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (h57 : HasNoSharpRises w) (hT : 0 < T) (hpos : ∀ᵐ ω ∂Q, 0 < M.asset () T ω)
    (hI : M.IsLargeStrikeImpliedVol Q r T I) : M.PiterbargFormula Q w T I := by
  have := hQ.isProb
  have hX := M.measurable_asset () T
  have hρ : ∀ᵐ x ∂Q.map (M.asset () T), 0 < x :=
    (ae_map_iff hX.aemeasurable measurableSet_Ioi).2 hpos
  exact (piterbargFormula_iff hN hQ hmono hw hT (hQ.price_pay_obs_pos_of_ae_pos hN hpos) hI).2
    (le_antisymm (expMomentIndex_le_tailExpMomentIndex hmono hw)
      (tailExpMomentIndex_le_expMomentIndex hmono hw hρ h57))

end Market

/-! ### Laws with an index gap -/

/-- **A law with `p̃_w < p̂_w` refutes Piterbarg's formula in its market.** Let `ρ` be a
probability law that is positive almost surely, with a finite mean and unbounded support, and let
`w` be nondecreasing on `(0, ∞)` with `w K / log K → ∞`. If
`expMomentIndex ρ w < tailExpMomentIndex ρ w`, then at every rate `r` and maturity `T > 0` there
is a market with the money-market numéraire `e^{rt}` and `ρ` as a pricing measure up to `T`, whose
asset at `T` is the coordinate of the line, in which the calls have an implied volatility at all
large strikes and no such implied volatility satisfies Piterbarg's formula. -/
theorem exists_market_not_piterbargFormula_of_lt {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {w : ℝ → ℝ} (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (hint : Integrable (fun x : ℝ ↦ x) ρ)
    (hpos : ∀ᵐ x ∂ρ, 0 < x) (hsupp : ∀ K, ρ (Ioi K) ≠ 0)
    (hlt : expMomentIndex ρ w < tailExpMomentIndex ρ w) (r : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∃ M : Market Unit ℝ, (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ M.IsPricingMeasure T ρ ∧
      M.asset () T = id ∧ (∃ I, M.IsLargeStrikeImpliedVol ρ r T I) ∧
      ∀ I, M.IsLargeStrikeImpliedVol ρ r T I → ¬M.PiterbargFormula ρ w T I := by
  obtain ⟨M, hN, hQ, hM⟩ := Market.exists_isPricingMeasure_asset_eq ρ hint r T
  have hpos' : ∀ᵐ ω ∂ρ, 0 < M.asset () T ω := by simpa only [hM, id] using hpos
  have hmap : ρ.map (M.asset () T) = ρ := by rw [hM, Measure.map_id]
  refine ⟨M, hN, hQ, hM,
    hQ.exists_isLargeStrikeImpliedVol hN (hpos'.mono fun _ h ↦ h.le) hT fun K ↦ ?_, fun I hI ↦
    Market.not_piterbargFormula_of_lt hN hmono hw hT (hQ.price_pay_obs_pos_of_ae_pos hN hpos') hI
      (by rwa [hmap])⟩
  simp only [hM, id]
  exact hsupp K

/-- **Gulisashvili's condition is necessary for Piterbarg's formula.** Let the scale `w` be
nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm. If `w` has sharp rises,
that is, if it fails Gulisashvili's condition (57), then there is a probability law on the
positive reals, with all moments finite and unbounded support, that refutes Piterbarg's formula
at every rate and maturity: there is a market with that law as pricing measure in which the calls
have an implied volatility at all large strikes, and none satisfies the formula. In the proof the
law has its atoms at sharp rises of the scale; the statement asserts that such a law exists, not
its form. -/
theorem exists_not_piterbargFormula_of_not_hasNoSharpRises {w : ℝ → ℝ}
    (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (h : ¬HasNoSharpRises w) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      ∀ (r : ℝ) (T : ℝ≥0), 0 < T → ∃ M : Market Unit ℝ,
        (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ M.IsPricingMeasure T ρ ∧
        M.asset () T = id ∧ (∃ I, M.IsLargeStrikeImpliedVol ρ r T I) ∧
        ∀ I, M.IsLargeStrikeImpliedVol ρ r T I → ¬M.PiterbargFormula ρ w T I := by
  simp only [HasNoSharpRises, not_forall, not_eventually, not_le] at h
  obtain ⟨ε, hε, hfreq⟩ := h
  obtain ⟨x, hxw, hx1, hmom, htail⟩ := exists_atoms_tailExpMomentIndex_ge hmono hpos hw hε hfreq
  have := isProbabilityMeasure_expAtomLaw hxw
  have hae : ∀ᵐ y ∂expAtomLaw w x, 0 < y :=
    ae_expAtomLaw_of_forall fun n ↦ lt_of_lt_of_le (by positivity) (hx1 n)
  have hsupp (K : ℝ) : expAtomLaw w x (Ioi K) ≠ 0 :=
    expAtomLaw_ne_zero_of_mem hxw measurableSet_Ioi (n := ⌈K⌉₊)
      (mem_Ioi.2 ((Nat.le_ceil K).trans_lt (by linarith [hx1 ⌈K⌉₊])))
  refine ⟨expAtomLaw w x, inferInstance, hae, hmom, hsupp, fun r T hT ↦
    exists_market_not_piterbargFormula_of_lt hmono hw (by simpa using hmom 1) hae hsupp ?_ r hT⟩
  rw [expMomentIndex_expAtomLaw hxw]
  exact (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε).ne').trans_le htail

/-! ### The criterion -/

/-- **Piterbarg's formula holds in every market exactly when the scale has no sharp rises.** Let
`w` be nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm. Then the formula
holds for every market with the money-market numéraire, every pricing measure under which the
asset at the maturity is positive, and every implied volatility of its calls at large strikes,
if and only if `w` satisfies Gulisashvili's condition (57). Sufficiency is
`Market.piterbargFormula_of_hasNoSharpRises`; for necessity, a scale with sharp rises carries a
law whose market refutes the formula (`exists_not_piterbargFormula_of_not_hasNoSharpRises`). -/
theorem forall_piterbargFormula_iff_hasNoSharpRises {w : ℝ → ℝ} (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (M : Market Unit Ω) (Q : Measure Ω) (r : ℝ) (T : ℝ≥0)
        (I : ℝ → ℝ), (∀ t ω, M.numeraire t ω = rexp (r * t)) → M.IsPricingMeasure T Q → 0 < T →
        (∀ᵐ ω ∂Q, 0 < M.asset () T ω) → M.IsLargeStrikeImpliedVol Q r T I →
        M.PiterbargFormula Q w T I) ↔ HasNoSharpRises w := by
  refine ⟨fun h ↦ by_contra fun hns ↦ ?_, fun h57 Ω _ M Q r T I hN hQ hT hpos' hI ↦
    Market.piterbargFormula_of_hasNoSharpRises hN hQ hmono hw h57 hT hpos' hI⟩
  obtain ⟨ρ, _, hρpos, -, -, hmk⟩ :=
    exists_not_piterbargFormula_of_not_hasNoSharpRises hmono hpos hw hns
  obtain ⟨M, hN, hQ, hM, ⟨I, hI⟩, hnot⟩ := hmk 0 1 one_pos
  exact hnot I hI (h ℝ M ρ 0 1 I hN hQ one_pos (by simpa only [hM, id] using hρpos) hI)

/-! ### The counterexample -/

namespace TriplingScale

/-- **The `limsup` of the counterexample.** In a market with the money-market numéraire `e^{rt}`
whose asset at `T > 0` has, under a measure `Q`, the law on the ramps of the tripling scale, the
normalised implied volatility of the calls has `limsup` equal to `1 / √(6T)`, as a real number:
the call prices decay like `exp (−3 · scale K)`. -/
theorem limsup_impliedVol {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω}
    {Q : Measure Ω} {r : ℝ} {T : ℝ≥0} (hN : ∀ t ω, M.numeraire t ω = rexp (r * t))
    (hlaw : Q.map (M.asset () T) = law) (hT : 0 < T) {I : ℝ → ℝ}
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(6 * T) := by
  have hcall (K : ℝ) :
      M.price Q (europeanCall K T) = rexp (-(r * T)) * ∫ x, max (x - K) 0 ∂law := by
    rw [Market.price_europeanCall_eq_integral_map hN, neg_mul, hlaw]
  have hspot : M.price Q (.pay T (.obs () T)) = rexp (-(r * T)) * ∫ x, x ∂law := by
    rw [Market.price_pay_obs_eq_integral_map hN, neg_mul, hlaw]
  have h := Market.limsup_impliedVol_eq (ℓ := 3) tendsto_scale_div_log hT
    (hspot ▸ mul_pos (exp_pos _) integral_id_law_pos) (by norm_num) hI
    (fun p hp0 hp ↦ ⟨rexp (-(r * T)) *
        (∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * scale y))) ∂law).toReal, by
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [hcall, mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_call_law_le hp0.le hp hK) (exp_pos _).le⟩)
    (fun p hp ↦ ⟨rexp (-(r * T)) * (expAtoms scale (fun n ↦ (n : ℝ) + 1) univ)⁻¹.toReal,
      mul_pos (exp_pos _) (toReal_inv_expAtoms_univ_pos succ_le_scale_succ),
      (frequently_mul_exp_le_integral_call_law hp).mono fun K hK ↦ by
        rw [hcall, mul_assoc]
        exact mul_le_mul_of_nonneg_left hK (exp_pos _).le⟩)
  rw [h]
  ring_nf

end TriplingScale

open TriplingScale in
/-- **Piterbarg's conjecture fails in the generality of formula (55).** There are a probability
law `ρ` on the positive reals, with all moments finite and unbounded support, and a scale `w`,
continuous, strictly increasing, positive on `(0, ∞)` and with `w K / log K → ∞`, such that
`exp (p · w)` is `ρ`-integrable exactly for `p < 1`, and for every rate `r` and maturity `T > 0`
there is a market with the money-market numéraire `e^{rt}` and `ρ` as a pricing measure up to
`T`, whose asset at `T` is the coordinate of the line, in which: the calls have a Black–Scholes
implied volatility at all large strikes; every such implied volatility `I` has
`limsup I K · √(w K) / log K = 1 / √(6T)`; and none satisfies Piterbarg's formula, whose right
side is `1 / √(2T)`. The witnesses are the tripling scale and the law on its ramps. -/
theorem exists_not_piterbargFormula :
    ∃ (ρ : Measure ℝ) (w : ℝ → ℝ), IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      Continuous w ∧ StrictMono w ∧ (∀ u, 0 < u → 0 < w u) ∧
      Tendsto (fun K ↦ w K / Real.log K) atTop atTop ∧
      (∀ p : ℝ, Integrable (fun x ↦ rexp (p * w x)) ρ ↔ p < 1) ∧
      ∀ (r : ℝ) (T : ℝ≥0), 0 < T → ∃ M : Market Unit ℝ,
        (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ M.IsPricingMeasure T ρ ∧
        M.asset () T = id ∧ (∃ I, M.IsLargeStrikeImpliedVol ρ r T I) ∧
        ∀ I, M.IsLargeStrikeImpliedVol ρ r T I →
          limsup (fun K ↦ I K * √(w K) / Real.log K) atTop = 1 / √(6 * T) ∧
            ¬M.PiterbargFormula ρ w T I := by
  have hpos : ∀ᵐ x ∂law, 0 < x := ae_law_of_forall fun n ↦ by positivity
  refine ⟨law, scale, inferInstance, hpos, integrable_pow_law, law_Ioi_ne_zero,
    continuous_scale, strictMono_scale, fun u hu ↦ scale_pos hu, tendsto_scale_div_log,
    fun p ↦ integrable_exp_expAtomLaw_iff succ_le_scale_succ, fun r T hT ↦ ?_⟩
  obtain ⟨M, hN, hQ, hM, hex, hnot⟩ := exists_market_not_piterbargFormula_of_lt
    (strictMono_scale.monotone.monotoneOn _) tendsto_scale_div_log integrable_id_law hpos
    law_Ioi_ne_zero (by rw [expMomentIndex_law, tailExpMomentIndex_law]; norm_num) r hT
  exact ⟨M, hN, hQ, hM, hex, fun I hI ↦
    ⟨limsup_impliedVol hN (by rw [hM, Measure.map_id]) hT hI, hnot I hI⟩⟩

end MathFin
