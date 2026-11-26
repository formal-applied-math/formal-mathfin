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
the `Q`-law of the asset at the maturity `T`. The calls are worth `C K = e^{−rT} ∫ (x − K)⁺ dρ`,
the asset delivered at `T` is worth `e^{−rT} ∫ x dρ`, and `I` is the implied volatility. When
every moment of `ρ` is finite, Lee's moment formula only says `I(K)² T / log K → 0`. For a scale
`w` that is positive and increasing with `w K / log K → ∞`, Piterbarg's conjecture, in the form
given to it by Gulisashvili (formula (55)), is

`limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p̃_w)`,

where `p̃_w = expMomentIndex ρ w` is the supremum of the `p` for which `exp (p · w)` is
`ρ`-integrable. Gulisashvili proved the formula with `p̂_w = tailExpMomentIndex ρ w` in place of
`p̃_w`, showed `p̃_w ≤ p̂_w`, and proved `p̂_w = p̃_w` under a regularity condition on `w`.

This file shows that the formula with `p̃_w` fails in general. If `p̃_w < p̂_w` the formula is
false (`Market.not_piterbargFormula_of_lt`): a finite tail integral at `q > p̃_w` bounds the call
prices by `A · exp (−q · w K)`, which caps the `limsup` strictly below `1 / √(2 T p̃_w)`. And the
two indices do differ: for the tripling scale `w u = u · 3 ^ ⌊u⌋` and the law with mass
proportional to `exp (−w n)` at `n = 1, 2, 3, …` they are `1` and `3` (`TriplingScale.lean`). In
every market with that terminal law the `limsup` equals `1 / √(6T)`, not the `1 / √(2T)` the
formula predicts (`TriplingScale.limsup_impliedVol`).

What is refuted is formula (55) for every positive increasing `w` with `w K / log K → ∞`, the
generality in which Gulisashvili states it. The scale of the counterexample jumps at the
integers; his regularity condition (57), under which the two indices agree, excludes it. That
condition is exactly what is needed: for every scale that violates it, the law with atoms at its
sharp rises refutes the formula (`exists_not_piterbargFormula_of_not_hasNoSharpRises`,
`forall_tailExpMomentIndex_eq_expMomentIndex_iff`). That the formula holds for the scales that
satisfy (57) is Gulisashvili's theorem and is not proved here.

Three limits of what is stated. The market of the counterexample is a one-date market
(`Market.exists_isPricingMeasure_asset_eq`): before `T` its asset is quoted at its discounted
mean, so only the calls of maturity `T` are concerned, while Gulisashvili's class `PF_∞` asks for
calls that are worth something at every maturity. Formula (55) at `T` reads the law of the asset
at `T` alone, and a price process with that law at `T` and such calls at every maturity exists
(let the discounted asset jump from its mean to its terminal value at an independent uniform
time before `T`); it is not constructed here. The atoms of the counterexample sit at the jumps of
the scale, where the scale takes its right-hand value; with the left-hand value there the two
indices would agree. The paper does not ask `w` to be continuous, and
`exists_not_piterbargFormula_of_not_hasNoSharpRises` covers the continuous scales with sharp
rises, such as the one that closes its Section 4. Formula numbers are those of arXiv:1007.5353v1,
and (55) is Gulisashvili's adaptation of the conjecture of Piterbarg's working paper, which was
not available.

## Main definitions

* `Market.PiterbargFormula`: formula (55) for the law of the asset at `T`, as an identity in
  `ℝ≥0∞`.

## Main results

* `Market.not_piterbargFormula_of_lt`: in a market with the money-market numéraire, if the law
  `ρ` of the asset at `T` has `expMomentIndex ρ w < tailExpMomentIndex ρ w`, Piterbarg's formula
  fails.
* `exists_market_not_piterbargFormula_of_lt`: a positive law with unbounded support and such a
  gap is the terminal law of a market, with that law as pricing measure, in which an implied
  volatility exists at large strikes and none satisfies the formula.
* `exists_not_piterbargFormula_of_not_hasNoSharpRises`: if the scale fails Gulisashvili's
  condition (57), some law with all moments finite refutes the formula. So that condition, under
  which he proved the two indices equal, cannot be dropped.
* `TriplingScale.limsup_impliedVol`: in a market whose asset at `T` has the law on the jumps of
  the tripling scale, the normalised implied volatility has `limsup` equal to `1 / √(6T)`.
* `exists_not_piterbargFormula`: the statement of record. There are a probability law with all
  moments finite and unbounded support, and a positive, strictly increasing scale `w` with
  `w K / log K → ∞`, such that `exp (p · w)` is integrable exactly for `p < 1`, and at every rate
  and maturity the market of that law has an implied volatility at large strikes, with `limsup`
  equal to `1 / √(6T)` and not the `1 / √(2T)` of Piterbarg's formula.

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

namespace Market

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {Q : Measure Ω} {r : ℝ}
  {T : ℝ≥0}

/-- **Piterbarg's formula** (Gulisashvili's formula (55)) for the calls of maturity `T` that `Q`
prices in the market `M`: `limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p̃_w)`, where `p̃_w`
is the exponential-moment index (`expMomentIndex`) of the `Q`-law of the asset at `T`. It is an
identity in `ℝ≥0∞`, so that the right side is `∞` when `p̃_w = 0` and `0` when `p̃_w = ∞`. -/
def PiterbargFormula (M : Market Unit Ω) (Q : Measure Ω) (w : ℝ → ℝ) (T : ℝ≥0) (I : ℝ → ℝ) :
    Prop :=
  limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop
    = ((ENNReal.ofReal (2 * T) * expMomentIndex (Q.map (M.asset () T)) w) ^ (1 / 2 : ℝ))⁻¹

/-! ### The formula fails when the two indices differ -/

/-- **Piterbarg's formula fails when `p̃_w < p̂_w`.** In a market with the money-market numéraire
`e^{rt}`, let `ρ` be the `Q`-law of the asset at `T > 0`, and let the asset delivered at `T` have
a positive price. A finite tail integral of `ρ` at some `q > p̃_w` bounds the call prices by
`A · exp (−q · w K)`, so `I K · √(w K) / log K` is eventually at most `1 / √(2Tp)` for every
`p < q`. Taking `p̃_w < p < q` puts the `limsup` strictly below `1 / √(2 T p̃_w)`. -/
theorem not_piterbargFormula_of_lt {w I : ℝ → ℝ} (hN : ∀ t ω, M.numeraire t ω = rexp (r * t))
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < M.price Q (.pay T (.obs () T)))
    (hI : M.IsLargeStrikeImpliedVol Q r T I)
    (hlt : expMomentIndex (Q.map (M.asset () T)) w
      < tailExpMomentIndex (Q.map (M.asset () T)) w) :
    ¬M.PiterbargFormula Q w T I := by
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  set ρ := Q.map (M.asset () T)
  -- an exponent `q` above `p̃_w` with a finite tail integral, and `p` strictly in between
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hqfin, hq⟩ := lt_iSup_iff.1 hq
  obtain ⟨p, hp1, hp2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_le (a := expMomentIndex ρ w)).trans_lt hp1
  have hpq : (p : ℝ) < q := by exact_mod_cast hp2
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
    rw [price_europeanCall_of_numeraire_exp hN, neg_mul, mul_assoc,
      ← integral_map (M.measurable_asset () T).aemeasurable
        (by fun_prop : Measurable fun x : ℝ ↦ max (x - K) 0).aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (integral_call_le_mul_exp hmono q.2 hK hqfin.ne)
      (exp_pos _).le
  have hle := eventually_impliedVol_le (r := r) hw hc0 hT' hS hI hC hcq
  -- so the `limsup` is at most `c`
  have hlim : limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop
      ≤ ENNReal.ofReal c := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hle, (tendsto_atTop_of_tendsto_div_log hw).eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with K hK hWK hLK
    apply ENNReal.ofReal_le_ofReal
    have hs : 0 < √(w K) := Real.sqrt_pos.2 hWK
    rw [div_le_iff₀ hLK]
    calc I K * √(w K) ≤ c * Real.log K / √(w K) * √(w K) := by gcongr
      _ = c * Real.log K := by field_simp
  -- while the value Piterbarg's formula predicts is strictly larger
  have hval : ENNReal.ofReal c
      < ((ENNReal.ofReal (2 * T) * expMomentIndex ρ w) ^ (1 / 2 : ℝ))⁻¹ := by
    have h1 : ENNReal.ofReal c = ((ENNReal.ofReal (2 * T) * (p : ℝ≥0∞)) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [hc, ← ENNReal.ofReal_coe_nnreal (p := p), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.sqrt_eq_rpow, one_div,
        ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [h1, ENNReal.inv_lt_inv]
    refine ENNReal.rpow_lt_rpow ?_ (by norm_num)
    exact ENNReal.mul_lt_mul_right (by simpa using hT.ne') ENNReal.ofReal_ne_top hp1
  exact fun hP ↦ (hlim.trans_lt hval).ne hP

end Market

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
      (∀ ω, M.asset () T ω = ω) ∧ (∃ I, M.IsLargeStrikeImpliedVol ρ r T I) ∧
      ∀ I, M.IsLargeStrikeImpliedVol ρ r T I → ¬M.PiterbargFormula ρ w T I := by
  obtain ⟨M, hN, hQ, hM⟩ := Market.exists_isPricingMeasure_asset_eq ρ hint r T
  have hpos' : ∀ᵐ ω ∂ρ, 0 < M.asset () T ω := by simpa only [hM] using hpos
  have hmap : ρ.map (M.asset () T) = ρ := by
    rw [funext hM]
    exact Measure.map_id
  refine ⟨M, hN, hQ, hM, hQ.exists_isLargeStrikeImpliedVol hN hpos' hT fun K ↦ ?_, fun I hI ↦
    Market.not_piterbargFormula_of_lt hN hmono hw hT (hQ.price_pay_obs_pos hN hpos') hI
      (by rwa [hmap])⟩
  simp only [hM]
  exact hsupp K

/-! ### Sharp rises of the scale refute the formula -/

/-- **Gulisashvili's condition is necessary for Piterbarg's formula.** Let the scale `w` be
nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm. If `w` has sharp rises,
that is, if it fails Gulisashvili's condition (57), then there is a probability law on the
positive reals, with all moments finite and unbounded support, that refutes Piterbarg's formula
at every rate and maturity: in the market of that law the calls have an implied volatility at all
large strikes, and none satisfies the formula. The law has its atoms at the sharp rises. -/
theorem exists_not_piterbargFormula_of_not_hasNoSharpRises {w : ℝ → ℝ}
    (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (h : ¬HasNoSharpRises w) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      ∀ (r : ℝ) (T : ℝ≥0), 0 < T → ∃ M : Market Unit ℝ,
        (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ M.IsPricingMeasure T ρ ∧
        (∀ ω, M.asset () T ω = ω) ∧ (∃ I, M.IsLargeStrikeImpliedVol ρ r T I) ∧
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

/-! ### The counterexample -/

namespace TriplingScale

/-- **The `limsup` of the counterexample.** In a market with the money-market numéraire `e^{rt}`
whose asset at `T > 0` has, under `Q`, the law on the jumps of the tripling scale, the normalised
implied volatility of the calls has `limsup` equal to `1 / √(6T)`: the call prices decay like
`exp (−3 · scale K)`. -/
theorem limsup_impliedVol {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω}
    {Q : Measure Ω} {r : ℝ} {T : ℝ≥0} (hN : ∀ t ω, M.numeraire t ω = rexp (r * t))
    (hlaw : Q.map (M.asset () T) = law) (hT : 0 < T) {I : ℝ → ℝ}
    (hI : M.IsLargeStrikeImpliedVol Q r T I) :
    limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(6 * T) := by
  have hcall (K : ℝ) :
      M.price Q (europeanCall K T) = rexp (-(r * T)) * ∫ x, max (x - K) 0 ∂law := by
    rw [Market.price_europeanCall_of_numeraire_exp hN, neg_mul, ← hlaw,
      integral_map (M.measurable_asset () T).aemeasurable
        (by fun_prop : Measurable fun x : ℝ ↦ max (x - K) 0).aestronglyMeasurable]
  have hspot : M.price Q (.pay T (.obs () T)) = rexp (-(r * T)) * ∫ x, x ∂law := by
    rw [Market.price_pay_obs_of_numeraire_exp hN, neg_mul, ← hlaw,
      integral_map (M.measurable_asset () T).aemeasurable (f := fun x : ℝ ↦ x)
        measurable_id.aestronglyMeasurable]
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
positive on `(0, ∞)`, strictly increasing and with `w K / log K → ∞`, such that `exp (p · w)` is
`ρ`-integrable exactly for `p < 1`, and for every rate `r` and maturity `T > 0` there is a market
with the money-market numéraire `e^{rt}` and `ρ` as a pricing measure up to `T`, whose asset at
`T` is the coordinate of the line, in which: the calls have a Black–Scholes implied volatility at
all large strikes; every such implied volatility `I` has
`limsup I K · √(w K) / log K = 1 / √(6T)`; and none satisfies Piterbarg's formula, whose right
side is `1 / √(2T)`. The witnesses are the tripling scale and the law on its jumps. -/
theorem exists_not_piterbargFormula :
    ∃ (ρ : Measure ℝ) (w : ℝ → ℝ), IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      (∀ u, 0 < u → 0 < w u) ∧ StrictMono w ∧
      Tendsto (fun K ↦ w K / Real.log K) atTop atTop ∧
      (∀ p : ℝ, Integrable (fun x ↦ rexp (p * w x)) ρ ↔ p < 1) ∧
      ∀ (r : ℝ) (T : ℝ≥0), 0 < T → ∃ M : Market Unit ℝ,
        (∀ t ω, M.numeraire t ω = rexp (r * t)) ∧ M.IsPricingMeasure T ρ ∧
        (∀ ω, M.asset () T ω = ω) ∧ (∃ I, M.IsLargeStrikeImpliedVol ρ r T I) ∧
        ∀ I, M.IsLargeStrikeImpliedVol ρ r T I →
          limsup (fun K ↦ I K * √(w K) / Real.log K) atTop = 1 / √(6 * T) ∧
            ¬M.PiterbargFormula ρ w T I := by
  have hpos : ∀ᵐ x ∂law, 0 < x := ae_law_of_forall fun n ↦ by positivity
  refine ⟨law, scale, inferInstance, hpos, integrable_pow_law, law_Ioi_ne_zero,
    fun u hu ↦ scale_pos hu, strictMono_scale, tendsto_scale_div_log,
    fun p ↦ integrable_exp_expAtomLaw_iff succ_le_scale_succ, fun r T hT ↦ ?_⟩
  obtain ⟨M, hN, hQ, hM, hex, hnot⟩ := exists_market_not_piterbargFormula_of_lt
    (strictMono_scale.monotone.monotoneOn _) tendsto_scale_div_log integrable_id_law hpos
    law_Ioi_ne_zero (by rw [expMomentIndex_law, tailExpMomentIndex_law]; norm_num) r hT
  have hlaw : law.map (M.asset () T) = law := by
    rw [funext hM]
    exact Measure.map_id
  exact ⟨M, hN, hQ, hM, hex, fun I hI ↦ ⟨limsup_impliedVol hN hlaw hT hI, hnot I hI⟩⟩

end MathFin
