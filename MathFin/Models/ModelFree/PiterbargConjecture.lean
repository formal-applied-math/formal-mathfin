/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Models.ModelFree.ImpliedVolLargeStrike
public import MathFin.Probability.Laws.SharpRises
public import MathFin.Probability.Laws.TriplingScale

/-!
# Piterbarg's conjecture on implied volatility when all moments are finite

Let `ρ` be the law of an asset price at maturity `T` under the pricing measure, with call prices
`C K = e^{−rT} ∫ (x − K)⁺ dρ`, spot `e^{−rT} ∫ x dρ` and implied volatility `I`. When every
moment of `ρ` is finite, Lee's moment formula only says `I(K)² T / log K → 0`. For a scale `w`
that is positive and increasing with `w K / log K → ∞`, Piterbarg's conjecture, in the form given
to it by Gulisashvili (formula (55)), is

`limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p̃_w)`,

where `p̃_w = expMomentIndex ρ w` is the supremum of the `p` for which `exp (p · w)` is
`ρ`-integrable. Gulisashvili proved the formula with `p̂_w = tailExpMomentIndex ρ w` in place of
`p̃_w`, showed `p̃_w ≤ p̂_w`, and proved `p̂_w = p̃_w` under a regularity condition on `w`.

This file shows that the formula with `p̃_w` fails in general. If `p̃_w < p̂_w` the formula is
false (`not_piterbargFormula_of_lt`): a finite tail integral at `q > p̃_w` bounds the call prices
by `M · exp (−q · w K)`, which caps the `limsup` strictly below `1 / √(2 T p̃_w)`. And the two
indices do differ: for the tripling scale `w u = u · 3 ^ ⌊u⌋` and the law with mass proportional
to `exp (−w n)` at `n = 1, 2, 3, …` they are `1` and `3` (`TriplingScale.lean`). For that law the
`limsup` equals `1 / √(6T)`, not the `1 / √(2T)` the formula predicts.

What is refuted is formula (55) for every positive increasing `w` with `w K / log K → ∞`, the
generality in which Gulisashvili states it. The scale of the counterexample jumps at the
integers; his regularity condition (57), under which the two indices agree, excludes it. That
condition is exactly what is needed: for every scale that violates it, the law with atoms at its
sharp rises refutes the formula (`exists_not_piterbargFormula_of_not_hasNoSharpRises`,
`forall_tailExpMomentIndex_eq_expMomentIndex_iff`).

## Main definitions

* `IsLargeStrikeImpliedVol`: `I` is the Black–Scholes implied volatility of the call prices of
  the law `ρ` at all large strikes.
* `PiterbargFormula`: formula (55), as an identity in `ℝ≥0∞`.

## Main results

* `existsUnique_impliedVol_of_law`: the call price of a positive integrable law with unbounded
  support has exactly one implied volatility at every strike from the forward up.
* `not_piterbargFormula_of_lt`: if `expMomentIndex ρ w < tailExpMomentIndex ρ w`, Piterbarg's
  formula fails.
* `exists_not_piterbargFormula_of_not_hasNoSharpRises`: if the scale fails Gulisashvili's
  condition (57), some law with all moments finite refutes the formula. So that condition, under
  which he proved the two indices equal, cannot be dropped.
* `TriplingScale.limsup_impliedVol`: for the law on the jumps of the tripling scale, the
  normalised implied volatility has `limsup` equal to `1 / √(6T)`.
* `TriplingScale.not_piterbargFormula`: Piterbarg's formula fails for it.
* `exists_not_piterbargFormula`: the statement of record. There are a probability law with all
  moments finite and unbounded support, and a positive, strictly increasing scale `w` with
  `w K / log K → ∞`, for which an implied volatility exists at every strike from the forward up
  and no implied volatility satisfies Piterbarg's formula, at any maturity and rate.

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

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-- **The implied volatility of a law at large strikes.** `I K` is, for all large `K`, a positive
volatility at which the Black–Scholes price with spot `e^{−rT} ∫ x dρ` equals the call price
`e^{−rT} ∫ (x − K)⁺ dρ` of the terminal law `ρ`. -/
def IsLargeStrikeImpliedVol (ρ : Measure ℝ) (r T : ℝ) (I : ℝ → ℝ) : Prop :=
  ∀ᶠ K in atTop, 0 < I K ∧
    bsV K r (I K) (rexp (-(r * T)) * ∫ x, x ∂ρ) T = rexp (-(r * T)) * ∫ x, max (x - K) 0 ∂ρ

/-- **Piterbarg's formula** (Gulisashvili's formula (55)):
`limsup_{K → ∞} I K · √(w K) / log K = 1 / √(2 T p̃_w)` with `p̃_w = expMomentIndex ρ w`, as an
identity in `ℝ≥0∞`, so that the right side is `∞` when `p̃_w = 0` and `0` when `p̃_w = ∞`. -/
def PiterbargFormula (ρ : Measure ℝ) (w : ℝ → ℝ) (T : ℝ) (I : ℝ → ℝ) : Prop :=
  limsup (fun K ↦ ENNReal.ofReal (I K * √(w K) / Real.log K)) atTop
    = ((ENNReal.ofReal (2 * T) * expMomentIndex ρ w) ^ (1 / 2 : ℝ))⁻¹

/-! ### Implied volatility exists above the forward -/

/-- **Implied volatility at every strike from the forward up.** For a law `ρ` that is positive
almost surely, integrable and of unbounded support, the call price at a strike
`K ≥ ∫ x dρ` lies strictly between `0`, which is the intrinsic value there, and the spot, so it is
the Black–Scholes price at exactly one positive volatility. -/
theorem existsUnique_impliedVol_of_law {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ ↦ x) ρ) (hpos : ∀ᵐ x ∂ρ, 0 < x) (hsupp : ∀ K, ρ (Ioi K) ≠ 0)
    {r T K : ℝ} (hT : 0 < T) (hK : ∫ x, x ∂ρ ≤ K) :
    ∃! σ, 0 < σ ∧
      bsV K r σ (rexp (-(r * T)) * ∫ x, x ∂ρ) T = rexp (-(r * T)) * ∫ x, max (x - K) 0 ∂ρ := by
  -- an integrable function that is positive almost surely has a positive integral
  have pos_of_ae {f : ℝ → ℝ} (hf : ∀ᵐ x ∂ρ, 0 < f x) (hfi : Integrable f ρ) :
      0 < ∫ x, f x ∂ρ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae (hf.mono fun x hx ↦ hx.le)) fun h0 ↦ ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hf.mono fun x hx ↦ hx.le) hfi).1 h0.symm
    have hF : ∀ᵐ x ∂ρ, False := by
      filter_upwards [hf, hz] with x h1 h2
      exact h1.ne' h2
    exact IsProbabilityMeasure.ne_zero ρ (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hF))
  have hF : 0 < ∫ x, x ∂ρ := pos_of_ae hpos hint
  have hK0 : 0 < K := hF.trans_le hK
  have hcall : Integrable (fun x : ℝ ↦ max (x - K) 0) ρ :=
    (hint.sub (integrable_const K)).pos_part
  have he : 0 < rexp (-(r * T)) := exp_pos _
  have hC0 : 0 < ∫ x, max (x - K) 0 ∂ρ := by
    refine (integral_pos_iff_support_of_nonneg (f := fun x : ℝ ↦ max (x - K) 0)
      (fun x ↦ le_max_right _ _) hcall).2 ?_
    have : Function.support (fun x : ℝ ↦ max (x - K) 0) = Ioi K := by
      ext x
      simp [Function.mem_support]
    rw [this]
    exact pos_iff_ne_zero.2 (hsupp K)
  have hCF : ∫ x, max (x - K) 0 ∂ρ < ∫ x, x ∂ρ := by
    have hmin : 0 < ∫ x, (x - max (x - K) 0) ∂ρ := by
      refine pos_of_ae (hpos.mono fun x hx ↦ ?_) (hint.sub hcall)
      rcases le_or_gt x K with h | h
      · rw [max_eq_right (sub_nonpos.2 h)]; linarith
      · rw [max_eq_left (sub_pos.2 h).le]; linarith
    rw [integral_sub hint hcall] at hmin
    linarith
  refine existsUnique_impliedVol hK0 hT (mul_pos he hF) ?_ (mul_lt_mul_of_pos_left hCF he)
  rw [max_eq_right]
  · exact mul_pos he hC0
  · have : rexp (-(r * T)) * ∫ x, x ∂ρ - K * rexp (-(r * T))
        = rexp (-(r * T)) * (∫ x, x ∂ρ - K) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.2 hK)

/-! ### The formula fails when the two indices differ -/

/-- **Piterbarg's formula fails when `p̃_w < p̂_w`.** A finite tail integral at some `q > p̃_w`
bounds the call prices by `M · exp (−q · w K)`, so `I K · √(w K) / log K` is eventually at most
`1 / √(2Tp)` for every `p < q`. Taking `p̃_w < p < q` puts the `limsup` strictly below
`1 / √(2 T p̃_w)`. -/
theorem not_piterbargFormula_of_lt {ρ : Measure ℝ} {w : ℝ → ℝ} {r T : ℝ} {I : ℝ → ℝ}
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop)
    (hT : 0 < T) (hS : 0 < ∫ x, x ∂ρ) (hI : IsLargeStrikeImpliedVol ρ r T I)
    (hlt : expMomentIndex ρ w < tailExpMomentIndex ρ w) : ¬PiterbargFormula ρ w T I := by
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
  have hC : ∀ᶠ K in atTop, rexp (-(r * T)) * ∫ x, max (x - K) 0 ∂ρ ≤
      rexp (-(r * T)) *
        (∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))) ∂ρ).toReal *
          rexp (-q * w K) := by
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_call_le_mul_exp hmono q.2 hK hqfin.ne)
      (exp_pos _).le
  have hle := eventually_impliedVol_le (r := r) hw hc0 hT (mul_pos (exp_pos _) hS) hI hC hcq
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
    exact ENNReal.mul_lt_mul_right (by simpa using hT) ENNReal.ofReal_ne_top hp1
  exact fun hP ↦ (hlim.trans_lt hval).ne hP

/-! ### Sharp rises of the scale refute the formula -/

/-- **Gulisashvili's condition is necessary for Piterbarg's formula.** Let the scale `w` be
nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm. If `w` has sharp rises,
that is, if it fails Gulisashvili's condition (57), then there is a probability law on the
positive reals, with all moments finite and unbounded support, for which no implied volatility
satisfies Piterbarg's formula, at any maturity and rate: the law with atoms at the sharp rises. -/
theorem exists_not_piterbargFormula_of_not_hasNoSharpRises {w : ℝ → ℝ}
    (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hw : Tendsto (fun K ↦ w K / Real.log K) atTop atTop) (h : ¬HasNoSharpRises w) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      ∀ T r : ℝ, 0 < T → ∀ I, IsLargeStrikeImpliedVol ρ r T I → ¬PiterbargFormula ρ w T I := by
  simp only [HasNoSharpRises, not_forall, not_eventually, not_le] at h
  obtain ⟨ε, hε, hfreq⟩ := h
  obtain ⟨x, hxw, hx1, hmom, htail⟩ := exists_atoms_tailExpMomentIndex_ge hmono hpos hw hε hfreq
  have := isProbabilityMeasure_expAtomLaw hxw
  have hae1 : ∀ᵐ y ∂expAtomLaw w x, 1 ≤ y :=
    ae_expAtomLaw_of_forall fun n ↦ le_trans (by simp) (hx1 n)
  have hid : Integrable (fun y : ℝ ↦ y) (expAtomLaw w x) := by simpa using hmom 1
  have hmean : 0 < ∫ y, y ∂expAtomLaw w x :=
    one_pos.trans_le (by simpa using integral_mono_ae (integrable_const (1 : ℝ)) hid hae1)
  refine ⟨expAtomLaw w x, inferInstance, hae1.mono fun y hy ↦ one_pos.trans_le hy, hmom,
    fun K ↦ ?_, fun T r hT I hI ↦ ?_⟩
  · exact expAtomLaw_ne_zero_of_mem hxw measurableSet_Ioi (n := ⌈K⌉₊)
      (mem_Ioi.2 ((Nat.le_ceil K).trans_lt (by linarith [hx1 ⌈K⌉₊])))
  · refine not_piterbargFormula_of_lt hmono hw hT hmean hI ?_
    rw [expMomentIndex_expAtomLaw hxw]
    exact (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε).ne').trans_le htail

/-! ### The counterexample -/

namespace TriplingScale

/-- **The `limsup` of the counterexample.** For every maturity `T > 0` and rate `r`, the
normalised implied volatility of the law on the jumps of the tripling scale has `limsup` equal to
`1 / √(6T)`: its call prices decay like `exp (−3 · scale K)`. -/
theorem limsup_impliedVol {r T : ℝ} (hT : 0 < T) {I : ℝ → ℝ}
    (hI : IsLargeStrikeImpliedVol law r T I) :
    limsup (fun K ↦ I K * √(scale K) / Real.log K) atTop = 1 / √(6 * T) := by
  have h := limsup_impliedVol_eq (r := r) (ℓ := 3) tendsto_scale_div_log hT
    (mul_pos (exp_pos _) integral_id_law_pos) (by norm_num) hI
    (fun p hp0 hp ↦ ⟨rexp (-(r * T)) *
        (∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * scale y))) ∂law).toReal, by
      filter_upwards [eventually_gt_atTop 0] with K hK
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_call_law_le hp0.le hp hK) (exp_pos _).le⟩)
    (fun p hp ↦ ⟨rexp (-(r * T)) * (expAtoms scale (fun n ↦ (n : ℝ) + 1) univ)⁻¹.toReal,
      mul_pos (exp_pos _) (toReal_inv_expAtoms_univ_pos succ_le_scale_succ),
      (frequently_mul_exp_le_integral_call_law hp).mono fun K hK ↦ by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hK (exp_pos _).le⟩)
  rw [h]
  ring_nf

/-- **Piterbarg's formula fails for the counterexample**: its right side is `1 / √(2T)`, since
`expMomentIndex law scale = 1`, while the `limsup` is at most `1 / √(2Tq)` for every `q < 3`. -/
theorem not_piterbargFormula {r T : ℝ} (hT : 0 < T) {I : ℝ → ℝ}
    (hI : IsLargeStrikeImpliedVol law r T I) : ¬PiterbargFormula law scale T I :=
  not_piterbargFormula_of_lt (strictMono_scale.monotone.monotoneOn _) tendsto_scale_div_log hT
    integral_id_law_pos hI (by rw [expMomentIndex_law, tailExpMomentIndex_law]; norm_num)

end TriplingScale

open TriplingScale in
/-- **Piterbarg's conjecture fails in the generality of formula (55).** There are a probability
law `ρ` on the positive reals, with all moments finite and unbounded support, and a scale `w`,
positive on `(0, ∞)`, strictly increasing and with `w K / log K → ∞`, such that for every
maturity `T > 0` and rate `r`: the call prices of `ρ` have a Black–Scholes implied volatility at
every strike from the forward up, and no implied volatility at large strikes satisfies
Piterbarg's formula. -/
theorem exists_not_piterbargFormula :
    ∃ (ρ : Measure ℝ) (w : ℝ → ℝ), IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      (∀ u, 0 < u → 0 < w u) ∧ StrictMono w ∧
      Tendsto (fun K ↦ w K / Real.log K) atTop atTop ∧
      ∀ T r : ℝ, 0 < T →
        (∃ I : ℝ → ℝ, ∀ K, ∫ x, x ∂ρ ≤ K → 0 < I K ∧
          bsV K r (I K) (rexp (-(r * T)) * ∫ x, x ∂ρ) T
            = rexp (-(r * T)) * ∫ x, max (x - K) 0 ∂ρ) ∧
        ∀ I, IsLargeStrikeImpliedVol ρ r T I → ¬PiterbargFormula ρ w T I := by
  have hpos : ∀ᵐ x ∂law, 0 < x := ae_law_of_forall fun n ↦ by positivity
  refine ⟨law, scale, inferInstance, hpos, integrable_pow_law, law_Ioi_ne_zero,
    fun u hu ↦ scale_pos hu, strictMono_scale, tendsto_scale_div_log, fun T r hT ↦ ⟨?_, fun I hI ↦
      not_piterbargFormula hT hI⟩⟩
  have h (K : ℝ) (hK : ∫ x, x ∂law ≤ K) := (existsUnique_impliedVol_of_law (r := r)
    integrable_id_law hpos law_Ioi_ne_zero hT hK).exists
  choose! I hI using h
  exact ⟨I, hI⟩

end MathFin
