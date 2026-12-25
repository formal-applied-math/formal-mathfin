/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev, Yang Ye
-/
module

public import MathFinLib.Probability.Analysis.LogDominated
public import MathFinLib.Probability.Laws.CallTransform
public import MathFinLib.Probability.Laws.Esscher
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Two exponential-moment indices of a law in a scale `w`

For a law `ρ` on the reals and a scale function `w`, two numbers measure how fast the upper tail
of `ρ` decays relative to `w`:

* `expMomentIndex ρ w`, the supremum of the `p ≥ 0` for which `exp (p · w)` is `ρ`-integrable,
  that is, the right end of Mathlib's `integrableExpSet w ρ`;
* `tailExpMomentIndex ρ w`, the supremum of the `p ≥ 0` with
  `∫ (∫_0^x exp (p · w y) dy) dρ(x) < ∞`.

They are the constants `p̃_w` and `p̂_w` of Gulisashvili's study of Piterbarg's conjecture, where
`ρ` is the law of an asset price at maturity. The second one is the rate at which call prices
decay in the scale `w` (his Lemma 4.1). For a scale `w` that is nondecreasing on `(0, ∞)`, a
finite tail integral at `p ≥ 0` gives `∫ (x − K)⁺ dρ ≤ M · exp (−p · w K)` at every strike
`K > 0` (`integral_call_le_mul_exp`), so, for a scale that tends to infinity, call prices that
are frequently above a positive multiple of `exp (−p · w K)` make the tail integrals at every
`q ≥ 0` above `p` infinite (`lintegral_tail_eq_top_of_frequently_mul_exp_le_integral_call`, and
`lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call` for call prices written as lower
integrals, along any strikes along which the scale tends to infinity). Conversely, for a finite
measure with a finite mean, call prices below `exp (−p · w K)` at all large strikes make the tail
integrals at every `0 ≤ q < p` finite (`lintegral_tail_lt_top_of_integral_call_le`), so for
`p > p̂_w` the call price is at least `exp (−p · w K)` at arbitrarily large strikes
(`frequently_exp_le_integral_call`).

The first index is at most the second, and the two need not agree. For points `x n` along which
`w` grows at least linearly, the law `expAtomLaw w x`, which puts mass proportional to
`exp (−w (x n))` at `x n`, has `expMomentIndex` equal to `1` whatever `w` does between the atoms,
while its `tailExpMomentIndex` depends on the values of `w` below each atom (`SharpRises.lean`
and, for the tripling scale, `Models/ModelFree/LargeStrike/TriplingScale.lean`). It is the
mixture law `expMixtureLaw w x κ`, masses proportional to `exp (−w (x n))` on a family `κ` of
measures, for the Dirac masses at the points;
`SpreadAtoms.lean` takes the uniform laws on intervals.

## Main definitions

* `expMomentIndex`, `tailExpMomentIndex`: the two indices, with values in `ℝ≥0∞`; the integral
  whose finiteness defines the second is the named object `tailExpIntegral ρ w p`.
* `expMixture`, `expMixtureLaw`: the measure `∑ₙ exp (−w (x n)) • κ n` for a family `κ` of
  measures, and its normalisation by the total of the masses.
* `expAtoms`, `expAtomLaw`: the measure with mass `exp (−w (x n))` at `x n`, and its
  normalisation to a probability measure: the mixture and the mixture law of the Dirac masses.

## Main results

* `lintegral_tail_mono`, `lintegral_tail_lt_top_of_lt_tailExpMomentIndex`: for a scale that is
  nonnegative on `(0, ∞)` the tail integrals grow with the exponent, so they are finite below the
  tail index.
* `expMomentIndex_eq_one_of_integrable_exp_iff`, `aemeasurable_of_monotoneOn_Ioi`: an index read
  from the nonnegative exponents with a finite moment, and the measurability of a monotone scale.
* `integrable_pow_of_integrable_exp_mul_of_tendsto_div_log`: for a scale that dominates the
  logarithm and a finite measure carried by `[0, ∞)`, one finite exponential moment
  `∫ exp (t · w) dρ`, `t > 0`, gives every moment of `ρ`.
* `lintegral_call_le_mul_lintegral_tail`, `integral_call_le_mul_exp`,
  `lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call`,
  `lintegral_tail_eq_top_of_frequently_mul_exp_le_integral_call`: a finite tail integral at `p`
  bounds the call prices by `M · exp (−p · w K)`, so call prices that are frequently above a
  positive multiple of `exp (−p · w K)` make the tail integrals at every `q ≥ 0` above `p`
  infinite.
* `lintegral_tail_lt_top_of_integral_call_le`, `frequently_exp_le_integral_call`: for a finite
  measure with a finite mean, call prices below `exp (−p · w K)` at all large strikes make the
  tail integrals at every `0 ≤ q < p` finite, so above the tail index the call price is
  frequently at least `exp (−p · w K)`.
* `expMomentIndex_le_tailExpMomentIndex`: `p̃_w ≤ p̂_w` for a scale that is nondecreasing on
  `(0, ∞)` and dominates the logarithm.
* `eventually_le_exp_of_eventually_le_mul_exp`, `frequently_exp_le_of_frequently_mul_exp_le`,
  `eventually_le_one_add_mul_of_le_add`: along points with `n + 1 ≤ w (x n)`, a constant factor
  does not change the exponential rate of a sequence, and a bounded gain of the scale is a
  vanishing fraction of its height.
* `ofReal_lt_ofReal_log_inv_div_iff`: the rate `−log d / u` of a width `d > 0` at a height `u > 0`
  exceeds `a ≥ 0` exactly when `d < exp (−a · u)`.
* `lintegral_expMixture`, `tsum_mul_le_lintegral_expMixture`, `lintegral_expMixture_le_tsum_mul`,
  `expMixture_univ`, `isProbabilityMeasure_expMixtureLaw`, `lintegral_expMixtureLaw_lt_top_iff`,
  `ae_expMixtureLaw_of_forall`, `expMixtureLaw_absolutelyContinuous`, `expMixtureLaw_ne_zero`,
  `integrable_expMixtureLaw_of_abs_le`: a lower integral against the mixture is the series of
  the masses times the integrals against the family; for probability measures `κ n` and a finite
  total of the masses the mixture law is a probability measure, and what holds almost everywhere
  for every `κ n` holds almost surely.
* `integrable_exp_expAtomLaw_iff`, `expMomentIndex_expAtomLaw`: if `n + 1 ≤ w (x n)`, then
  `exp (p · w)` is integrable for `expAtomLaw w x` exactly when `p < 1`, so the index is `1`.
* `integrable_expAtomLaw_iff`, `lintegral_expAtomLaw_lt_top_iff`, `ae_expAtomLaw_of_forall`,
  `expAtomLaw_ne_zero_of_mem`, `expAtomLaw_Ioi_ne_zero`: integrals, almost-sure statements and
  the masses of sets under `expAtomLaw` are series and statements about the atoms.
* `mul_exp_le_integral_call_expAtomLaw`: the call price of `expAtomLaw` is at least the
  contribution of one atom.
* `expAtomLaw_eq_tilted`: with Dirac masses the mixture law is the count of the atoms tilted by
  `−w`, the exponential tilt of the unweighted atomic measure.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4, (50)–(54) and Lemma 4.1

## Tags

exponential moment, tail exponential-moment index, call price decay rate, atomic law,
mixture of laws, moment explosion, all moments finite, MSC 60E05, MSC 60E10
-/

@[expose] public section

namespace MathFinLib

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### The two indices -/

/-- **The tail integral of order `p`**: `∫ (∫_0^x exp (p · w y) dy) dρ(x)`, the integral whose
finiteness defines `tailExpMomentIndex`. For a scale `w` that is nondecreasing on `(0, ∞)` and
`p ≥ 0`, a finite value bounds the call prices of `ρ` by a multiple of `exp (−p · w K)`
(`integral_call_le_mul_exp`). Both integrals are lower integrals, defined for every `w`; where
`w` is not Lebesgue-measurable on `(0, ∞)` the value is junk. A scale nondecreasing on `(0, ∞)`
is measurable there, and the theorems that read the value as a decay rate assume that. The two
indices and this integral take the measure first, the scale second; Mathlib's set of integrable
exponents `integrableExpSet w ρ`, of which `expMomentIndex` is the right end, takes the scale
first. -/
noncomputable def tailExpIntegral (ρ : Measure ℝ) (w : ℝ → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (p * w y))) ∂ρ

/-- **The exponential-moment index** `p̃_w` of a law `ρ` in the scale `w`: the supremum of the
`p ≥ 0` for which `exp (p · w)` is `ρ`-integrable, the right end of `integrableExpSet w ρ`. If
`w` is not `ρ`-almost everywhere measurable, no `p ≠ 0` qualifies and the index is `0`. The
theorems below get the measurability from their hypotheses: `w` monotone on `(0, ∞)` with `ρ`
carried by `[0, ∞)`, where the point `0` is a singleton (`tailExpMomentIndex_le_expMomentIndex`),
or an atomic `ρ` (`expAtomLaw`). -/
noncomputable def expMomentIndex (ρ : Measure ℝ) (w : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ℝ≥0) (_ : (p : ℝ) ∈ integrableExpSet w ρ), (p : ℝ≥0∞)

/-- **The tail exponential-moment index** `p̂_w` of a law `ρ` in the scale `w` (the tail index,
for short): the supremum of the `p ≥ 0` for which the tail integral `tailExpIntegral ρ w p` is
finite. -/
noncomputable def tailExpMomentIndex (ρ : Measure ℝ) (w : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (p : ℝ≥0) (_ : tailExpIntegral ρ w p < ∞), (p : ℝ≥0∞)

variable {ρ : Measure ℝ} {w : ℝ → ℝ}

/-- If `exp (p · w)` is integrable for every `p < c`, then `c ≤ expMomentIndex`. -/
theorem le_expMomentIndex {c : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, (p : ℝ≥0∞) < c → Integrable (fun x ↦ rexp (p * w x)) ρ) :
    c ≤ expMomentIndex ρ w :=
  ENNReal.le_of_forall_nnreal_lt fun p hp ↦ le_iSup₂_of_le p (h p hp) le_rfl

/-- If `exp (p · w)` is not integrable for any `p > c`, then `expMomentIndex ≤ c`. -/
theorem expMomentIndex_le {c : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, c < p → ¬Integrable (fun x ↦ rexp (p * w x)) ρ) :
    expMomentIndex ρ w ≤ c :=
  iSup₂_le fun p hint ↦ not_lt.1 fun hp ↦ h p hp hint

/-- If, among the exponents `p ≥ 0`, `exp (p · w)` is integrable exactly for `p < 1`, the
exponential-moment index is `1`. -/
theorem expMomentIndex_eq_one_of_integrable_exp_iff
    (h : ∀ p : ℝ≥0, Integrable (fun x ↦ rexp (p * w x)) ρ ↔ (p : ℝ) < 1) :
    expMomentIndex ρ w = 1 :=
  le_antisymm
    (expMomentIndex_le fun p hp hint ↦
      lt_asymm (ENNReal.one_lt_coe_iff.1 hp) (NNReal.coe_lt_one.1 ((h p).1 hint)))
    (le_expMomentIndex fun p hp ↦ (h p).2 (NNReal.coe_lt_one.2 (ENNReal.coe_lt_one_iff.1 hp)))

/-- A scale that is nondecreasing on `(0, ∞)` is almost everywhere measurable for a measure
carried by `(0, ∞)`. -/
lemma aemeasurable_of_monotoneOn_Ioi (hmono : MonotoneOn w (Ioi 0)) (hρ : ∀ᵐ x ∂ρ, 0 < x) :
    AEMeasurable w ρ := by
  have h := aemeasurable_restrict_of_monotoneOn (μ := ρ) measurableSet_Ioi hmono
  rwa [Measure.restrict_eq_self_of_ae_mem hρ] at h

/-- **One finite exponential moment in a scale that dominates the logarithm gives every moment.**
If `w x / log x → ∞` and `exp (t · w)` is `ρ`-integrable for one `t > 0`, then every power `xᵏ`
is integrable, for a finite measure `ρ` carried by `[0, ∞)`: beyond some point
`xᵏ ≤ exp (t · w x)` (`eventually_pow_le_exp_mul_of_tendsto_div_log`), and up to that point the
power is bounded. -/
theorem integrable_pow_of_integrable_exp_mul_of_tendsto_div_log [IsFiniteMeasure ρ]
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) {t : ℝ}
    (ht : 0 < t) (hint : Integrable (fun x ↦ rexp (t * w x)) ρ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) ρ := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_pow_le_exp_mul_of_tendsto_div_log hw k ht)
  refine ((integrable_const (max R 0 ^ k)).add hint).mono'
    (measurable_id.pow_const k).aestronglyMeasurable (hρ.mono fun x hx ↦ ?_)
  rw [norm_pow, Real.norm_of_nonneg hx]
  change x ^ k ≤ max R 0 ^ k + rexp (t * w x)
  rcases le_or_gt R x with h | h
  · exact (hR x h).trans (le_add_of_nonneg_left (pow_nonneg (le_max_right R 0) k))
  · exact (pow_le_pow_left₀ hx (h.le.trans (le_max_left R 0)) k).trans
      (le_add_of_nonneg_right (exp_pos _).le)

/-- If the tail integrals of order `p < c` are finite, then `c ≤ tailExpMomentIndex`. -/
theorem le_tailExpMomentIndex {c : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, (p : ℝ≥0∞) < c → tailExpIntegral ρ w p < ∞) :
    c ≤ tailExpMomentIndex ρ w :=
  ENNReal.le_of_forall_nnreal_lt fun p hp ↦ le_iSup₂_of_le p (h p hp) le_rfl

/-- If the tail integrals of order `p > c` are infinite, then `tailExpMomentIndex ≤ c`. -/
theorem tailExpMomentIndex_le {c : ℝ≥0∞}
    (h : ∀ p : ℝ≥0, c < p → tailExpIntegral ρ w p = ∞) :
    tailExpMomentIndex ρ w ≤ c :=
  iSup₂_le fun p hfin ↦ not_lt.1 fun hp ↦ hfin.ne (h p hp)

/-- The tail integrals grow with the exponent, for a scale that is nonnegative on `(0, ∞)`. -/
theorem lintegral_tail_mono (hpos : ∀ u, 0 < u → 0 ≤ w u) {p q : ℝ} (hpq : p ≤ q) :
    tailExpIntegral ρ w p ≤ tailExpIntegral ρ w q := by
  simp only [tailExpIntegral]
  exact lintegral_mono fun _ ↦ setLIntegral_mono' measurableSet_Ioo fun y hy ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hpq (hpos y hy.1)))

/-- **Below the tail index the tail integrals are finite**, for a scale that is nonnegative on
`(0, ∞)`. -/
theorem lintegral_tail_lt_top_of_lt_tailExpMomentIndex (hpos : ∀ u, 0 < u → 0 ≤ w u) {p : ℝ≥0}
    (hp : (p : ℝ≥0∞) < tailExpMomentIndex ρ w) :
    tailExpIntegral ρ w p < ∞ := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 hp
  obtain ⟨hqfin, hq⟩ := lt_iSup_iff.1 hq
  exact (lintegral_tail_mono hpos (by exact_mod_cast hq.le)).trans_lt hqfin

/-! ### The tail integral bounds the call price -/

/-- The call payoff is dominated by the tail integrand: for a scale `w` nondecreasing on
`(0, ∞)`, `p ≥ 0` and a strike `K > 0`,
`∫ (x − K)⁺ dρ ≤ exp (−p · w K) · ∫ (∫_0^x exp (p · w y) dy) dρ(x)`, because
`(x − K)⁺ = ∫_K^x dy` and `exp (p · (w y − w K)) ≥ 1` on `(K, x)`. -/
theorem lintegral_call_le_mul_lintegral_tail (ρ : Measure ℝ) (hw : MonotoneOn w (Ioi 0))
    {p K : ℝ} (hp : 0 ≤ p) (hK : 0 < K) :
    ∫⁻ x, ENNReal.ofReal (max (x - K) 0) ∂ρ ≤
      ENNReal.ofReal (rexp (-p * w K)) * tailExpIntegral ρ w p := by
  simp only [tailExpIntegral]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rcases le_or_gt x K with hx | hx
  · simp [max_eq_right (sub_nonpos.2 hx)]
  · rw [max_eq_left (sub_pos.2 hx).le]
    calc ENNReal.ofReal (x - K) = ∫⁻ _ in Ioo K x, 1 := by simp [Real.volume_Ioo]
      _ ≤ ∫⁻ y in Ioo K x,
            ENNReal.ofReal (rexp (-p * w K)) * ENNReal.ofReal (rexp (p * w y)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ENNReal.one_le_ofReal]
          have := hw (mem_Ioi.2 hK) (mem_Ioi.2 (hK.trans hy.1)) hy.1.le
          exact one_le_exp (by nlinarith)
      _ = ENNReal.ofReal (rexp (-p * w K)) *
            ∫⁻ y in Ioo K x, ENNReal.ofReal (rexp (p * w y)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr

/-- **A finite tail integral bounds the call prices.** For a scale `w` nondecreasing on `(0, ∞)`,
if `M = ∫ (∫_0^x exp (p · w y) dy) dρ(x)` is finite for some `p ≥ 0`, then
`∫ (x − K)⁺ dρ ≤ M · exp (−p · w K)` at every strike `K > 0`. -/
theorem integral_call_le_mul_exp (hw : MonotoneOn w (Ioi 0)) {p K : ℝ} (hp : 0 ≤ p) (hK : 0 < K)
    (hfin : tailExpIntegral ρ w p ≠ ∞) :
    callTransform ρ K ≤ (tailExpIntegral ρ w p).toReal * rexp (-p * w K) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (lintegral_call_le_mul_lintegral_tail ρ hw hp hK)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm] at h
  rwa [callTransform, integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ ↦ max (x - K) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _)
    ((measurable_id.sub_const K).max measurable_const).aestronglyMeasurable]

/-- **Call prices that are frequently large make the tail integral infinite**, in terms of lower
integrals. Let `w` be nondecreasing on `(0, ∞)` and let `K i` be strikes along which `w (K i)`
tends to infinity. If frequently `K i > 0` and `a · exp (−p · w (K i)) ≤ ∫⁻ (x − K i)⁺ dρ`, with
`a > 0`, then the tail integral at every `q > p` with `q ≥ 0` is infinite: a finite one would
bound the call prices by a multiple of `exp (−q · w K)` (`lintegral_call_le_mul_lintegral_tail`).
Nothing is asked of the mean of `ρ`. -/
theorem lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call {ι : Type*} {l : Filter ι}
    {K : ι → ℝ} (hmono : MonotoneOn w (Ioi 0)) (hK : Tendsto (fun i ↦ w (K i)) l atTop)
    {a p q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hpq : p < q)
    (h : ∃ᶠ i in l, 0 < K i ∧
      ENNReal.ofReal (a * rexp (-p * w (K i))) ≤ ∫⁻ x, ENNReal.ofReal (max (x - K i) 0) ∂ρ) :
    tailExpIntegral ρ w q = ∞ := by
  by_contra hfin
  set M := (tailExpIntegral ρ w q).toReal
  obtain ⟨i, ⟨hK0, hi⟩, hMK⟩ := (h.and_eventually
    (eventually_le_exp_mul_of_tendsto_atTop hK (M / a + 1) (sub_pos.2 hpq))).exists
  have hup := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (hi.trans (lintegral_call_le_mul_lintegral_tail ρ hmono hq hK0))
  rw [ENNReal.toReal_ofReal (mul_pos ha (exp_pos _)).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le] at hup
  have h1 : M < a * rexp ((q - p) * w (K i)) := by
    have := (div_lt_iff₀' ha).1 ((lt_add_one _).trans_le hMK)
    linarith
  have h2 : a * rexp ((q - p) * w (K i)) * rexp (-q * w (K i)) = a * rexp (-p * w (K i)) := by
    rw [mul_assoc, ← exp_add]
    ring_nf
  nlinarith [mul_lt_mul_of_pos_right h1 (exp_pos (-q * w (K i)))]

/-- **Call prices that are frequently large make the tail integral infinite.** For a scale `w`
that is nondecreasing on `(0, ∞)` and tends to infinity, if `a · exp (−p · w K) ≤ ∫ (x − K)⁺ dρ`
at arbitrarily large strikes, with `a > 0`, then the tail integral at every `q > p` with `q ≥ 0`
is infinite. A call price that is positive is the integral of an integrable payoff, so this is
`lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call` along all strikes. -/
theorem lintegral_tail_eq_top_of_frequently_mul_exp_le_integral_call
    (hmono : MonotoneOn w (Ioi 0)) (hW : Tendsto w atTop atTop) {a p q : ℝ} (ha : 0 < a)
    (hq : 0 ≤ q) (hpq : p < q)
    (h : ∃ᶠ K in atTop, a * rexp (-p * w K) ≤ callTransform ρ K) :
    tailExpIntegral ρ w q = ∞ := by
  refine lintegral_tail_eq_top_of_frequently_mul_exp_le_lintegral_call (K := id) hmono hW ha hq
    hpq ((h.and_eventually (eventually_gt_atTop 0)).mono fun K hK ↦ ⟨hK.2, ?_⟩)
  have hint : Integrable (fun x : ℝ ↦ max (x - K) 0) ρ :=
    Not.imp_symm integral_undef ((mul_pos ha (exp_pos _)).trans_le hK.1).ne'
  rw [id, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ le_max_right _ _)]
  exact ENNReal.ofReal_le_ofReal hK.1

/-! ### The call price bounds the tail integral -/

/-- The series `∑ (n + 1)ᵏ · exp (−δ (n + 1))` converges for `δ > 0`. -/
lemma summable_succ_pow_mul_exp_neg (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * rexp (-δ * ((n : ℝ) + 1)) := by
  simpa using (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hδ)

/-- **Call prices below `exp (−p · w)` make the tail integrals below `p` finite.** Let `w`
be nondecreasing on `(0, ∞)` and let `ρ` be a finite measure with a finite mean. If
`∫ (x − K)⁺ dρ ≤ exp (−p · w K)` at all large strikes, then
`∫ (∫_0^x exp (q · w y) dy) dρ(x) < ∞` for every `0 ≤ q < p`.

By Tonelli the tail integral is `∫_0^∞ exp (q · w y) · ρ (y, ∞) dy`. Above a strike `K₀` the
hypothesis gives `exp (q · w) ≤ C^{−q/p}` for the call price `C = callTransform ρ`, and
`lintegral_rpow_neg_callTransform_mul_tail_lt_top` shows that `∫ C^{−θ} ρ (y, ∞) dy` is finite for
`θ = q / p < 1`. Below `K₀` the integrand is bounded. A law with bounded support needs no
hypothesis on its call prices. -/
theorem lintegral_tail_lt_top_of_integral_call_le [IsFiniteMeasure ρ]
    (hmono : MonotoneOn w (Ioi 0)) (hint : Integrable (fun x : ℝ ↦ x) ρ) {p q : ℝ}
    (hq0 : 0 ≤ q) (hqp : q < p)
    (hC : ∀ᶠ K in atTop, callTransform ρ K ≤ rexp (-p * w K)) :
    tailExpIntegral ρ w q < ∞ := by
  simp only [tailExpIntegral]
  by_cases hsupp : ∃ B, ρ (Ioi B) = 0
  · -- a law with bounded support: the inner integral is bounded
    obtain ⟨B, hB⟩ := hsupp
    have hB1 : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
    have hae : ∀ᵐ x ∂ρ, x ≤ max B 1 := by
      rw [ae_iff]
      exact measure_mono_null (fun x hx ↦ (le_max_left B 1).trans_lt (not_le.1 hx)) hB
    calc ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))) ∂ρ
        ≤ ∫⁻ _, ENNReal.ofReal (max B 1 * rexp (q * w (max B 1))) ∂ρ := by
          refine lintegral_mono_ae (hae.mono fun x hx ↦ ?_)
          calc ∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))
              ≤ ∫⁻ _ in Ioo 0 x, ENNReal.ofReal (rexp (q * w (max B 1))) :=
                setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal
                  (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                    (hmono (mem_Ioi.2 hy.1) (mem_Ioi.2 hB1) (hy.2.le.trans hx)) hq0))
            _ = ENNReal.ofReal (x * rexp (q * w (max B 1))) := by
                rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
                  ← ENNReal.ofReal_mul' (exp_pos _).le]
            _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (exp_pos _).le)
      _ < ∞ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ _)
  have hsupp' : ∀ K, ρ (Ioi K) ≠ 0 := fun K hK ↦ hsupp ⟨K, hK⟩
  have hp0 : 0 < p := hq0.trans_lt hqp
  -- a positive strike `K₀` from which the hypothesis holds
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hC
  set K₀ := max K₁ 1
  have hK₀ : 0 < K₀ := one_pos.trans_le (le_max_right _ _)
  replace hC (K : ℝ) (hK : K₀ ≤ K) : callTransform ρ K ≤ rexp (-p * w K) :=
    hK₁ K ((le_max_left _ _).trans hK)
  have hCpos (K : ℝ) : 0 < callTransform ρ K := (callTransform_pos_iff hint K).2 (hsupp' K)
  -- the tail integral, by Tonelli
  have hmeas : AEMeasurable (fun y ↦ ENNReal.ofReal (rexp (q * w y)))
      (volume.restrict (Ioi 0)) :=
    (ENNReal.measurable_ofReal.comp measurable_exp).comp_aemeasurable
      ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioi hmono).const_mul q)
  rw [lintegral_lintegral_Ioo_eq_lintegral_mul_measure_Ioi ρ hmeas, ← Ioc_union_Ioi_eq_Ioi hK₀.le]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · -- below `K₀` the integrand is bounded
    calc ∫⁻ y in Ioc 0 K₀, ENNReal.ofReal (rexp (q * w y)) * ρ (Ioi y)
        ≤ ∫⁻ _ in Ioc 0 K₀, ENNReal.ofReal (rexp (q * w K₀)) * ρ univ :=
          setLIntegral_mono' measurableSet_Ioc fun y hy ↦ mul_le_mul'
            (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
              (hmono (mem_Ioi.2 hy.1) (mem_Ioi.2 hK₀) hy.2) hq0))) (measure_mono (subset_univ _))
      _ < ∞ := by
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ _)) ENNReal.ofReal_lt_top
  · -- above `K₀`: the weight is at most `C^{-θ}` for `θ = q / p`, and
    -- `lintegral_rpow_neg_callTransform_mul_tail_lt_top` is the level-set estimate
    set θ := q / p with hθ
    have hθ0 : 0 ≤ θ := div_nonneg hq0 hp0.le
    have hθ1 : θ < 1 := (div_lt_one hp0).2 hqp
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun y hy ↦ mul_le_mul'
      (ENNReal.ofReal_le_ofReal (?_ : rexp (q * w y) ≤ callTransform ρ y ^ (-θ))) le_rfl)
      (lintegral_rpow_neg_callTransform_mul_tail_lt_top hint hsupp' hθ0 hθ1 K₀)
    calc rexp (q * w y) = (rexp (-p * w y)) ^ (-θ) := by
          rw [← Real.exp_mul]
          congr 1
          rw [hθ]
          field_simp
      _ ≤ callTransform ρ y ^ (-θ) :=
          Real.rpow_le_rpow_of_nonpos (hCpos y) (hC y hy.le) (by linarith)

/-- **Above the tail index the call price is frequently large**: for a scale that is
nondecreasing on `(0, ∞)` and a finite measure with a finite mean, if `p̂_w < p` then
`exp (−p · w K) ≤ ∫ (x − K)⁺ dρ` at arbitrarily large strikes. With `integral_call_le_mul_exp`
this makes `p̂_w` the exponential rate, in the scale `w`, at which the call price decays
(Gulisashvili's Lemma 4.1, `l_w = p̂_w`; the level-set argument of
`lintegral_tail_lt_top_of_integral_call_le` stands in for his integration by parts). -/
theorem frequently_exp_le_integral_call [IsFiniteMeasure ρ] (hmono : MonotoneOn w (Ioi 0))
    (hint : Integrable (fun x : ℝ ↦ x) ρ) {p : ℝ≥0} (hp : tailExpMomentIndex ρ w < p) :
    ∃ᶠ K in atTop, rexp (-p * w K) ≤ callTransform ρ K := by
  by_contra h
  refine hp.not_ge (ENNReal.le_of_forall_nnreal_lt fun q hq ↦ le_iSup₂_of_le q ?_ le_rfl)
  exact lintegral_tail_lt_top_of_integral_call_le hmono hint q.2 (by exact_mod_cast hq)
    ((not_frequently.1 h).mono fun K hK ↦ (not_le.1 hK).le)

/-! ### The first index is at most the second -/

/-- **The exponential-moment index is at most the tail index**, `p̃_w ≤ p̂_w`, for a scale that is
nondecreasing on `(0, ∞)` and dominates the logarithm: `∫_0^x exp (q · w y) dy ≤ x · exp (q · w x)`,
and `x ≤ exp ((p − q) · w x)` for large `x`. -/
theorem expMomentIndex_le_tailExpMomentIndex [IsFiniteMeasure ρ] (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) :
    expMomentIndex ρ w ≤ tailExpMomentIndex ρ w := by
  refine iSup₂_le fun p hp ↦ ENNReal.le_of_forall_nnreal_lt fun q hq ↦ le_iSup₂_of_le q ?_ le_rfl
  have hqp : (q : ℝ) < p := by exact_mod_cast hq
  -- beyond `x₁`, `x ≤ exp ((p − q) · w x)`
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    (eventually_pow_le_exp_mul_of_tendsto_div_log hw 1 (sub_pos.2 hqp))
  set x₁ := max x₀ 2
  have hx₁2 : (2 : ℝ) ≤ x₁ := le_max_right _ _
  have hlarge {x : ℝ} (hx : x₁ ≤ x) : x ≤ rexp (((p : ℝ) - q) * w x) := by
    simpa using hx₀ x ((le_max_left _ _).trans hx)
  -- the inner integral is at most a constant plus `exp (p · w x)`
  have hbound (x : ℝ) : ∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))
      ≤ ENNReal.ofReal (x₁ * rexp (q * w x₁)) + ENNReal.ofReal (rexp (p * w x)) := by
    have hinner {b : ℝ} (hb : 0 < b) (hxb : x ≤ b) :
        ∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y)) ≤ ENNReal.ofReal (x * rexp (q * w b)) :=
      calc ∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))
          ≤ ∫⁻ _ in Ioo 0 x, ENNReal.ofReal (rexp (q * w b)) :=
            setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                (hmono (mem_Ioi.2 hy.1) (mem_Ioi.2 hb) (hy.2.le.trans hxb)) q.2))
        _ = ENNReal.ofReal (x * rexp (q * w b)) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
              ← ENNReal.ofReal_mul' (exp_pos _).le]
    rcases le_or_gt x x₁ with hx | hx
    · refine le_add_right ((hinner (by linarith) hx).trans (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right hx (exp_pos _).le
    · refine le_add_left ((hinner (by linarith) le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
      calc x * rexp (q * w x) ≤ rexp (((p : ℝ) - q) * w x) * rexp (q * w x) := by
            gcongr
            exact hlarge hx.le
        _ = rexp (p * w x) := by rw [← exp_add]; ring_nf
  calc ∫⁻ x, (∫⁻ y in Ioo 0 x, ENNReal.ofReal (rexp (q * w y))) ∂ρ
      ≤ ∫⁻ x, (ENNReal.ofReal (x₁ * rexp (q * w x₁)) + ENNReal.ofReal (rexp (p * w x))) ∂ρ :=
        lintegral_mono hbound
    _ = ENNReal.ofReal (x₁ * rexp (q * w x₁)) * ρ univ
          + ∫⁻ x, ENNReal.ofReal (rexp (p * w x)) ∂ρ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ _),
        Integrable.lintegral_lt_top hp⟩

/-! ### Exponential rates along a sequence -/

section Rate

variable {x δ : ℕ → ℝ}

/-- A scale that eventually gains at most a fixed amount `G` over each interval gains a vanishing
fraction of its height there, because `w (x n) ≥ n + 1`. -/
lemma eventually_le_one_add_mul_of_le_add (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) {G : ℝ}
    (hshort : ∀ᶠ n in atTop, w (x n + δ n) ≤ w (x n) + G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, w (x n + δ n) ≤ (1 + ε) * w (x n) := by
  filter_upwards [hshort, eventually_ge_atTop ⌈G / ε⌉₊] with n hn hnG
  have h1 : G ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 (Nat.ceil_le.1 hnG)
  nlinarith [mul_le_mul_of_nonneg_left (hx n) hε.le]

/-- Widths eventually below a multiple of `exp (−c · w (x n))` are eventually below
`exp (−(c − ε) · w (x n))`, for every `ε > 0`, because `w (x n)` tends to infinity. -/
lemma eventually_le_exp_of_eventually_le_mul_exp (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    {A c : ℝ} (h : ∀ᶠ n in atTop, δ n ≤ A * rexp (-c * w (x n))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, δ n ≤ rexp (-(c - ε) * w (x n)) := by
  filter_upwards [h, eventually_le_exp_mul_of_tendsto_atTop
    (tendsto_atTop_mono (fun n ↦ (lt_add_one _).le.trans (hx n)) tendsto_natCast_atTop_atTop)
    A hε] with n hn hA
  calc δ n ≤ A * rexp (-c * w (x n)) := hn
    _ ≤ rexp (ε * w (x n)) * rexp (-c * w (x n)) :=
        mul_le_mul_of_nonneg_right hA (exp_pos _).le
    _ = rexp (-(c - ε) * w (x n)) := by
        rw [← exp_add]
        congr 1
        ring

/-- Widths frequently above a positive multiple of `exp (−c · w (x n))` are frequently above
`exp (−(c + ε) · w (x n))`, for every `ε > 0`, because `w (x n)` tends to infinity. -/
lemma frequently_exp_le_of_frequently_mul_exp_le (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    {a c : ℝ} (ha : 0 < a) (h : ∃ᶠ n in atTop, a * rexp (-c * w (x n)) ≤ δ n) (ε : ℝ)
    (hε : 0 < ε) : ∃ᶠ n in atTop, rexp (-(c + ε) * w (x n)) ≤ δ n := by
  refine (h.and_eventually (eventually_le_exp_mul_of_tendsto_atTop
    (tendsto_atTop_mono (fun n ↦ (lt_add_one _).le.trans (hx n)) tendsto_natCast_atTop_atTop)
    a⁻¹ hε)).mono fun n hn ↦ le_trans ?_ hn.1
  calc rexp (-(c + ε) * w (x n)) = (rexp (ε * w (x n)))⁻¹ * rexp (-c * w (x n)) := by
        rw [← Real.exp_neg, ← exp_add]
        congr 1
        ring
    _ ≤ a * rexp (-c * w (x n)) :=
        mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ ha hn.2) (exp_pos _).le

/-- **The exponential rate of a width**: at a height `u > 0`, the rate `−log d / u` of a width
`d > 0`, read in `[0, ∞]`, exceeds `a ≥ 0` exactly when `d < exp (−a · u)`. -/
lemma ofReal_lt_ofReal_log_inv_div_iff {d u a : ℝ} (hd : 0 < d) (hu : 0 < u) (ha : 0 ≤ a) :
    ENNReal.ofReal a < ENNReal.ofReal (Real.log d⁻¹) / ENNReal.ofReal u ↔ d < rexp (-a * u) := by
  rw [← ENNReal.ofReal_div_of_pos hu, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha, lt_div_iff₀ hu,
    Real.log_inv, lt_neg, ← neg_mul, Real.log_lt_iff_lt_exp hd]

end Rate

/-! ### Mixtures weighted by `exp (−w)` -/

section Mixture

variable {α : Type*} [MeasurableSpace α] (w) (x : ℕ → ℝ) (κ : ℕ → Measure α)

/-- The measure with mass `exp (−w (x n))` on the `n`-th measure of a family `κ`:
`∑ₙ exp (−w (x n)) • κ n`. Its total mass is the total of the masses when every `κ n` is a
probability measure (`expMixture_univ`). -/
noncomputable def expMixture : Measure α :=
  Measure.sum fun n ↦ ENNReal.ofReal (rexp (-w (x n))) • κ n

/-- `expMixture w x κ` divided by the total of the masses, `∑ₙ exp (−w (x n))`, which does not
depend on `κ`. It is a probability measure when every `κ n` is one and the total of the masses is
finite (`isProbabilityMeasure_expMixtureLaw`), for instance when `n + 1 ≤ w (x n)`
(`tsum_ofReal_exp_neg_ne_top`). If the masses sum to `∞` the factor is `∞⁻¹ = 0` and this is the
zero measure; a `κ n` that is not a probability measure, the zero measure say, keeps its share of
the normaliser, and the result need not be a probability measure. -/
noncomputable def expMixtureLaw : Measure α :=
  (∑' n, ENNReal.ofReal (rexp (-w (x n))))⁻¹ • expMixture w x κ

variable {w x κ}

/-- The total of the masses is finite once `w` grows at least linearly along `x`. -/
lemma tsum_ofReal_exp_neg_ne_top (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) :
    ∑' n, ENNReal.ofReal (rexp (-w (x n))) ≠ ∞ :=
  Summable.tsum_ofReal_ne_top <| by
    simpa using Real.summable_exp_nat_mul_of_ge (c := -1) (by norm_num) (f := fun n ↦ w (x n))
      fun n ↦ by linarith [hx n]

/-- The total of the masses is positive. -/
lemma tsum_ofReal_exp_neg_ne_zero : ∑' n, ENNReal.ofReal (rexp (-w (x n))) ≠ 0 :=
  ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le
    (ENNReal.le_tsum (f := fun n ↦ ENNReal.ofReal (rexp (-w (x n)))) 0)).ne'

/-- A lower integral against `expMixture` is the series of the masses times the integrals
against the measures of the family. -/
lemma lintegral_expMixture (f : α → ℝ≥0∞) :
    ∫⁻ y, f y ∂expMixture w x κ = ∑' n, ENNReal.ofReal (rexp (-w (x n))) * ∫⁻ y, f y ∂κ n := by
  simp [expMixture, lintegral_sum_measure, lintegral_smul_measure]

/-- **A lower bound of the integrand, `κ n`-almost everywhere for each `n`, bounds the integral
from below**, for a family of probability measures. -/
lemma tsum_mul_le_lintegral_expMixture (hκ : ∀ n, IsProbabilityMeasure (κ n)) {f : α → ℝ≥0∞}
    {c : ℕ → ℝ≥0∞} (hf : ∀ n, ∀ᵐ y ∂κ n, c n ≤ f y) :
    ∑' n, ENNReal.ofReal (rexp (-w (x n))) * c n ≤ ∫⁻ y, f y ∂expMixture w x κ := by
  rw [lintegral_expMixture]
  refine ENNReal.tsum_le_tsum fun n ↦ mul_le_mul' le_rfl ?_
  have := hκ n
  calc c n = ∫⁻ _, c n ∂κ n := by simp
    _ ≤ _ := lintegral_mono_ae (hf n)

/-- **An upper bound of the integrand, `κ n`-almost everywhere for each `n`, bounds the integral
from above**, for a family of measures of total mass at most `1`. -/
lemma lintegral_expMixture_le_tsum_mul (hκ : ∀ n, κ n univ ≤ 1) {f : α → ℝ≥0∞}
    {c : ℕ → ℝ≥0∞} (hf : ∀ n, ∀ᵐ y ∂κ n, f y ≤ c n) :
    ∫⁻ y, f y ∂expMixture w x κ ≤ ∑' n, ENNReal.ofReal (rexp (-w (x n))) * c n := by
  rw [lintegral_expMixture]
  refine ENNReal.tsum_le_tsum fun n ↦ mul_le_mul' le_rfl ?_
  calc ∫⁻ y, f y ∂κ n ≤ ∫⁻ _, c n ∂κ n := lintegral_mono_ae (hf n)
    _ ≤ c n := by
        rw [lintegral_const]
        exact mul_le_of_le_one_right' (hκ n)

/-- For a family of probability measures the total mass is the total of the masses. -/
lemma expMixture_univ (hκ : ∀ n, IsProbabilityMeasure (κ n)) :
    expMixture w x κ univ = ∑' n, ENNReal.ofReal (rexp (-w (x n))) := by
  rw [← lintegral_one, lintegral_expMixture]
  simp [fun n ↦ (hκ n).measure_univ]

/-- The mixture law of a family of probability measures is a probability measure, once the total
of the masses is finite. -/
lemma isProbabilityMeasure_expMixtureLaw (hsum : ∑' n, ENNReal.ofReal (rexp (-w (x n))) ≠ ∞)
    (hκ : ∀ n, IsProbabilityMeasure (κ n)) : IsProbabilityMeasure (expMixtureLaw w x κ) :=
  ⟨by simp [expMixtureLaw, expMixture_univ hκ,
    ENNReal.inv_mul_cancel tsum_ofReal_exp_neg_ne_zero hsum]⟩

lemma lintegral_expMixtureLaw (f : α → ℝ≥0∞) :
    ∫⁻ y, f y ∂expMixtureLaw w x κ
      = (∑' n, ENNReal.ofReal (rexp (-w (x n))))⁻¹ * ∫⁻ y, f y ∂expMixture w x κ := by
  rw [expMixtureLaw, lintegral_smul_measure, smul_eq_mul]

/-- A lower integral that is finite against `expMixture` is finite against the law. -/
lemma lintegral_expMixtureLaw_lt_top {f : α → ℝ≥0∞} (h : ∫⁻ y, f y ∂expMixture w x κ < ∞) :
    ∫⁻ y, f y ∂expMixtureLaw w x κ < ∞ := by
  rw [lintegral_expMixtureLaw]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 tsum_ofReal_exp_neg_ne_zero)) h

/-- A lower integral against the law is finite exactly when it is against `expMixture`, once the
total of the masses is finite. -/
lemma lintegral_expMixtureLaw_lt_top_iff (hsum : ∑' n, ENNReal.ofReal (rexp (-w (x n))) ≠ ∞)
    (f : α → ℝ≥0∞) :
    ∫⁻ y, f y ∂expMixtureLaw w x κ < ∞ ↔ ∫⁻ y, f y ∂expMixture w x κ < ∞ := by
  refine ⟨fun h ↦ lt_top_iff_ne_top.2 fun hcon ↦ ?_, lintegral_expMixtureLaw_lt_top⟩
  rw [lintegral_expMixtureLaw, hcon, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hsum)] at h
  exact lt_irrefl _ h

/-- A property that holds `κ n`-almost everywhere for every `n` holds almost surely. -/
lemma ae_expMixtureLaw_of_forall {p : α → Prop} (h : ∀ n, ∀ᵐ y ∂κ n, p y) :
    ∀ᵐ y ∂expMixtureLaw w x κ, p y :=
  Measure.ae_smul_measure (Measure.ae_sum_iff.2 fun n ↦ Measure.ae_smul_measure (h n) _) _

/-- A mixture of measures that are absolutely continuous with respect to `μ` is so too. -/
theorem expMixtureLaw_absolutelyContinuous {μ : Measure α} (hκ : ∀ n, κ n ≪ μ) :
    expMixtureLaw w x κ ≪ μ :=
  (Measure.absolutelyContinuous_sum_left fun n ↦ (hκ n).smul_left _).smul_left _

/-- A set that one measure of the family charges has positive mass, once the total of the masses
is finite. -/
lemma expMixtureLaw_ne_zero (hsum : ∑' n, ENNReal.ofReal (rexp (-w (x n))) ≠ ∞) {s : Set α}
    {n : ℕ} (hn : κ n s ≠ 0) : expMixtureLaw w x κ s ≠ 0 := by
  rw [expMixtureLaw, Measure.smul_apply, smul_eq_mul]
  refine mul_ne_zero (ENNReal.inv_ne_zero.2 hsum) fun h ↦ ?_
  have h1 := Measure.sum_apply_eq_zero.1 h n
  rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
  exact h1.elim (ENNReal.ofReal_pos.2 (exp_pos _)).ne' hn

/-- **The law integrates what a summable sequence dominates**: if `|f| ≤ c n` holds
`κ n`-almost everywhere for each `n` and `∑ exp (−w (x n)) · c n` converges, then `f` is
integrable, for a family of measures of total mass at most `1`. -/
lemma integrable_expMixtureLaw_of_abs_le (hκ : ∀ n, κ n univ ≤ 1) {f : α → ℝ}
    (hf : AEStronglyMeasurable f (expMixtureLaw w x κ)) {c : ℕ → ℝ}
    (hc : ∀ n, ∀ᵐ y ∂κ n, |f y| ≤ c n) (hsum : Summable fun n ↦ rexp (-w (x n)) * c n) :
    Integrable f (expMixtureLaw w x κ) := by
  refine ⟨hf, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lintegral_expMixtureLaw_lt_top ((lintegral_expMixture_le_tsum_mul hκ
    (c := fun n ↦ ENNReal.ofReal (c n)) fun n ↦ (hc n).mono fun y hy ↦ ?_).trans_lt ?_)
  · rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hy
  · simpa only [← ENNReal.ofReal_mul (exp_pos _).le] using hsum.tsum_ofReal_lt_top

end Mixture

/-! ### Atoms weighted by `exp (−w)` -/

section Atoms

variable (w) (x : ℕ → ℝ)

/-- The measure with mass `exp (−w (x n))` at each point `x n`: the mixture of the Dirac masses
at the points. -/
noncomputable def expAtoms : Measure ℝ := expMixture w x fun n ↦ Measure.dirac (x n)

/-- The law with mass proportional to `exp (−w (x n))` at each point `x n`: `expAtoms`
normalised by its total mass, the mixture law of the Dirac masses at the points. It is a
probability measure when `n + 1 ≤ w (x n)`, which makes the masses summable
(`isProbabilityMeasure_expAtomLaw`); if the total mass is infinite the factor is `∞⁻¹ = 0` and
this is the zero measure. Points that repeat add their masses. -/
noncomputable def expAtomLaw : Measure ℝ := expMixtureLaw w x fun n ↦ Measure.dirac (x n)

variable {w x}

lemma lintegral_expAtoms (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expAtoms w x = ∑' n, ENNReal.ofReal (rexp (-w (x n))) * f (x n) := by
  simp [expAtoms, lintegral_expMixture]

/-- The total mass of the atoms is the total of the masses. -/
lemma expAtoms_univ : expAtoms w x univ = ∑' n, ENNReal.ofReal (rexp (-w (x n))) :=
  expMixture_univ fun _ ↦ inferInstance

/-- The total mass is finite once `w` grows at least linearly along the atoms. -/
lemma expAtoms_univ_ne_top (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) : expAtoms w x univ ≠ ∞ :=
  expAtoms_univ.trans_ne (tsum_ofReal_exp_neg_ne_top hx)

lemma expAtoms_univ_ne_zero : expAtoms w x univ ≠ 0 :=
  expAtoms_univ.trans_ne tsum_ofReal_exp_neg_ne_zero

lemma isProbabilityMeasure_expAtomLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) :
    IsProbabilityMeasure (expAtomLaw w x) :=
  isProbabilityMeasure_expMixtureLaw (tsum_ofReal_exp_neg_ne_top hx) fun _ ↦ inferInstance

/-- The normalising constant of `expAtomLaw` is positive. -/
lemma toReal_inv_expAtoms_univ_pos (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) :
    0 < (expAtoms w x univ)⁻¹.toReal :=
  ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (expAtoms_univ_ne_top hx))
    (ENNReal.inv_ne_top.2 expAtoms_univ_ne_zero)

lemma lintegral_expAtomLaw (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expAtomLaw w x
      = (expAtoms w x univ)⁻¹ * ∑' n, ENNReal.ofReal (rexp (-w (x n))) * f (x n) := by
  rw [expAtoms_univ, ← lintegral_expAtoms (w := w) (x := x) f]
  exact lintegral_expMixtureLaw f

/-- A lower integral against `expAtomLaw` is finite exactly when the series over the atoms is,
for atoms with `n + 1 ≤ w (x n)`. -/
lemma lintegral_expAtomLaw_lt_top_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y, f y ∂expAtomLaw w x < ∞ ↔
      ∑' n, ENNReal.ofReal (rexp (-w (x n))) * f (x n) < ∞ := by
  rw [← lintegral_expAtoms (w := w) (x := x) f]
  exact lintegral_expMixtureLaw_lt_top_iff (tsum_ofReal_exp_neg_ne_top hx) f

/-- **Integrability against `expAtomLaw` is summability over the atoms**, with the weights
`exp (−w (x n))`, for atoms with `n + 1 ≤ w (x n)`. -/
lemma integrable_expAtomLaw_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) {f : ℝ → ℝ} :
    Integrable f (expAtomLaw w x) ↔ Summable fun n ↦ rexp (-w (x n)) * |f (x n)| := by
  rw [expAtomLaw, expMixtureLaw, integrable_smul_measure
    (ENNReal.inv_ne_zero.2 (tsum_ofReal_exp_neg_ne_top hx))
    (ENNReal.inv_ne_top.2 tsum_ofReal_exp_neg_ne_zero), expMixture,
    integrable_sum_dirac_iff fun _ ↦ ENNReal.ofReal_ne_top]
  simp [ENNReal.toReal_ofReal (exp_pos _).le]

/-- A set that contains an atom has positive mass, for atoms with `n + 1 ≤ w (x n)`. -/
lemma expAtomLaw_ne_zero_of_mem (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) {s : Set ℝ} {n : ℕ}
    (hn : x n ∈ s) : expAtomLaw w x s ≠ 0 :=
  expMixtureLaw_ne_zero (tsum_ofReal_exp_neg_ne_top hx) (n := n)
    ((Measure.dirac_apply_of_mem hn).trans_ne one_ne_zero)

/-- The atomic law has unbounded support when its atoms go to infinity, `n + 1 ≤ x n`, with
`n + 1 ≤ w (x n)`. -/
lemma expAtomLaw_Ioi_ne_zero (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n))
    (hx1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ x n) (K : ℝ) : expAtomLaw w x (Ioi K) ≠ 0 :=
  expAtomLaw_ne_zero_of_mem hx (n := ⌈K⌉₊)
    (mem_Ioi.2 ((Nat.le_ceil K).trans_lt ((lt_add_one _).trans_le (hx1 _))))

/-- A property of every atom holds almost surely. -/
lemma ae_expAtomLaw_of_forall {P : ℝ → Prop} (h : ∀ n, P (x n)) : ∀ᵐ y ∂expAtomLaw w x, P y :=
  ae_expMixtureLaw_of_forall fun n ↦ by
    rw [ae_dirac_eq]
    exact h n

/-- **`exp (p · w)` is integrable for `expAtomLaw` exactly when `p < 1`**, for atoms with
`n + 1 ≤ w (x n)`: the mass `exp (−w (x n))` cancels the integrand `exp (w (x n))` at `p = 1`. -/
theorem integrable_exp_expAtomLaw_iff (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) {p : ℝ} :
    Integrable (fun y ↦ rexp (p * w y)) (expAtomLaw w x) ↔ p < 1 := by
  have hterm (n : ℕ) : rexp (-w (x n)) * |rexp (p * w (x n))| = rexp ((p - 1) * w (x n)) := by
    rw [abs_of_pos (exp_pos _), ← exp_add]
    ring_nf
  simp only [integrable_expAtomLaw_iff hx, hterm]
  refine ⟨fun h ↦ not_le.1 fun hp ↦ ?_, fun hp ↦ ?_⟩
  · -- for `p ≥ 1` the terms stay above `1`
    have h1 := h.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)
    obtain ⟨n, hn⟩ := h1.exists
    exact absurd hn (not_lt.2 (one_le_exp (mul_nonneg (by linarith)
      (le_trans (by positivity) (hx n)))))
  · exact Real.summable_exp_nat_mul_of_ge (sub_neg.2 hp) fun n ↦ by linarith [hx n]

/-- **The exponential-moment index of `expAtomLaw` is `1`**, for atoms with
`n + 1 ≤ w (x n)`. -/
theorem expMomentIndex_expAtomLaw (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) :
    expMomentIndex (expAtomLaw w x) w = 1 :=
  expMomentIndex_eq_one_of_integrable_exp_iff fun _ ↦ integrable_exp_expAtomLaw_iff hx

/-- **The call price of `expAtomLaw` is at least the contribution of one atom.** -/
theorem mul_exp_le_integral_call_expAtomLaw {K : ℝ}
    (hint : Integrable (fun y : ℝ ↦ max (y - K) 0) (expAtomLaw w x)) (n : ℕ) :
    (expAtoms w x univ)⁻¹.toReal * (rexp (-w (x n)) * max (x n - K) 0)
      ≤ callTransform (expAtomLaw w x) K := by
  unfold callTransform
  have hnn : (0 : ℝ) ≤ max (x n - K) 0 := le_max_right _ _
  have h : (expAtoms w x univ)⁻¹ *
      (ENNReal.ofReal (rexp (-w (x n))) * ENNReal.ofReal (max (x n - K) 0))
        ≤ ENNReal.ofReal (∫ y, max (y - K) 0 ∂expAtomLaw w x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _),
      lintegral_expAtomLaw]
    gcongr
    exact ENNReal.le_tsum (f := fun m ↦
      ENNReal.ofReal (rexp (-w (x m))) * ENNReal.ofReal (max (x m - K) 0)) n
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal
      (integral_nonneg (f := fun y : ℝ ↦ max (y - K) 0) fun _ ↦ le_max_right _ _)] at h2

/-- **`expAtomLaw` is the exponential tilt of the unweighted atomic measure**: the count of the
atoms `∑ₙ dirac (x n)` tilted by `−w` (`Measure.tilted`), for atoms whose scale grows past every
integer (`(n : ℝ) + 1 ≤ w (x n)`, which makes the masses summable). The tilt normalises the
masses `exp (−w (x n))` by their total, which is the normalisation the mixture law performs
with Dirac masses; the identification is the Esscher identity
`ofReal_integral_exp_smul_tilted`. -/
theorem expAtomLaw_eq_tilted {w : ℝ → ℝ} (hw : Measurable w) (x : ℕ → ℝ)
    (hx : ∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) :
    expAtomLaw w x =
      (Measure.sum fun n : ℕ ↦ Measure.dirac (x n)).tilted (fun y ↦ -w y) := by
  classical
  set ν : Measure ℝ := Measure.sum fun n : ℕ ↦ Measure.dirac (x n) with hν
  set S : ℝ≥0∞ := ∑' n, ENNReal.ofReal (rexp (-w (x n))) with hSdef
  have hint : ∫⁻ y, ENNReal.ofReal (rexp (-w y)) ∂ν = S := by
    rw [hν, lintegral_sum_measure]
    exact tsum_congr fun n ↦ lintegral_dirac _ _
  have hS : S ≠ ∞ := tsum_ofReal_exp_neg_ne_top hx
  have hSlt : S < ∞ := lt_top_iff_ne_top.2 hS
  have hS0 : S ≠ 0 := by
    have h1 : (0 : ℝ≥0∞) < ∑' n : ℕ, ENNReal.ofReal (rexp (-w (x n))) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.2 (exp_pos _))
        (le_tsum (f := fun n : ℕ ↦ ENNReal.ofReal (rexp (-w (x n)))) (a := 0))
    rw [hSdef]
    exact h1.ne'
  have hint2 : Integrable (fun y ↦ rexp (-w y)) ν :=
    ⟨(measurable_exp.comp (measurable_neg.comp hw)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (exp_pos _).le), hint]
      exact hSlt⟩
  have hintS : ENNReal.ofReal (∫ y, rexp (-w y) ∂ν) = S := by
    rw [ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ (exp_pos _).le), hint]
  have hdens : ν.withDensity (fun y ↦ ENNReal.ofReal (rexp (-w y)))
      = Measure.sum fun n : ℕ ↦ ENNReal.ofReal (rexp (-w (x n))) • Measure.dirac (x n) := by
    rw [hν, withDensity_sum]
    refine congrArg Measure.sum (funext fun n ↦ ?_)
    exact dirac_withDensity _ (x n)
  calc expAtomLaw w x
      = S⁻¹ • (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (rexp (-w (x n))) • Measure.dirac (x n)) :=
      rfl
    _ = S⁻¹ • ν.withDensity (fun y ↦ ENNReal.ofReal (rexp (-w y))) := by rw [hdens]
    _ = ν.tilted (fun y ↦ -w y) := by
        rw [← ofReal_integral_exp_smul_tilted hint2, hintS, ← mul_smul,
          ENNReal.inv_mul_cancel hS0 hS, one_smul]

end Atoms

end MathFinLib
