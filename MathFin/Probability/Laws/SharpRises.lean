/-
Copyright (c) 2026 Tasqo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tasqo
-/
module

public import MathFin.Probability.Analysis.LogDominated
public import MathFin.Probability.Laws.ExpMomentIndices
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Sharp rises of a scale, and when the two exponential-moment indices agree

Let `w` be a scale that is nondecreasing and nonnegative on `(0, ∞)` and dominates the
logarithm. Gulisashvili proved that the two indices of `ExpMomentIndices.lean` agree, for every
law, when for each `ε > 0` eventually

`exp ((1 − ε) · w x) ≤ ∫_0^x exp (w u) du`

(his condition (57), here `HasNoSharpRises`). The condition fails when, again and again, `w` gains
a fixed fraction of its height `w x` over a stretch too short to contribute to the integral.

This file proves his result and its converse. If the condition fails, put atoms of mass
proportional to `exp (−w (x n))` at points `x n` where the integral falls below
`exp ((1 − ε) · w (x n))`: the exponential-moment index of that law is `1`, since each atom
cancels `exp (w (x n))`, while its tail integral at any `p < 1 + ε` is finite: for
`1 ≤ p < 1 + ε`, `∫_0^{x n} exp (p · w) ≤ exp ((p − 1) · w (x n)) · ∫_0^{x n} exp (w)`, and for
`0 ≤ p < 1` the integral is at most the one at `p = 1`, because `w ≥ 0`. So for a given scale the
two indices agree for every law on the nonnegative reals with all moments finite and unbounded
support exactly when the scale has no sharp rises
(`forall_tailExpMomentIndex_eq_expMomentIndex_iff`).

The condition holds when the scale loses no fixed fraction of its height over a unit step back
(`hasNoSharpRises_of_eventually_le_sub_one`), for instance for the identity
(`hasNoSharpRises_id`), the scale of exponential tails.

## Main definitions

* `HasNoSharpRises`: Gulisashvili's condition (57) on a scale.

## Main results

* `not_hasNoSharpRises_iff`: a scale has sharp rises when, for some `ε > 0`,
  `∫_0^x exp (w u) du < exp ((1 − ε) · w x)` at arbitrarily large `x`.
* `hasNoSharpRises_of_eventually_le_sub_one`, `hasNoSharpRises_id`: a scale nondecreasing on
  `(0, ∞)` with `(1 − ε) · w x ≤ w (x − 1)` eventually, for every `ε > 0`, has no sharp rises; the
  identity is one.
* `HasNoSharpRises.eventually_exp_le_lintegral`: under the condition, `∫_0^x exp (p · w u) du`
  is eventually at least `exp (q · w x)` for every `q < p`.
* `tailExpMomentIndex_le_expMomentIndex`: under the condition, `p̂_w ≤ p̃_w` (his Lemma 4.3).
* `exists_atoms_tailExpMomentIndex_ge`: if `∫_0^x exp (w u) du < exp ((1 − ε) · w x)` for
  arbitrarily large `x`, some `expAtomLaw w x` has all moments, exponential-moment index `1` and
  tail index at least `1 + ε`.
* `forall_tailExpMomentIndex_eq_expMomentIndex_iff`: the two indices agree for every probability
  law on the nonnegative reals with all moments finite and unbounded support exactly when the
  scale has no sharp rises.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4, condition (57) and Lemma 4.3

## Tags

exponential moment, tail exponential-moment index, call price decay rate, regularity condition,
Hölder inequality, atomic law, counterexample, MSC 60E05, MSC 60E15
-/

@[expose] public section

namespace MathFin

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

variable {ρ : Measure ℝ} {w : ℝ → ℝ}

/-- **Gulisashvili's regularity condition** (57) on a scale `w`: for every `ε > 0`, eventually
`exp ((1 − ε) · w x) ≤ ∫_0^x exp (w u) du`. It fails when `w` keeps rising sharply: when, again
and again, a fixed fraction of the height `w x` is gained over a stretch too short to contribute
to the integral. -/
def HasNoSharpRises (w : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    ENNReal.ofReal (rexp ((1 - ε) * w x)) ≤ ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u))

/-- A scale has sharp rises when, for some `ε > 0`, `∫_0^x exp (w u) du < exp ((1 − ε) · w x)` at
arbitrarily large `x`. -/
theorem not_hasNoSharpRises_iff : ¬HasNoSharpRises w ↔ ∃ ε, 0 < ε ∧ ∃ᶠ x in atTop,
    ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u)) < ENNReal.ofReal (rexp ((1 - ε) * w x)) := by
  simp only [HasNoSharpRises, not_forall, not_eventually, not_le, exists_prop]

/-- **A scale that loses no fixed fraction of its height over a unit step back has no sharp
rises.** If `w` is nondecreasing on `(0, ∞)` and, for every `ε > 0`, eventually
`(1 − ε) · w x ≤ w (x − 1)`, then `w` satisfies Gulisashvili's condition: the stretch
`(x − 1, x)` alone contributes `exp (w (x − 1))` to the integral. -/
theorem hasNoSharpRises_of_eventually_le_sub_one (hmono : MonotoneOn w (Ioi 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, (1 - ε) * w x ≤ w (x - 1)) : HasNoSharpRises w := by
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop 1] with x hx hx1
  calc ENNReal.ofReal (rexp ((1 - ε) * w x)) ≤ ENNReal.ofReal (rexp (w (x - 1))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx)
    _ = ∫⁻ _ in Ioo (x - 1) x, ENNReal.ofReal (rexp (w (x - 1))) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_one, mul_one]
    _ ≤ ∫⁻ u in Ioo (x - 1) x, ENNReal.ofReal (rexp (w u)) :=
        setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (hmono (mem_Ioi.2 (sub_pos.2 hx1))
            (mem_Ioi.2 ((sub_pos.2 hx1).trans hu.1)) hu.1.le))
    _ ≤ ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u)) :=
        lintegral_mono_set (Ioo_subset_Ioo_left (sub_pos.2 hx1).le)

/-- **The identity has no sharp rises**: the scale `w x = x`, the scale of exponential tails,
satisfies Gulisashvili's condition (57). -/
theorem hasNoSharpRises_id : HasNoSharpRises (id : ℝ → ℝ) :=
  hasNoSharpRises_of_eventually_le_sub_one (monotone_id.monotoneOn _) fun ε hε ↦ by
    filter_upwards [eventually_ge_atTop (1 / ε)] with x hx
    have := (div_le_iff₀ hε).1 hx
    simp only [id]
    linarith

/-! ### No sharp rises: the indices agree -/

/-- Under Gulisashvili's condition, `∫_0^x exp (p · w u) du` is eventually at least
`exp (q · w x)` for every `q < p`: for `p ≤ 1` because `exp ((p − 1) · w)` is nonincreasing, for
`p > 1` by Hölder's inequality on `(0, x)`. -/
theorem HasNoSharpRises.eventually_exp_le_lintegral (h57 : HasNoSharpRises w)
    (hmono : MonotoneOn w (Ioi 0)) (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop)
    {p q : ℝ} (hqp : q < p) :
    ∀ᶠ x in atTop, ENNReal.ofReal (rexp (q * w x))
      ≤ ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (p * w u)) := by
  rcases le_or_gt p 1 with hp1 | hp1
  · filter_upwards [h57 (p - q) (sub_pos.2 hqp), eventually_gt_atTop 0] with x hx hx0
    calc ENNReal.ofReal (rexp (q * w x))
        = ENNReal.ofReal (rexp ((p - 1) * w x)) * ENNReal.ofReal (rexp ((1 - (p - q)) * w x)) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          ring_nf
      _ ≤ ENNReal.ofReal (rexp ((p - 1) * w x)) *
            ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u)) := by gcongr
      _ = ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp ((p - 1) * w x)) * ENNReal.ofReal (rexp (w u)) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (p * w u)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have := hmono (mem_Ioi.2 hu.1) (mem_Ioi.2 hx0) hu.2.le
          nlinarith
  · have hp0 : 0 < p := by linarith
    set ε := (1 - q / p) / 2 with hε
    have hε0 : 0 < ε := half_pos (sub_pos.2 ((div_lt_one hp0).2 hqp))
    filter_upwards [h57 ε hε0, eventually_gt_atTop 1,
      eventually_pow_le_exp_mul_of_tendsto_div_log hw 1 (half_pos hε0),
      (tendsto_atTop_of_tendsto_div_log hw).eventually_gt_atTop 0] with x hx hx1 hxpow hwx
    have hx0 : 0 < x := by linarith
    by_contra hlt
    rw [not_le] at hlt
    -- Hölder's inequality for `exp (w)` against `1` on `(0, x)`
    have hconj := Real.HolderConjugate.conjExponent hp1
    have hf : AEMeasurable (fun u ↦ ENNReal.ofReal (rexp (w u))) (volume.restrict (Ioo 0 x)) :=
      (ENNReal.measurable_ofReal.comp measurable_exp).comp_aemeasurable
        (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (hmono.mono Ioo_subset_Ioi_self))
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 x)) hconj hf
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    have hfp (u : ℝ) : ENNReal.ofReal (rexp (w u)) ^ p = ENNReal.ofReal (rexp (p * w u)) := by
      rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← Real.exp_mul, mul_comm]
    simp only [Pi.mul_apply, mul_one, hfp, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero,
      one_mul] at hH
    -- combine with the hypothesis and the failure of the claim
    have h1 : (∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (p * w u))) ^ (1 / p)
        ≤ ENNReal.ofReal (rexp (q / p * w x)) := by
      calc (∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (p * w u))) ^ (1 / p)
          ≤ ENNReal.ofReal (rexp (q * w x)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hlt.le (by positivity)
        _ = ENNReal.ofReal (rexp (q / p * w x)) := by
            rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← Real.exp_mul]
            ring_nf
    have h2 : ENNReal.ofReal x ^ (1 / Real.conjExponent p) ≤ ENNReal.ofReal x := by
      rw [ENNReal.ofReal_rpow_of_pos hx0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : 1 / Real.conjExponent p ≤ 1 := by
        rw [Real.conjExponent, one_div_div, div_le_one hp0]
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_le hx1.le hle
    have h3 : ENNReal.ofReal (rexp ((1 - ε) * w x))
        ≤ ENNReal.ofReal (rexp (q / p * w x) * x) := by
      rw [ENNReal.ofReal_mul (exp_pos _).le]
      exact hx.trans (hH.trans (mul_le_mul' h1 h2))
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    -- `exp ((1 − ε) w) ≤ exp ((q/p) w) · x ≤ exp ((q/p + ε/2) w)` contradicts `w x > 0`
    have h4 : rexp ((1 - ε) * w x) ≤ rexp (q / p * w x + ε / 2 * w x) := by
      rw [exp_add]
      exact h3.trans (mul_le_mul_of_nonneg_left (by simpa using hxpow) (exp_pos _).le)
    rw [Real.exp_le_exp] at h4
    have h6 : (1 - ε) * w x - q / p * w x = ε * w x := by rw [hε]; ring
    linarith [mul_pos hε0 hwx]

/-- **Under Gulisashvili's condition the tail index is at most the exponential-moment index**
(the half of his Lemma 4.3 that uses the condition): for a scale that is nondecreasing on
`(0, ∞)`, dominates the logarithm and has no sharp rises, and a finite measure on the nonnegative
reals, `p̂_w ≤ p̃_w`. With `expMomentIndex_le_tailExpMomentIndex` the two agree. The measure may
charge `0`: an atom there adds `exp (p · w 0)` times its mass to the exponential moment and
nothing to the tail integral, whatever the value `w 0`. -/
theorem tailExpMomentIndex_le_expMomentIndex [IsFiniteMeasure ρ] (hmono : MonotoneOn w (Ioi 0))
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x)
    (h57 : HasNoSharpRises w) : tailExpMomentIndex ρ w ≤ expMomentIndex ρ w := by
  -- a function monotone on `(0, ∞)` is measurable for a measure carried by `{0} ∪ (0, ∞)`
  have hwm : AEMeasurable w ρ := by
    have h := aemeasurable_union_iff.2
      ⟨aemeasurable_restrict_of_monotoneOn (μ := ρ) (measurableSet_singleton 0)
          (subsingleton_singleton.monotoneOn w),
        aemeasurable_restrict_of_monotoneOn (μ := ρ) measurableSet_Ioi hmono⟩
    rwa [Measure.restrict_eq_self_of_ae_mem (hρ.mono fun x hx ↦ hx.eq_or_lt.imp Eq.symm id)] at h
  refine iSup₂_le fun p hp ↦ ENNReal.le_of_forall_nnreal_lt fun q hq ↦ le_iSup₂_of_le q ?_ le_rfl
  have hqp : (q : ℝ) < p := by exact_mod_cast hq
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (h57.eventually_exp_le_lintegral hmono hw hqp)
  set x₁ := max x₀ 1
  have hx₁0 : 0 < x₁ := one_pos.trans_le (le_max_right _ _)
  -- almost surely, `exp (q · w x)` is at most a constant plus the tail integrand at `p`
  have hbound : ∀ᵐ x ∂ρ, ENNReal.ofReal (rexp (q * w x))
      ≤ ENNReal.ofReal (rexp (q * w 0)) + ENNReal.ofReal (rexp (q * w x₁))
        + ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (p * w u)) := by
    filter_upwards [hρ] with x hx
    rcases hx.eq_or_lt with rfl | hx0
    · exact le_add_right le_self_add
    rcases le_or_gt x x₁ with hxx | hxx
    · exact le_add_right (le_add_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (hmono (mem_Ioi.2 hx0) (mem_Ioi.2 hx₁0) hxx) q.2))))
    · exact le_add_left (hx₀ x ((le_max_left _ _).trans hxx.le))
  refine ⟨(measurable_exp.comp_aemeasurable (hwm.const_mul _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  calc ∫⁻ x, ENNReal.ofReal (rexp (q * w x)) ∂ρ
      ≤ ∫⁻ x, (ENNReal.ofReal (rexp (q * w 0)) + ENNReal.ofReal (rexp (q * w x₁))
          + ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (p * w u))) ∂ρ := lintegral_mono_ae hbound
    _ = (ENNReal.ofReal (rexp (q * w 0)) + ENNReal.ofReal (rexp (q * w x₁))) * ρ univ
          + ∫⁻ x, (∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (p * w u))) ∂ρ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
    _ < ∞ := ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
          (measure_lt_top ρ _), hp⟩

/-! ### Sharp rises: atoms separate the indices -/

/-- **Atoms at sharp rises separate the two indices.** Let `w` be nondecreasing and nonnegative
on `(0, ∞)` and dominate the logarithm. If `∫_0^x exp (w u) du < exp ((1 − ε) · w x)` for
arbitrarily large `x`, then there are points `x n ≥ n + 1` with `w (x n) ≥ n + 1` along which
`expAtomLaw w x` has all moments and tail index at least `1 + ε`, while its exponential-moment
index is `1` (`expMomentIndex_expAtomLaw`). The proof takes each `x n` at a sharp rise; the
statement does not record it. -/
theorem exists_atoms_tailExpMomentIndex_ge (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u) (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∃ᶠ x in atTop,
      ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u)) < ENNReal.ofReal (rexp ((1 - ε) * w x))) :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ x n) ∧
      (∀ k : ℕ, Integrable (fun y : ℝ ↦ y ^ k) (expAtomLaw w x)) ∧
      1 + ENNReal.ofReal ε ≤ tailExpMomentIndex (expAtomLaw w x) w := by
  have hW := tendsto_atTop_of_tendsto_div_log hw
  -- choose the atoms: a sharp rise at `x n`, with `w (x n) ≥ n + 1`, `x n ≥ n + 1` and
  -- `(x n) ^ n ≤ exp (w (x n) / 2)`
  have hex (n : ℕ) : ∃ x, ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u))
      < ENNReal.ofReal (rexp ((1 - ε) * w x)) ∧ (n : ℝ) + 1 ≤ w x ∧ (n : ℝ) + 1 ≤ x ∧
      x ^ n ≤ rexp (w x / 2) := by
    have hev : ∀ᶠ x in atTop, (n : ℝ) + 1 ≤ w x ∧ (n : ℝ) + 1 ≤ x ∧ x ^ n ≤ rexp (w x / 2) := by
      filter_upwards [hW.eventually_ge_atTop ((n : ℝ) + 1), eventually_ge_atTop ((n : ℝ) + 1),
        eventually_pow_le_exp_mul_of_tendsto_div_log hw n (half_pos one_pos)] with x h1 h2 h3
      exact ⟨h1, h2, by rwa [show (1 / 2 : ℝ) * w x = w x / 2 by ring] at h3⟩
    obtain ⟨x, hx1, hx2⟩ := (h.and_eventually hev).exists
    exact ⟨x, hx1, hx2⟩
  choose x hx using hex
  have hxw (n : ℕ) : (n : ℝ) + 1 ≤ w (x n) := (hx n).2.1
  have hx0 (n : ℕ) : 0 < x n := (by positivity : (0 : ℝ) < n + 1).trans_le (hx n).2.2.1
  refine ⟨x, hxw, fun n ↦ (hx n).2.2.1, fun k ↦ ?_, ?_⟩
  · -- moments: for `n ≥ k`, `(x n) ^ k ≤ (x n) ^ n ≤ exp (w (x n) / 2)`
    rw [integrable_expAtomLaw_iff hxw]
    refine Summable.of_norm_bounded_eventually_nat
      (Real.summable_exp_nat_mul_of_ge (c := -(1 / 2)) (by norm_num)
        (f := fun n ↦ (n : ℝ) + 1) fun n ↦ (lt_add_one (n : ℝ)).le) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have h1 : (1 : ℝ) ≤ x n := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hx n).2.2.1
    have hpow : x n ^ k ≤ rexp (w (x n) / 2) :=
      (pow_le_pow_right₀ h1 hn).trans (hx n).2.2.2
    rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc rexp (-w (x n)) * x n ^ k ≤ rexp (-w (x n)) * rexp (w (x n) / 2) := by gcongr
      _ = rexp (-(w (x n) / 2)) := by rw [← exp_add]; ring_nf
      _ ≤ rexp (-(1 / 2) * ((n : ℝ) + 1)) := Real.exp_le_exp.2 (by linarith [hxw n])
  · -- the tail integral is finite for every `q < 1 + ε`
    refine le_tailExpMomentIndex fun q hq ↦ ?_
    have hq' : (q : ℝ) < 1 + ε := by
      have : (q : ℝ≥0∞) < ENNReal.ofReal (1 + ε) := by
        rwa [ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 (by rwa [ENNReal.ofReal_coe_nnreal])
    set p := max (q : ℝ) 1
    have hp1 : 1 ≤ p := le_max_right _ _
    have hpε : p < 1 + ε := max_lt hq' (by linarith)
    rw [lintegral_expAtomLaw_lt_top_iff hxw]
    refine (ENNReal.tsum_le_tsum fun n ↦ ?_).trans_lt
      ((ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (exp_pos _).le)
        (Real.summable_exp_nat_mul_of_ge (c := -(1 + ε - p)) (by linarith)
          (f := fun n ↦ w (x n)) fun n ↦ by linarith [hxw n])).symm.trans_lt
            ENNReal.ofReal_lt_top)
    have hinner : ∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (q * w u))
        ≤ ENNReal.ofReal (rexp ((p - 1) * w (x n))) *
          ∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (w u)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hwu : 0 ≤ w u := hpos u hu.1
      have hmon : w u ≤ w (x n) := hmono (mem_Ioi.2 hu.1) (mem_Ioi.2 (hx0 n)) hu.2.le
      have h1 : (q : ℝ) * w u ≤ p * w u := mul_le_mul_of_nonneg_right (le_max_left _ _) hwu
      nlinarith
    calc ENNReal.ofReal (rexp (-w (x n))) * ∫⁻ u in Ioo 0 (x n), ENNReal.ofReal (rexp (q * w u))
        ≤ ENNReal.ofReal (rexp (-w (x n))) * (ENNReal.ofReal (rexp ((p - 1) * w (x n))) *
            ENNReal.ofReal (rexp ((1 - ε) * w (x n)))) := by
          gcongr
          exact hinner.trans (by gcongr; exact (hx n).1.le)
      _ = ENNReal.ofReal (rexp (-(1 + ε - p) * w (x n))) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
            ← exp_add, ← exp_add]
          ring_nf

/-- **The two indices agree for every law exactly when the scale has no sharp rises.** For a
scale that is nondecreasing and nonnegative on `(0, ∞)` and dominates the logarithm,
`tailExpMomentIndex ρ w = expMomentIndex ρ w` for every probability law `ρ` on the nonnegative
reals with all moments finite and unbounded support, `ρ (K, ∞) ≠ 0` for every `K`, if and only if
`w` satisfies Gulisashvili's condition. These are the laws of the conjecture: an asset price at
the maturity that is nonnegative, has all moments and makes every call worth something. Under the
condition the indices agree without the moments and without the support
(`tailExpMomentIndex_le_expMomentIndex`); the statement keeps both so that the law which separates
the indices of a scale with sharp rises is of the class the equivalence is about. -/
theorem forall_tailExpMomentIndex_eq_expMomentIndex_iff (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u) (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) :
    (∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → (∀ᵐ x ∂ρ, 0 ≤ x) →
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) → (∀ K, ρ (Ioi K) ≠ 0) →
      tailExpMomentIndex ρ w = expMomentIndex ρ w) ↔ HasNoSharpRises w := by
  refine ⟨fun h ↦ ?_,
    fun h ρ _ hρ _ _ ↦ le_antisymm ?_ (expMomentIndex_le_tailExpMomentIndex hmono hw)⟩
  · by_contra hns
    obtain ⟨ε, hε, hfreq⟩ := not_hasNoSharpRises_iff.1 hns
    obtain ⟨x, hxw, hx1, hmom, htail⟩ := exists_atoms_tailExpMomentIndex_ge hmono hpos hw hε hfreq
    have heq := h (expAtomLaw w x) (isProbabilityMeasure_expAtomLaw hxw)
      (ae_expAtomLaw_of_forall fun n ↦ (by positivity : (0 : ℝ) ≤ n + 1).trans (hx1 n)) hmom
      (expAtomLaw_Ioi_ne_zero hxw hx1)
    rw [expMomentIndex_expAtomLaw hxw] at heq
    exact absurd (heq ▸ htail)
      (not_le.2 (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε).ne'))
  · exact tailExpMomentIndex_le_expMomentIndex hmono hw hρ h

end MathFin
