/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev
-/
module

public import MathFinLib.Probability.Analysis.LogDominated
public import MathFinLib.Probability.Laws.ExpMoment.SpreadAtoms
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Sharp rises of a scale, and when the two exponential-moment indices agree

Let `w` be a scale that is nondecreasing and nonnegative on `(0, ∞)` and dominates the
logarithm. Gulisashvili proved that the two indices of `Indices.lean` agree, for every
law on the nonnegative reals, when for each `ε > 0` eventually

`exp ((1 − ε) · w x) ≤ ∫_0^x exp (w u) du`

(his condition (57), here `HasNoSharpRises`). The condition fails when, again and again, `w` gains
a fixed fraction of its height `w x` over a stretch too short to contribute to the integral.

This file proves his result and its converse. If the condition fails, put atoms of mass
proportional to `exp (−w (x n))` at points `x n` where the integral falls below
`exp ((1 − ε) · w (x n))`: the exponential-moment index of that law is `1`, since each atom
cancels `exp (w (x n))`, while its tail integral at any `p < 1 + ε` is finite: for
`1 ≤ p < 1 + ε`, `∫_0^{x n} exp (p · w) ≤ exp ((p − 1) · w (x n)) · ∫_0^{x n} exp (w)`, and for
`0 ≤ p < 1` the integral is at most the one at `p = 1`, because `w ≥ 0`. The atoms can be taken
where the scale gains at most `1` over a short stretch to the right, and each then spread over a
short interval inside that stretch (`SpreadAtoms.lean`): the law that separates the indices has a
density (`exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`). So for a given
scale the two indices agree for every law on the nonnegative reals with all moments finite and
unbounded support exactly when the scale has no sharp rises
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
* `tailExpMomentIndex_le_expMomentIndex`: under the condition, for a finite measure on the
  nonnegative reals, `p̂_w ≤ p̃_w` (the half of his Lemma 4.3 that uses it).
* `exists_forall_lintegral_exp_lt`, `exists_forall_le_add_one_of_monotoneOn`,
  `frequently_lintegral_exp_lt_and_exists_le_add_one`: for `ε ≤ 1` a sharp rise persists over a
  stretch to the right, so sharp rises occur at points after which the scale gains at most `1`
  over a short stretch.
* `exists_atoms_tailExpMomentIndex_ge`: if `∫_0^x exp (w u) du < exp ((1 − ε) · w x)` together
  with a property `P x` for arbitrarily large `x`, some `expAtomLaw w x` with atoms where `P`
  holds has all moments, exponential-moment index `1` (`expMomentIndex_expAtomLaw`) and tail
  index at least `1 + ε`.
* `exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`: a scale with sharp rises
  has a probability law with a density, carried by `(0, ∞)`, with all moments and unbounded
  support, whose exponential-moment index is `1` and whose tail index is greater than `1`.
* `forall_tailExpMomentIndex_eq_expMomentIndex_iff`: the two indices agree for every probability
  law on the nonnegative reals with all moments finite and unbounded support exactly when the
  scale has no sharp rises.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 4, condition (57) and Lemma 4.3

## Tags

exponential moment, tail exponential-moment index, call price decay rate, regularity condition,
Hölder inequality, atomic law, absolutely continuous law, counterexample, MSC 60E05, MSC 60E15
-/

@[expose] public section

namespace MathFinLib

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

/-! ### Sharp rises: a law with a density separates the indices -/

/-- **A sharp rise persists to the right.** Let `w` be nondecreasing on `(0, ∞)` and `ε ≤ 1`. If
`∫_0^x exp (w u) du < exp ((1 − ε) · w x)` at a point `x > 0`, the same holds at every point of
a stretch `[x, x + η)`: up to `x + 1` the integrand is at most `exp (w (x + 1))`, so the integral
grows by less than the gap over a short enough stretch, and the right-hand side does not
decrease. -/
lemma exists_forall_lintegral_exp_lt (hmono : MonotoneOn w (Ioi 0)) {ε : ℝ} (hε : ε ≤ 1)
    {x : ℝ} (hx : 0 < x)
    (h : ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u)) < ENNReal.ofReal (rexp ((1 - ε) * w x))) :
    ∃ η > 0, ∀ y, x ≤ y → y < x + η →
      ∫⁻ u in Ioo 0 y, ENNReal.ofReal (rexp (w u)) < ENNReal.ofReal (rexp ((1 - ε) * w y)) := by
  obtain ⟨r, hr, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 h
  refine ⟨min 1 (r / rexp (w (x + 1))), lt_min one_pos (div_pos (NNReal.coe_pos.2 hr) (exp_pos _)),
    fun y hxy hy ↦ ?_⟩
  have hy1 : y < x + 1 := hy.trans_le (add_le_add le_rfl (min_le_left _ _))
  have hyr : (y - x) * rexp (w (x + 1)) ≤ r :=
    ((lt_div_iff₀ (exp_pos _)).1 ((sub_lt_iff_lt_add'.2 hy).trans_le (min_le_right _ _))).le
  calc ∫⁻ u in Ioo 0 y, ENNReal.ofReal (rexp (w u))
      ≤ ∫⁻ u in Ioo 0 x ∪ Ico x y, ENNReal.ofReal (rexp (w u)) :=
        lintegral_mono_set fun u hu ↦ (lt_or_ge u x).elim (fun h ↦ .inl ⟨hu.1, h⟩)
          fun h ↦ .inr ⟨h, hu.2⟩
    _ ≤ (∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u)))
          + ∫⁻ u in Ico x y, ENNReal.ofReal (rexp (w u)) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u))) + r := by
        gcongr
        calc ∫⁻ u in Ico x y, ENNReal.ofReal (rexp (w u))
            ≤ ∫⁻ _ in Ico x y, ENNReal.ofReal (rexp (w (x + 1))) :=
              setLIntegral_mono' measurableSet_Ico fun u hu ↦ ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.2 (hmono (mem_Ioi.2 (hx.trans_le hu.1))
                  (mem_Ioi.2 (by linarith)) (hu.2.le.trans hy1.le)))
          _ = ENNReal.ofReal ((y - x) * rexp (w (x + 1))) := by
              rw [setLIntegral_const, Real.volume_Ico, mul_comm (ENNReal.ofReal (rexp _)),
                ← ENNReal.ofReal_mul' (exp_pos _).le]
          _ ≤ r := (ENNReal.ofReal_le_ofReal hyr).trans_eq (ENNReal.ofReal_coe_nnreal)
    _ < ENNReal.ofReal (rexp ((1 - ε) * w x)) := hlt
    _ ≤ ENNReal.ofReal (rexp ((1 - ε) * w y)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (hmono (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy) (sub_nonneg.2 hε)))

/-- A scale that is nondecreasing on `(0, ∞)` gains at most `1` between any two points of a
short enough stretch `(x, y₀]` to the right of a point `x > 0`: `y₀` is a point of `(x, x + 1)`
where the scale is within `1` of its infimum there. -/
lemma exists_forall_le_add_one_of_monotoneOn (hmono : MonotoneOn w (Ioi 0)) {x : ℝ}
    (hx : 0 < x) : ∃ y₀ > x, ∀ y y', x < y → y ≤ y' → y' ≤ y₀ → w y' ≤ w y + 1 := by
  have hne : (w '' Ioo x (x + 1)).Nonempty :=
    ⟨w (x + 1 / 2), mem_image_of_mem w ⟨by linarith, by linarith⟩⟩
  have hbdd : BddBelow (w '' Ioo x (x + 1)) := ⟨w x, by
    rintro _ ⟨y, hy, rfl⟩
    exact hmono (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans hy.1)) hy.1.le⟩
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_one (sInf (w '' Ioo x (x + 1))))
  refine ⟨y₀, hy₀.1, fun y y' hy hyy' hy' ↦ ?_⟩
  have h1 : sInf (w '' Ioo x (x + 1)) ≤ w y :=
    csInf_le hbdd (mem_image_of_mem w ⟨hy, (hyy'.trans hy').trans_lt hy₀.2⟩)
  have h2 : w y' ≤ w y₀ :=
    hmono (mem_Ioi.2 (hx.trans (hy.trans_le hyy'))) (mem_Ioi.2 (hx.trans hy₀.1)) hy'
  linarith

/-- **Sharp rises occur at points after which the scale gains at most `1`.** Let `w` be
nondecreasing on `(0, ∞)` and `ε ≤ 1`. If `∫_0^x exp (w u) du < exp ((1 − ε) · w x)` at
arbitrarily large `x`, then it holds at arbitrarily large `x` that also have a stretch
`(x, x + δ]` over which the scale gains at most `1`: a sharp rise persists to the right
(`exists_forall_lintegral_exp_lt`), and a nondecreasing scale gains little over short stretches
away from the point itself (`exists_forall_le_add_one_of_monotoneOn`). -/
theorem frequently_lintegral_exp_lt_and_exists_le_add_one (hmono : MonotoneOn w (Ioi 0))
    {ε : ℝ} (hε : ε ≤ 1)
    (h : ∃ᶠ x in atTop,
      ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u)) < ENNReal.ofReal (rexp ((1 - ε) * w x))) :
    ∃ᶠ x in atTop, ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u))
        < ENNReal.ofReal (rexp ((1 - ε) * w x)) ∧ ∃ δ > 0, w (x + δ) ≤ w x + 1 := by
  refine frequently_atTop.2 fun a ↦ ?_
  obtain ⟨x, hxa, hx⟩ := frequently_atTop.1 h (max a 1)
  have hx0 : 0 < x := one_pos.trans_le ((le_max_right a 1).trans hxa)
  obtain ⟨η, hη, hsharp⟩ := exists_forall_lintegral_exp_lt hmono hε hx0 hx
  obtain ⟨y₀, hy₀, hgain⟩ := exists_forall_le_add_one_of_monotoneOn hmono hx0
  have hm : 0 < min η (y₀ - x) := lt_min hη (sub_pos.2 hy₀)
  exact ⟨x + min η (y₀ - x) / 2, ((le_max_left a 1).trans hxa).trans (by linarith),
    hsharp _ (by linarith) (by linarith [min_le_left η (y₀ - x)]), min η (y₀ - x) / 2,
    half_pos hm, hgain _ _ (by linarith) (by linarith) (by linarith [min_le_right η (y₀ - x)])⟩

/-- **Atoms at sharp rises separate the two indices.** Let `w` be nondecreasing and nonnegative
on `(0, ∞)` and dominate the logarithm. If, at arbitrarily large `x`,
`∫_0^x exp (w u) du < exp ((1 − ε) · w x)` and a property `P x` holds, then there are points
`x n ≥ n + 1` with `P (x n)` and `w (x n) ≥ n + 1` along which `expAtomLaw w x` has all moments
and tail index at least `1 + ε`, while its exponential-moment index is `1`
(`expMomentIndex_expAtomLaw`). The proof takes each `x n` at a sharp rise; of that the statement
records only `P`. -/
theorem exists_atoms_tailExpMomentIndex_ge (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u) (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) {P : ℝ → Prop}
    (h : ∃ᶠ x in atTop, ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u))
      < ENNReal.ofReal (rexp ((1 - ε) * w x)) ∧ P x) :
    ∃ x : ℕ → ℝ, (∀ n, P (x n)) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ w (x n)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ x n) ∧
      (∀ k : ℕ, Integrable (fun y : ℝ ↦ y ^ k) (expAtomLaw w x)) ∧
      1 + ENNReal.ofReal ε ≤ tailExpMomentIndex (expAtomLaw w x) w := by
  have hW := tendsto_atTop_of_tendsto_div_log hw
  -- choose the atoms: a sharp rise at `x n` where `P` holds, with `w (x n) ≥ n + 1`, `x n ≥ n + 1`
  have hex (n : ℕ) : ∃ x, (∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u))
      < ENNReal.ofReal (rexp ((1 - ε) * w x)) ∧ P x) ∧ (n : ℝ) + 1 ≤ w x ∧ (n : ℝ) + 1 ≤ x :=
    (h.and_eventually ((hW.eventually_ge_atTop ((n : ℝ) + 1)).and
      (eventually_ge_atTop ((n : ℝ) + 1)))).exists
  choose x hx using hex
  have hxw (n : ℕ) : (n : ℝ) + 1 ≤ w (x n) := (hx n).2.1
  have hx0 (n : ℕ) : 0 < x n := (by positivity : (0 : ℝ) < n + 1).trans_le (hx n).2.2
  have := isProbabilityMeasure_expAtomLaw hxw
  refine ⟨x, fun n ↦ (hx n).1.2, hxw, fun n ↦ (hx n).2.2, fun k ↦
    integrable_pow_of_integrable_exp_mul_of_tendsto_div_log hw
      (ae_expAtomLaw_of_forall fun n ↦ (hx0 n).le) (half_pos one_pos)
      ((integrable_exp_expAtomLaw_iff hxw).2 (by norm_num)) k, ?_⟩
  -- the tail integral is finite for every `q < 1 + ε`
  refine le_tailExpMomentIndex fun q hq ↦ ?_
  have hq' : (q : ℝ) < 1 + ε := by
    have : (q : ℝ≥0∞) < ENNReal.ofReal (1 + ε) := by
      rwa [ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 (by rwa [ENNReal.ofReal_coe_nnreal])
  set p := max (q : ℝ) 1
  have hp1 : 1 ≤ p := le_max_right _ _
  have hpε : p < 1 + ε := max_lt hq' (by linarith)
  simp only [tailExpIntegral]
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
        exact hinner.trans (by gcongr; exact (hx n).1.1.le)
    _ = ENNReal.ofReal (rexp (-(1 + ε - p) * w (x n))) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
          ← exp_add, ← exp_add]
        ring_nf

/-- **A law with a density separates the two indices of a scale with sharp rises.** Let `w` be
nondecreasing and nonnegative on `(0, ∞)` and dominate the logarithm. If `w` has sharp rises,
there is a probability law with a density, carried by `(0, ∞)`, with all moments finite and
unbounded support, whose exponential-moment index is `1` and whose tail index is greater than
`1`. In the proof the law is a spread law (`expSpreadLaw`): atoms at sharp rises after which the
scale gains at most `1` over a short stretch
(`frequently_lintegral_exp_lt_and_exists_le_add_one`, `exists_atoms_tailExpMomentIndex_ge`), each
spread over an interval within that stretch of width at most `exp (−ε · w (x n))`, which keeps
the tail index above `1` (`min_le_tailExpMomentIndex_expSpreadLaw`). The statement asserts that
such a law exists, not its form. -/
theorem exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises
    (hmono : MonotoneOn w (Ioi 0)) (hpos : ∀ u, 0 < u → 0 ≤ w u)
    (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) (h : ¬HasNoSharpRises w) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ ≪ volume ∧ (∀ᵐ x ∂ρ, 0 < x) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) ∧ (∀ K, ρ (Ioi K) ≠ 0) ∧
      expMomentIndex ρ w = 1 ∧ 1 < tailExpMomentIndex ρ w := by
  obtain ⟨ε₀, hε₀, hfreq₀⟩ := not_hasNoSharpRises_iff.1 h
  -- a sharp rise for `ε₀` is one for `ε = min ε₀ 1`
  obtain ⟨ε, hε, hε1, hεε₀⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε₀ :=
    ⟨min ε₀ 1, lt_min hε₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  have hfreq : ∃ᶠ x in atTop, ∫⁻ u in Ioo 0 x, ENNReal.ofReal (rexp (w u))
      < ENNReal.ofReal (rexp ((1 - ε) * w x)) :=
    (hfreq₀.and_eventually (eventually_gt_atTop 0)).mono fun x hx ↦ hx.1.trans_le
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith) (hpos x hx.2))))
  -- atoms at sharp rises, each followed by a stretch of width `δ' n` over which `w` gains `≤ 1`
  obtain ⟨x, hgain, hxw, hx1, -, htail⟩ := exists_atoms_tailExpMomentIndex_ge hmono hpos hw hε
    (frequently_lintegral_exp_lt_and_exists_le_add_one hmono hε1 hfreq)
  choose δ' hδ'0 hδ' using hgain
  have hx0 (n : ℕ) : 0 < x n := (by positivity : (0 : ℝ) < n + 1).trans_le (hx1 n)
  -- the widths: within that stretch, and at most `exp (−ε · w (x n))`
  obtain ⟨δ, hδ0, hδδ', hδexp⟩ : ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ (∀ n, δ n ≤ δ' n) ∧
      ∀ n, δ n ≤ rexp (-ε * w (x n)) :=
    ⟨fun n ↦ min (δ' n) (rexp (-ε * w (x n))), fun n ↦ lt_min (hδ'0 n) (exp_pos _),
      fun n ↦ min_le_left _ _, fun n ↦ min_le_right _ _⟩
  have hratio := eventually_le_one_add_mul_of_le_add (δ := δ) hxw (G := 1)
    (.of_forall fun n ↦ (hmono (mem_Ioi.2 (by linarith [hx0 n, hδ0 n]))
      (mem_Ioi.2 (by linarith [hx0 n, hδ'0 n])) (add_le_add le_rfl (hδδ' n))).trans (hδ' n))
  have := isProbabilityMeasure_expSpreadLaw hxw hδ0
  refine ⟨expSpreadLaw w x δ, this, expSpreadLaw_absolutelyContinuous, ae_expSpreadLaw_pos hx0,
    integrable_pow_of_integrable_exp_mul_of_tendsto_div_log hw
      ((ae_expSpreadLaw_pos hx0).mono fun _ h ↦ h.le) (half_pos one_pos)
      ((integrable_exp_expSpreadLaw_iff hxw hx0 hδ0 hmono hratio).2 (by norm_num)),
    expSpreadLaw_Ioi_ne_zero hxw hδ0 hx1,
    expMomentIndex_expSpreadLaw hxw hx0 hδ0 hmono hratio, ?_⟩
  -- the tail index is at least `min (p̂, 1 + ε)`, and the tail index `p̂` of the atoms is `≥ 1 + ε`
  refine lt_of_lt_of_le ?_ (min_le_tailExpMomentIndex_expSpreadLaw hxw hx0 hmono hpos hratio
    (c := ε) (eventually_le_exp_of_eventually_le_mul_exp hxw (A := 1)
      (.of_forall fun n ↦ (hδexp n).trans_eq (one_mul _).symm)))
  rw [ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one, min_eq_right htail]
  exact ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.ofReal_pos.2 hε).ne'

/-- **The two indices agree for every law exactly when the scale has no sharp rises.** For a
scale that is nondecreasing and nonnegative on `(0, ∞)` and dominates the logarithm,
`tailExpMomentIndex ρ w = expMomentIndex ρ w` for every probability law `ρ` on the nonnegative
reals with all moments finite and unbounded support, `ρ (K, ∞) ≠ 0` for every `K`, if and only if
`w` satisfies Gulisashvili's condition. These are the laws of the conjecture: an asset price at
the maturity that is nonnegative, has all moments and makes every call worth something. Under the
condition the indices agree without the moments and without the support
(`tailExpMomentIndex_le_expMomentIndex`, `expMomentIndex_le_tailExpMomentIndex`); the statement
keeps both so that the law which separates the indices of a scale with sharp rises
(`exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises`) is of the class the
equivalence is about. -/
theorem forall_tailExpMomentIndex_eq_expMomentIndex_iff (hmono : MonotoneOn w (Ioi 0))
    (hpos : ∀ u, 0 < u → 0 ≤ w u) (hw : Tendsto (fun x ↦ w x / Real.log x) atTop atTop) :
    (∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → (∀ᵐ x ∂ρ, 0 ≤ x) →
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) → (∀ K, ρ (Ioi K) ≠ 0) →
      tailExpMomentIndex ρ w = expMomentIndex ρ w) ↔ HasNoSharpRises w := by
  refine ⟨fun h ↦ ?_,
    fun h ρ _ hρ _ _ ↦ le_antisymm ?_ (expMomentIndex_le_tailExpMomentIndex hmono hw)⟩
  · by_contra hns
    obtain ⟨ρ, hρ, -, hρ0, hmom, hsupp, hidx, htail⟩ :=
      exists_expMomentIndex_lt_tailExpMomentIndex_of_not_hasNoSharpRises hmono hpos hw hns
    exact htail.ne' ((h ρ hρ (hρ0.mono fun _ h ↦ h.le) hmom hsupp).trans hidx)
  · exact tailExpMomentIndex_le_expMomentIndex hmono hw hρ h

end MathFinLib
