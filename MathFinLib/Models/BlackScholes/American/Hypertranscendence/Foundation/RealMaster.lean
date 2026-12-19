/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Foundation.TraceLaw
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Extending the real transform identity to the left half-plane

`principalRate k h z = -speed k h + √(speed k h ^ 2 - z)` is analytic on `re z < 0`. If `source`
is entire and the master transform identity holds at every negative real `z`, then it holds on
the whole half-plane `re z < 0`, so `MasterIdentity k h source` holds. The negative reals
accumulate at `-1` inside the half-plane, and both sides are analytic there because the
degree-zero remainder transform is.

## Main results

* `principalRate_analytic_left`: `principalRate k h` is analytic at each `z` with `re z < 0`.
* `masterIdentity_of_real`: for `k > 0`, `h ≥ 0` and entire `source`, the identity on negative
  reals implies `MasterIdentity k h source`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, exercise boundary, Laplace transform, identity theorem, analytic continuation,
MSC 35R35, MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Filter Set
open scoped Topology

variable {k h : ℝ} {source : ℂ → ℂ}

theorem principalRate_analytic_left {z : ℂ} (hz : z.re < 0) :
    AnalyticAt ℂ (principalRate k h) z := by
  have hslit : (speed k h : ℂ)^2 - z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sub_pos.mpr (hz.trans_le (sq_nonneg _))
  have hs : AnalyticAt ℂ (fun w : ℂ => (speed k h : ℂ)^2 - w) z :=
    analyticAt_const.sub analyticAt_id
  exact analyticAt_const.add (hs.cpow analyticAt_const hslit)

theorem masterIdentity_of_real (hk : 0 < k) (hh : 0 ≤ h)
    (hsrc : AnalyticOnNhd ℂ source univ)
    (hreal : ∀ z : ℝ, z < 0 →
      rateTransform 0 (fun t => qKernel (negativeRootMagnitude k h) (principalRate k h z) (logGap
        k h t)) z =
        source (principalRate k h z) / z) :
    MasterIdentity k h source := by
  let U := {z : ℂ | z.re < 0}
  let F := fun z : ℂ =>
    rateTransform 0 (fun t => qKernel (negativeRootMagnitude k h) (principalRate k h z) (logGap k
      h t)) z
  let G := fun z : ℂ => source (principalRate k h z) / z
  have hU : IsPreconnected U :=
    (convex_halfSpace_lt Complex.reLm.isLinear 0).isPreconnected
  have hF : AnalyticOnNhd ℂ F U := by
    intro z hz
    have hlt : z.re < ((0+1 : ℕ) : ℝ) * speed k h ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add, one_mul] using
        (show z.re < 0 from hz).trans_le (sq_nonneg (speed k h))
    have hrem := logGapRemainder_analyticOnNhd hk hh (negativeRootMagnitude k h) 0 (x := id)
      analyticAt_id (principalRate_analytic_left (k := k) (h := h) hz) hlt
    simpa [F, remainderTransform, qRem] using hrem
  have hG : AnalyticOnNhd ℂ G U := by
    intro z hz
    have hn : z ≠ 0 := by
      intro he
      change z.re < 0 at hz
      simp [he] at hz
    exact ((hsrc _ (mem_univ _)).comp
      (principalRate_analytic_left (k := k) (h := h) hz)).div analyticAt_id hn
  have hmem : ((-1 : ℝ) : ℂ) ∈ U := by simp [U]
  have ht : Tendsto Complex.ofReal (𝓝[≠] (-1 : ℝ)) (𝓝[≠] ((-1 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => hx (Complex.ofReal_injective he)
  have heq : EqOn F G U := by
    apply hF.eqOn_of_preconnected_of_frequently_eq hG hU hmem
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show (-1 : ℝ) < 0 by norm_num))] with x hx
    exact hreal x hx
  exact ⟨hsrc, fun _ hz => heq hz⟩

end MathFinLib.BlackScholes.AmericanPut.Hyper
