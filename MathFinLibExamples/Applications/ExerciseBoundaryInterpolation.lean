/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Bounding an American put's exercise boundary from one computed point

A desk has computed, by some numerical method, the stock price `b` at which the holder of a one-year
American put should exercise today. The strike is `100`, the rate `5%`, the dividend yield `2%`
and the volatility `30%`. What does that single number say about the exercise level at other
times to expiry?

The boundary `B(τ)`, as a function of time to expiry `τ`, tends to the strike as `τ → 0` and is
strictly convex. So it lies strictly below the straight line from `(0, K)` to `(T, B(T))`
(`boundary_lt_chord`). At the data this gives `B(1/4) < 100 − (100 − b)/4` and
`B(1/2) < (100 + b)/2`, and, read backwards from year two, `B(2) > 2b − 100`; monotonicity adds
`B(2) < b` (`levels_from_oneYear`).

## Scope

The parameters are illustrative and `b = B(1)` is not computed here: the bounds hold for whatever
its exact value is. The boundary is the one defined from the value over stopping times of the
completed Brownian filtration.

## What the library supplies

* `brownianUsualStockBoundary_strictConvexOn` and `brownianUsualStockBoundary_strictAntiOn`:
  the shape of the boundary.
* `tendsto_brownianUsualExerciseBoundary_expiry`: its limit at expiry.

## References

* [R. Martin, *Log-convexity of the exercise boundary of an American put
  option*][MartinAmericanPutConvexity]

## Tags

American put, exercise boundary, interpolation bound, convexity, time to expiry, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.ExerciseBoundaryInterpolation

open Filter Set MathFinLib.BlackScholes.AmericanPut.Stopping
open scoped Topology

/-- **The chord from expiry.** For `0 < τ < T` the exercise boundary lies strictly below the
straight line joining the strike at expiry to the boundary at `T`. -/
theorem boundary_lt_chord {K r q σ τ T : ℝ} (hK : 0 < K) (hr : 0 < r) (hq : 0 ≤ q)
    (hqr : q ≤ r) (hσ : 0 < σ) (hτ : 0 < τ) (hτT : τ < T) :
    brownianUsualExerciseBoundary K r q σ τ.toNNReal
      < K - τ / T * (K - brownianUsualExerciseBoundary K r q σ T.toNNReal) := by
  set f : ℝ → ℝ := fun s ↦ brownianUsualExerciseBoundary K r q σ s.toNNReal
  change f τ < K - τ / T * (K - f T)
  have hT : 0 < T := hτ.trans hτT
  have hconv : StrictConvexOn ℝ (Ioi 0) f :=
    brownianUsualStockBoundary_strictConvexOn hK hr hq hqr hσ
  have weak : ∀ s, 0 < s → s < T → f s ≤ K - s / T * (K - f T) := by
    intro s hs hsT
    have hlim : Tendsto (fun ε ↦ (T - s) / (T - ε) * f ε + (s - ε) / (T - ε) * f T) (𝓝[>] 0)
        (𝓝 ((T - s) / (T - 0) * K + (s - 0) / (T - 0) * f T)) := by
      have hε : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hden := (tendsto_const_nhds (x := T)).sub hε
      have hT0 : T - 0 ≠ 0 := by simpa using hT.ne'
      exact ((tendsto_const_nhds.div hden hT0).mul
        (tendsto_brownianUsualExerciseBoundary_expiry hK hr hq hqr hσ)).add
        (((tendsto_const_nhds.sub hε).div hden hT0).mul tendsto_const_nhds)
    have hval : (T - s) / (T - 0) * K + (s - 0) / (T - 0) * f T = K - s / T * (K - f T) := by
      field_simp
      ring
    rw [← hval]
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with ε hε
    have hd : 0 < T - ε := by linarith [hε.2]
    have h := hconv.convexOn.2 (show ε ∈ Ioi 0 from hε.1) (show T ∈ Ioi 0 from hT)
      (div_nonneg (show 0 ≤ T - s by linarith) hd.le)
      (div_nonneg (show 0 ≤ s - ε by linarith [hε.2]) hd.le)
      (show (T - s) / (T - ε) + (s - ε) / (T - ε) = 1 by field_simp; ring)
    have hs' : (T - s) / (T - ε) * ε + (s - ε) / (T - ε) * T = s := by
      field_simp
      ring
    simpa only [smul_eq_mul, hs'] using h
  have hd : 0 < T - τ / 2 := by linarith
  have hd₂ : T * 2 - τ ≠ 0 := by linarith
  have h := hconv.2 (show τ / 2 ∈ Ioi 0 by exact half_pos hτ) (show T ∈ Ioi 0 from hT)
    (show τ / 2 ≠ T by intro h; linarith)
    (div_pos (show 0 < T - τ by linarith) hd) (div_pos (half_pos hτ) hd)
    (show (T - τ) / (T - τ / 2) + (τ / 2) / (T - τ / 2) = 1 by field_simp; ring)
  have hs' : (T - τ) / (T - τ / 2) * (τ / 2) + (τ / 2) / (T - τ / 2) * T = τ := by
    field_simp
    ring
  simp only [smul_eq_mul, hs'] at h
  refine h.trans_le ?_
  have ha : 0 ≤ (T - τ) / (T - τ / 2) := div_nonneg (by linarith) hd.le
  have hw := weak (τ / 2) (by positivity) (by linarith)
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hw ha) _).trans_eq ?_
  field_simp
  ring

/-- The exercise level of the sample put at time `τ` to expiry. -/
noncomputable def level (τ : ℝ) : ℝ :=
  brownianUsualExerciseBoundary 100 0.05 0.02 0.3 τ.toNNReal

/-- **What the one-year level says about the others.** -/
theorem levels_from_oneYear :
    level (1 / 4) < 100 - (100 - level 1) / 4 ∧
      level (1 / 2) < (100 + level 1) / 2 ∧
      2 * level 1 - 100 < level 2 ∧ level 2 < level 1 := by
  have chord (τ T : ℝ) (hτ : 0 < τ) (hτT : τ < T) :
      level τ < 100 - τ / T * (100 - level T) :=
    boundary_lt_chord (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hτ hτT
  have hanti : level 2 < level 1 :=
    brownianUsualStockBoundary_strictAntiOn (K := 100) (r := 0.05) (q := 0.02) (σ := 0.3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, hanti⟩
  · linarith [chord (1 / 4) 1 (by norm_num) (by norm_num)]
  · linarith [chord (1 / 2) 1 (by norm_num) (by norm_num)]
  · linarith [chord 1 2 (by norm_num) (by norm_num)]

end MathFinLib.Examples.ExerciseBoundaryInterpolation
