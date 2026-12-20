/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Core

/-!
# Uniform bounds for the heat kernel away from its pole

The one-sided heat kernel `ray d u` is jointly continuous at every point `(d, u)` with `d > 0`,
including `u = 0`, and is bounded uniformly in `u` and in `d ≥ a` for each `a > 0`. Two
powers of the inverse time are absorbed in the Gaussian, which leaves a factor `√u` and gives
continuity across the start of the ray.

## Main results

* `Wall.ray_cont`: `(d, u) ↦ ray d u` is continuous at `(d, u)` when `d > 0`.
* `Wall.ray_bound`: for `a > 0` some `C > 0` has `|ray d u| ≤ C` for all `d ≥ a` and all `u`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat kernel, Gaussian bound, continuity, MSC 35K10, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

private theorem ray_small {d : ℝ} (hd : 0 < d) (u : ℝ) :
    ray d u ≤ 32 * Real.sqrt u / (Real.sqrt Real.pi * d^3) := by
  rcases le_or_gt u 0 with hu | hu
  · rw [ray_zero hu]
    positivity
  let v := d^2/(8*u)
  have hv : 0 < v := by unfold v; positivity
  have hsq : v^2 ≤ Real.exp (d^2/(4*u)) := by
    have hm := pow_le_pow_left₀ hv.le
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp v)) 2
    rw [sq (Real.exp v), ← Real.exp_add, show v+v = d^2/(4*u) by unfold v; ring] at hm
    exact hm
  have hs := Real.sqrt_pos_of_pos hu
  have hp := Real.sqrt_pos_of_pos Real.pi_pos
  rw [ray_eq hu,neg_div,Real.exp_neg, ← one_div]
  refine le_trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hv 2) hsq)
    (by positivity)) ?_
  unfold v
  apply le_of_eq
  field_simp
  nlinarith [Real.sq_sqrt hu.le]

theorem ray_cont {d u : ℝ} (hd : 0 < d) :
    ContinuousAt (fun p : ℝ × ℝ => ray p.1 p.2) (d,u) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds hu)] with p hp
    exact ray_zero (le_of_lt hp) _
  · have hlim : Tendsto (fun p : ℝ × ℝ =>
        32 * Real.sqrt p.2 / (Real.sqrt Real.pi * p.1^3)) (𝓝 (d,0)) (𝓝 0) := by
      have hcont : ContinuousAt (fun p : ℝ × ℝ =>
          32 * Real.sqrt p.2 / (Real.sqrt Real.pi * p.1^3)) (d,0) := by
        fun_prop (disch := dsimp; positivity)
      simpa using hcont.tendsto
    have hd' : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,0), 0 < p.1 :=
      continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds hd)
    change Tendsto _ _ (𝓝 (ray d 0))
    rw [ray_zero le_rfl]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hd'.mono fun p hp => ray_nonneg hp.le p.2) (hd'.mono fun p hp => ray_small hp p.2)
  · have hcont : ContinuousAt (fun p : ℝ × ℝ =>
        p.1 / (2 * Real.sqrt Real.pi * (p.2 * Real.sqrt p.2)) *
          Real.exp (-(p.1 ^ 2) / (4 * p.2))) (d,u) := by
      fun_prop (disch := dsimp; positivity)
    apply hcont.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds hu)] with p hp
    exact ray_eq hp _

theorem ray_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, a ≤ d → ∀ u : ℝ, |ray d u| ≤ C := by
  refine ⟨32 / (Real.sqrt Real.pi * a^2),by positivity,?_⟩
  intro d had u
  have hd := ha.trans_le had
  have hp := Real.sqrt_pos_of_pos Real.pi_pos
  rw [abs_of_nonneg (ray_nonneg hd.le _)]
  refine le_trans (b := 32 / (Real.sqrt Real.pi * d^2)) ?_ (by gcongr)
  rcases le_total (Real.sqrt u) d with hs | hs
  · calc
      _ ≤ _ := ray_small hd u
      _ ≤ 32 * d / (Real.sqrt Real.pi * d^3) := by gcongr
      _ = _ := by field_simp
  have hu := Real.sqrt_pos.mp (hd.trans_le hs)
  have hu' : d^2 ≤ u := (pow_le_pow_left₀ hd.le hs 2).trans_eq (Real.sq_sqrt hu.le)
  rw [ray_eq hu]
  have he : Real.exp (-(d^2)/(4*u)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ ≤ d / (2 * Real.sqrt Real.pi * (u * Real.sqrt u)) :=
      mul_le_of_le_one_right (by positivity) he
    _ ≤ Real.sqrt u / (2 * Real.sqrt Real.pi * (u * Real.sqrt u)) := by gcongr
    _ = (1/2) / (Real.sqrt Real.pi * u) := by field_simp
    _ ≤ _ := by gcongr; norm_num

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
