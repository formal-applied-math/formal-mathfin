/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.TailData

/-!
# The quotient equation for the late-maturity comparison

The normalized difference of prices satisfies a parabolic quotient equation.
Its positive factor is the profile of the comparison price.

## Main results

* `normalizedDifference_equation`

## References

* [R. Martin, Lean development][MartinAmericanPutLeanFollowups], `Geometry/TailGauge.lean`.

## Tags

American put, exercise boundary, late maturity, convexity, MSC 35R35, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry

open Boundary Boundary.Comparison
open scoped ContDiff

variable {k c d : ℝ} {f : ℝ → ℝ}

theorem normalizedDifference_contDiffAt {h : ℝ} {p : ℝ → ℝ → ℝ} {b g : ℝ → ℝ}
    (hp : TailSolution k h p b)
    (hf : ProfileData (k - h - 1 - c) k f)
    (hg : ProfileData (k - h - 1 + 2 - c) h g)
    {x t : ℝ} (ht : 0 < t) (hx : b t < x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ normalizedDifference p f g c d z.1 z.2) (x, t) := by
  have hps := hp.price_contDiffAt ht hx
  have hqs := (price_joint_smooth (d := d) hf hg).contDiffAt (x := (x, t))
  have hfs := hf.smooth
  have hden : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ f (z.1 + c * z.2 - d)) (x, t) := by
    fun_prop
  exact (hps.sub hqs).div hden (hf.pos _).ne'

/-- Continuity extends to the initial payoff kink. -/
theorem normalizedDifference_continuousOn {h : ℝ} {p : ℝ → ℝ → ℝ} {b g : ℝ → ℝ}
    (hp : TailSolution k h p b)
    (hf : ProfileData (k - h - 1 - c) k f)
    (hg : ProfileData (k - h - 1 + 2 - c) h g) :
    ContinuousOn (fun z : ℝ × ℝ ↦ normalizedDifference p f g c d z.1 z.2)
      {z | 0 ≤ z.2} := by
  have hfs := hf.smooth.continuous
  have hden : Continuous (fun z : ℝ × ℝ ↦ f (z.1 + c * z.2 - d)) := by fun_prop
  exact (hp.price_continuous.sub (price_joint_smooth hf hg).continuous.continuousOn).div
    hden.continuousOn (fun z _ ↦ (hf.pos (z.1 + c * z.2 - d)).ne')

theorem normalizedDifference_equation {h : ℝ} {p : ℝ → ℝ → ℝ} {b g : ℝ → ℝ}
    (hp : TailSolution k h p b)
    (hf : ProfileData (k - h - 1 - c) k f)
    (hg : ProfileData (k - h - 1 + 2 - c) h g)
    {x t : ℝ} (ht : 0 < t) (hx : b t < x) :
    deriv (normalizedDifference p f g c d x) t =
      deriv (deriv (fun y ↦ normalizedDifference p f g c d y t)) x +
        (k - h - 1 + 2 * deriv f (x + c * t - d) / f (x + c * t - d)) *
          deriv (fun y ↦ normalizedDifference p f g c d y t) x := by
  have hps : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ p z.1 z.2) (x, t) :=
    (hp.price_contDiffAt ht hx).of_le (WithTop.coe_le_coe.mpr le_top)
  have hqs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ price f g c d z.1 z.2) (x, t) :=
    ((price_joint_smooth hf hg).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hpx : ContDiffAt ℝ 2 (fun y ↦ p y t) x := by
    simpa only [Function.comp_def] using
      hps.comp (f := fun y : ℝ ↦ (y, t)) x (by fun_prop)
  have hqx : ContDiffAt ℝ 2 (fun y ↦ price f g c d y t) x := by
    simpa only [Function.comp_def] using
      hqs.comp (f := fun y : ℝ ↦ (y, t)) x (by fun_prop)
  have hpt : DifferentiableAt ℝ (p x) t :=
    (hps.comp t (show ContDiffAt ℝ 2 (fun s : ℝ ↦ (x, s)) t by fun_prop)).differentiableAt
      (by norm_num)
  have hqt : DifferentiableAt ℝ (price f g c d x) t :=
    (price_hasDeriv_t hf hg x t).differentiableAt
  apply gauge_equation (u := fun y s ↦ p y s - price f g c d y s) (d := d)
    (x := x) (t := t) hf (hpx.sub hqx) (hpt.sub hqt)
  have h₂ : deriv (deriv (fun y ↦ p y t - price f g c d y t)) x =
      deriv (deriv (fun y ↦ p y t)) x - deriv (deriv (fun y ↦ price f g c d y t)) x := by
    simpa [iteratedDeriv_succ] using iteratedDeriv_fun_sub (n := 2) hpx hqx
  rw [deriv_fun_sub hpt hqt, h₂,
    deriv_fun_sub (hpx.differentiableAt (by norm_num)) (hqx.differentiableAt (by norm_num))]
  have hpeq := hp.equation x t ht hx
  dsimp [dividendSpatialOperator] at hpeq
  have hqeq := price_equation (d := d) rfl hf hg x t
  linarith

theorem normalizedDifference_shifted_equation {h ε : ℝ}
    {p : ℝ → ℝ → ℝ} {b g : ℝ → ℝ}
    (hp : TailSolution k h p b)
    (hf : ProfileData (k - h - 1 - c) k f)
    (hg : ProfileData (k - h - 1 + 2 - c) h g)
    {x t : ℝ} (ht : 0 < t) (hx : b t < x) :
    deriv (fun s ↦ normalizedDifference p f g c d x s - ε) t =
      deriv (deriv (fun y ↦ normalizedDifference p f g c d y t - ε)) x +
        (k - h - 1 + 2 * deriv f (x + c * t - d) / f (x + c * t - d)) *
          deriv (fun y ↦ normalizedDifference p f g c d y t - ε) x := by
  have hs : ContDiffAt ℝ 2
      (fun z : ℝ × ℝ ↦ normalizedDifference p f g c d z.1 z.2) (x, t) :=
    (normalizedDifference_contDiffAt hp hf hg ht hx).of_le (WithTop.coe_le_coe.mpr le_top)
  apply constant_shift_equation (v := normalizedDifference p f g c d) (ε := ε)
    (hs.comp (f := fun y : ℝ ↦ (y, t)) x (by fun_prop))
    ((hs.comp t (show ContDiffAt ℝ 2 (fun s : ℝ ↦ (x, s)) t by fun_prop)).differentiableAt
      (by norm_num))
  exact normalizedDifference_equation hp hf hg ht hx

end MathFinLib.BlackScholes.AmericanPut.Geometry
