/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Analytic dependence of a parametric integral over `(0, ∞)`

If `F w t` is analytic in `w` on a neighborhood `U` of `z` for each `t > 0`, each `F w` is
measurable, and one integrable function `b` on `(0, ∞)` bounds `‖F w t‖` for all `w ∈ U`,
then `w ↦ ∫ t in (0, ∞), F w t` is complex analytic at `z`.

## Main results

* `analytic_integral_local`: analyticity at `z` of the parametric integral under a common
  integrable majorant on a neighborhood of `z`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

parametric integral, holomorphy, dominated convergence, Cauchy estimate, MSC 44A10
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper

open Filter MeasureTheory Metric Set
open scoped Topology

/-- If `F w t` is analytic in `w ∈ U` for each `t > 0`, each `F w` is measurable, and an
integrable `b` on `(0, ∞)` bounds `‖F w t‖` for `w ∈ U`, then
`w ↦ ∫ t in (0, ∞), F w t` is analytic at `z`. The Cauchy estimate on smaller discs supplies
the derivative majorant, and measurability of the derivative follows from difference quotients. -/
theorem analytic_integral_local {U : Set ℂ} {F : ℂ → ℝ → ℂ} {z : ℂ} {b : ℝ → ℝ}
    (hU : U ∈ 𝓝 z)
    (ha : ∀ t : ℝ, 0 < t → AnalyticOnNhd ℂ (fun w => F w t) U)
    (hm : ∀ w ∈ U, Measurable (F w))
    (hb : IntegrableOn b (Set.Ioi 0))
    (hd : ∀ w ∈ U, ∀ t : ℝ, 0 < t → ‖F w t‖ ≤ b t) :
    AnalyticAt ℂ (fun w => ∫ t in Set.Ioi 0, F w t) z := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have ht : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hb' : Integrable b μ := hb
  let D := fun (w : ℂ) (t : ℝ) => deriv (fun v => F v t) w
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hhalf := half_pos hr
  have hsmall : ball z (r/2) ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans hsub
  have hdiff : ∀ᵐ t ∂μ, ∀ w ∈ ball z (r/2), HasDerivAt (fun v => F v t) (D w t) w :=
    ht.mono fun t hp w hw => (ha t hp w (hsmall hw)).differentiableAt.hasDerivAt
  have hbound : ∀ᵐ t ∂μ, ∀ w ∈ ball z (r/2), ‖D w t‖ ≤ b t / (r/2) := by
    filter_upwards [ht] with t hp w hw
    have hcl : closedBall w (r/2) ⊆ U := by
      refine (closedBall_subset_ball' ?_).trans hsub
      exact (add_lt_add_right (mem_ball.mp hw) (r/2)).trans_eq (add_halves r)
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf
    · exact ((ha t hp).differentiableOn.mono
        (closure_ball_subset_closedBall.trans hcl)).diffContOnCl
    · exact fun y hy => hd y (hcl (sphere_subset_closedBall hy)) t hp
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [ball_mem_nhds z hhalf] with w hw
  have hwU := hsmall hw
  have hwN := isOpen_ball.mem_nhds hw
  have hnear : U ∈ 𝓝 w := mem_of_superset hwN hsmall
  have hmeas : ∀ᶠ v in 𝓝 w, AEStronglyMeasurable (F v) μ :=
    (eventually_mem_set.mpr hnear).mono fun v hv => (hm v hv).aestronglyMeasurable
  have hint : Integrable (F w) μ := hb'.mono' (hm w hwU).aestronglyMeasurable
    (ht.mono fun t hp => hd w hwU t hp)
  have hmeasD : AEStronglyMeasurable (D w) μ := by
    let q := fun (v : ℂ) (t : ℝ) => if v ∈ U then (F v t - F w t) / (v - w) else 0
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] w) (f := q) ?_ ?_
    · intro v
      by_cases hv : v ∈ U
      · simp only [q, ite_eq_left hv]
        exact (((hm v hv).sub (hm w hwU)).div_const _).aestronglyMeasurable
      · simp only [q, ite_eq_right hv]
        exact aestronglyMeasurable_const
    · filter_upwards [hdiff] with t ht'
      apply (hasDerivAt_iff_tendsto_slope.mp (ht' w hw)).congr'
      filter_upwards [nhdsWithin_le_nhds hnear] with v hv
      simp only [q, ite_eq_left hv, slope_def_field]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := D) hwN hmeas hint hmeasD hbound (hb'.div_const _) hdiff).2.differentiableAt

end MathFinLib.BlackScholes.AmericanPut.Hyper
