/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Path
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Parametric

/-!
# Holomorphic integrals and radial transport

A parametric integral `w ↦ ∫ f w s ∂μ` is complex differentiable at `z` when the integrands
are eventually measurable, eventually bounded almost everywhere by one integrable function,
and, for almost every `s`, complex differentiable at each point of a fixed neighbourhood of
`z`. The null set in the bound may depend on `w`. Passing through a countable dense subset
makes the almost-everywhere majorant simultaneous on a disk. Cauchy's estimate there supplies a
common derivative bound on the smaller disk. As an application, `travel ρ T V` is complex
differentiable on an open radial set where `V` is complex differentiable and satisfies a
weighted bound.

## Main results

* `hol_int`: complex differentiability of a parametric integral under a local integrable
  majorant whose null set may depend on the parameter.
* `travel_smooth`: on an open radial set `E`, if `Smooth E V` and `Bounded E M V` then
  `Smooth E (travel ρ T V)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

holomorphic parametric integral, dominated differentiation, Cauchy estimate, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory Metric
open scoped Topology
noncomputable section

/-- Holomorphy under a local integrable majorant, even when the null
set in the estimate depends on the parameter. -/
theorem hol_int {μ : Measure ℝ} {f : ℂ → ℝ → ℂ} {z : ℂ} {g : ℝ → ℝ}
    (hi : Integrable g μ)
    (hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (f w) μ)
    (hb : ∀ᶠ w in 𝓝 z, ∀ᵐ s ∂μ, ‖f w s‖ ≤ g s)
    (ha : ∃ E ∈ 𝓝 z, ∀ᵐ s ∂μ, ∀ w ∈ E, DifferentiableAt ℂ (fun y => f y s) w) :
    DifferentiableAt ℂ (fun w => ∫ s, f w s ∂μ) z := by
  classical
  obtain ⟨E,hE,ha⟩ := ha
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hE (hm.and hb))
  have hd : ∀ᵐ s ∂μ, ∀ w ∈ ball z r, DifferentiableAt ℂ (fun y => f y s) w :=
    ha.mono fun s hs w hw => hs w (hsub hw).1
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hcount : ∀ᵐ s ∂μ, ∀ w ∈ S ∩ ball z r, ‖f w s‖ ≤ g s :=
    (ae_ball_iff (hS.mono (inter_subset_left (t := ball z r)))).mpr
      fun w hw => (hsub hw.2).2.2
  have hb' : ∀ᵐ s ∂μ, ∀ w ∈ ball z r, ‖f w s‖ ≤ g s := by
    filter_upwards [hcount,hd] with s hs hd' w hw
    by_contra! hbad
    have hnear : ∀ᶠ y in 𝓝 w, y ∈ ball z r ∧ g s < ‖f y s‖ :=
      (eventually_mem_set.mpr (isOpen_ball.mem_nhds hw)).and
        ((hd' w hw).continuousAt.norm.eventually (lt_mem_nhds hbad))
    obtain ⟨y,hy,hy',hgt⟩ :=
      ((mem_closure_iff_frequently.mp (hDense w)).and_eventually hnear).exists
    exact hgt.not_ge (hs y ⟨hy,hy'⟩)
  let D := fun (w : ℂ) (s : ℝ) => deriv (fun y => f y s) w
  have hhalf := half_pos hr
  have hdiff : ∀ᵐ s ∂μ, ∀ w ∈ ball z (r/2), HasDerivAt (fun y => f y s) (D w s) w :=
    hd.mono fun s hs w hw =>
      (hs w (ball_subset_ball (half_le_self hr.le) hw)).hasDerivAt
  have hbound : ∀ᵐ s ∂μ, ∀ w ∈ ball z (r/2), ‖D w s‖ ≤ g s / (r/2) := by
    filter_upwards [hd,hb'] with s hs hbs w hw
    have hcl : closedBall w (r/2) ⊆ ball z r :=
      closedBall_subset_ball' ((add_lt_add_right (mem_ball.mp hw) (r/2)).trans_eq (add_halves r))
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hhalf
    · apply DifferentiableOn.diffContOnCl
      intro y hy
      exact (hs y (hcl (closure_ball_subset_closedBall hy))).differentiableWithinAt
    · exact fun y hy => hbs y (hcl (sphere_subset_closedBall hy))
  have hmeasD : AEStronglyMeasurable (D z) μ := by
    let q := fun (w : ℂ) (s : ℝ) => if w ∈ ball z r then (f w s - f z s) / (w-z) else 0
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := q) ?_ ?_
    · intro w
      by_cases hw : w ∈ ball z r
      · simp only [q,ite_eq_left hw]
        exact (((hsub hw).2.1.sub hm.self_of_nhds).aemeasurable.div_const _).aestronglyMeasurable
      · simp only [q,ite_eq_right hw]
        exact aestronglyMeasurable_const
    · filter_upwards [hdiff] with s hs
      apply (hasDerivAt_iff_tendsto_slope.mp (hs z (mem_ball_self hhalf))).congr'
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z hr)] with w hw
      simp only [q,ite_eq_left hw,slope_def_field]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := D)
    (ball_mem_nhds z hhalf) hm (hi.mono' hm.self_of_nhds hb.self_of_nhds)
    hmeasD hbound (hi.div_const _) hdiff).2.differentiableAt

theorem travel_smooth {ρ T M : ℝ} {V : ℂ → ℂ} {E : Set ℂ} (ho : IsOpen E)
    (he : Radial E) (hc : Smooth E V) (hb : Bounded E M V) :
    Smooth E (travel ρ T V) := by
  intro z hz
  let F := fun (w : ℂ) (s : ℝ) =>
    Complex.exp (-(ρ:ℂ) * ((T:ℂ) + (s:ℂ)*w)) * V ((s:ℂ)*w)
  let C := Real.exp (‖(ρ:ℂ)‖ * (‖(T:ℂ)‖ + (‖z‖+1))) * |M|
  have hseg {w : ℂ} (hw : w ∈ E) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
      (s:ℂ)*w ∈ E := he.seg hw s (Ioo_subset_Ioc_self hs)
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ E := eventually_mem_set.mpr (ho.mem_nhds hz)
  have hV : ContinuousOn V E := fun w hw => (hc hw).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun _ => C) (Ioo (0:ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hI : DifferentiableAt ℂ (fun w => ∫ s in Ioo (0:ℝ) 1, F w s) z := by
    refine hol_int (f := F) hi ?_ ?_ ?_
    · filter_upwards [hmem] with w hw
      have hm : ContinuousOn (F w) (Ioo (0:ℝ) 1) := by
        refine ContinuousOn.mul (by fun_prop) ?_
        exact hV.comp (f := fun s : ℝ => (s:ℂ)*w) (by fun_prop)
          (fun _ hs => hseg hw hs)
      exact hm.aestronglyMeasurable measurableSet_Ioo
    · have hn : ∀ᶠ w in 𝓝 z, ‖w‖ < ‖z‖ + 1 :=
        (continuous_norm.tendsto z).eventually (gt_mem_nhds (by linarith))
      filter_upwards [hmem,hn] with w hw hw'
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hv : ‖V ((s:ℂ)*w)‖ ≤ |M| :=
        (hb (hseg hw hs)).trans ((mul_le_mul_of_nonneg_right (le_abs_self M)
          (shape_pos (norm_nonneg _)).le).trans
          (mul_le_of_le_one_right (abs_nonneg M) (shape_le (norm_nonneg _))))
      have hsw : ‖(s:ℂ) * w‖ ≤ ‖z‖+1 := by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans hw'.le
      unfold F C
      rw [norm_mul]
      refine mul_le_mul ?_ hv (norm_nonneg _) (Real.exp_pos _).le
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add le_rfl hsw)) (norm_nonneg _)
    · refine ⟨E,ho.mem_nhds hz,?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs w hw
      unfold F
      refine DifferentiableAt.mul (by fun_prop) ?_
      exact (hc (hseg hw hs)).comp (f := fun y => (s:ℂ)*y) w (by fun_prop)
  exact (differentiableAt_id.mul hI)

end
end MathFin.BlackScholes.AmericanPut.Hyper.Wall
