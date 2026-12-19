/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Solve
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Hol
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Velocity
public import MathFinLib.Probability.Analysis.HalfPlane
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.ConvolutionBase

/-! # Recovering the wall by horizontal integration of its normalized velocity

Let `U` be complex differentiable on the open right half-plane, with `Bounded M U` there, and
equal on the positive reals to the normalized velocity `D.actual T`. Integrating
`exp (-ρ (z + u)) U (z - T + u)` over `u ∈ (0, ∞)` gives a function `G` that is complex
differentiable on `re z > T`, has vertical traces bounded by `exp (-ρ re z)` times an integrable
decaying function, and equals the wall `F t` at real `t > T`.

## Main results

* `Data.half_plane`: under `D.Model Q`, `T > 0`, `M > 0` and the hypotheses above on `U`, there
  are `G` and `g` with `HalfPlaneBound G g T D.ρ` and `G t = F t` for real `t > T`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

holomorphic extension, half-plane, exercise boundary, free boundary, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem abs_shape_int : Integrable (fun y : ℝ => shape |y|) := by
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0:ℝ))]
  apply IntegrableOn.union
  · have hi : IntegrableOn shape (Ioi (-0)) := by simpa using shape_int.1
    apply hi.comp_neg_Iio.congr_fun _ measurableSet_Iio
    exact fun x hx => by rw [abs_of_neg (mem_Iio.mp hx)]
  · apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    apply shape_int.1.congr_fun _ measurableSet_Ioi
    exact fun x hx => by rw [abs_of_pos (mem_Ioi.mp hx)]

private theorem abs_shape_decay (A ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, ∀ y : ℝ, R ≤ |y| → A * shape |y| ≤ ε := by
  have ht := tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id
  have hs : Tendsto shape atTop (𝓝 0) :=
    (ht.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp ht)).inv_tendsto_atTop
  have hh : Tendsto (fun x => A * shape x) atTop (𝓝 0) := by simpa using hs.const_mul A
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hh.eventually (gt_mem_nhds he))
  exact ⟨R, fun y hy => (hR |y| hy).le⟩

private def horizontal (ρ T : ℝ) (U : ℂ → ℂ) (z : ℂ) (u : ℝ) :=
  Complex.exp (-(ρ:ℂ) * (z + (u:ℂ))) * U (z - (T:ℂ) + (u:ℂ))

variable {ρ T M : ℝ} {U : ℂ → ℂ}

private theorem horizontal_meas (ρ : ℝ) (hu : Smooth {w : ℂ | 0 < w.re} U)
    {z : ℂ} (hz : T < z.re) :
    AEStronglyMeasurable (horizontal ρ T U z) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro u hx
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun x : ℝ => z - (T:ℂ) + (x:ℂ)) u := by fun_prop
  unfold horizontal
  apply ContinuousAt.mul (by fun_prop)
  have hshift : 0 < (z - (T:ℂ) + (u:ℂ)).re := by
    simpa only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] using
      add_pos (sub_pos.mpr hz) hx
  exact (hu hshift).continuousAt.tendsto.comp h1

private theorem horizontal_bound (ρ : ℝ) (hM : 0 < M) (hb : Bounded {w : ℂ | 0 < w.re} M U)
    {z : ℂ} (hz : T < z.re) {u : ℝ} (hx : 0 < u) :
    ‖horizontal ρ T U z u‖ ≤
      (Real.exp (-ρ*z.re) * (M * shape |z.im|)) * Real.exp (-ρ*u) := by
  have him : |z.im| ≤ ‖z - (T:ℂ) + (u:ℂ)‖ := by
    simpa using Complex.abs_im_le_norm (z - (T:ℂ) + (u:ℂ))
  have hshift : 0 < (z - (T:ℂ) + (u:ℂ)).re := by
    simpa only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] using
      add_pos (sub_pos.mpr hz) hx
  have hv := (hb hshift).trans
    (mul_le_mul_of_nonneg_left (shape_anti (abs_nonneg _) him) hM.le)
  rw [horizontal, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, neg_zero, zero_mul, sub_zero, mul_add, Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

private theorem horizontal_majorant (hρ : 0 < ρ) (ht : 0 < T) (hM : 0 < M)
    (hb : Bounded {w : ℂ | 0 < w.re} M U) {z : ℂ} (hz : T < z.re) :
    ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      ‖horizontal ρ T U z u‖ ≤ M * Real.exp (-ρ*u) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hx
  apply (horizontal_bound ρ hM hb hz hx).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hr : Real.exp (-ρ * z.re) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (ht.trans hz).le)
  have hs := shape_pos (abs_nonneg z.im)
  simpa only [mul_one, one_mul] using
    mul_le_mul hr (mul_le_mul_of_nonneg_left (shape_le (abs_nonneg z.im)) hM.le)
      (mul_pos hM hs).le zero_le_one

private theorem horizontal_hol (hρ : 0 < ρ) (ht : 0 < T) (hM : 0 < M)
    (hu : Smooth {w : ℂ | 0 < w.re} U) (hb : Bounded {w : ℂ | 0 < w.re} M U)
    {z : ℂ} (hz : T < z.re) :
    DifferentiableAt ℂ (fun w => ∫ u in Ioi 0, horizontal ρ T U w u) z := by
  have hn : {w : ℂ | T < w.re} ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)
  apply hol_int (f := horizontal ρ T U)
    (Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) 0) M)
  · filter_upwards [hn] with w hw
    exact horizontal_meas ρ hu hw
  · filter_upwards [hn] with w hw
    exact horizontal_majorant hρ ht hM hb hw
  · refine ⟨_, hn, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hx
    intro w hw
    unfold horizontal
    apply DifferentiableAt.mul (by fun_prop)
    have hshift : 0 < (w - (T:ℂ) + (u:ℂ)).re := by
      simpa only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] using
        add_pos (sub_pos.mpr hw) hx
    exact (hu hshift).comp w (f := fun y => y - (T:ℂ) + (u:ℂ)) (by fun_prop)

private theorem horizontal_line (hρ : 0 < ρ) (hM : 0 < M)
    (hb : Bounded {w : ℂ | 0 < w.re} M U) {x : ℝ} (hx : T < x) (y : ℝ) :
    ‖lineTrace (fun z => ∫ u in Ioi 0, horizontal ρ T U z u) x y‖ ≤
      Real.exp (-ρ*x) * (M/ρ * shape |y|) := by
  let z : ℂ := (x:ℂ) + (y:ℂ)*Complex.I
  have hr : z.re = x := by simp [z]
  have hi : z.im = y := by simp [z]
  have hz : T < z.re := by rwa [hr]
  have he := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) 0
  have h := Integrable.const_mul he (Real.exp (-ρ*z.re) * (M * shape |z.im|))
  change ‖∫ u in Ioi 0, horizontal ρ T U z u‖ ≤ _
  apply (norm_integral_le_of_norm_le h ?_).trans_eq
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hρ), mul_zero,
      Real.exp_zero, hr, hi]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact horizontal_bound ρ hM hb hz hu

variable {D : Data} {Q : ℂ → ℂ}

private theorem horizontal_deriv (hm : D.Model Q) (ht : 0 < T)
    (he : ∀ t : ℝ, 0 < t → U t = D.actual T t)
    {t u : ℝ} (hx : T < t) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => -(D.F (t+v) : ℂ)) (horizontal D.ρ T U t u) u := by
  have hF := D.velocity hm.exterior hm.lip (add_pos (ht.trans hx) hu)
  have hd := (hF.comp u ((hasDerivAt_id' u).const_add t)).ofReal_comp.neg
  have hh : U ((t:ℂ) - (T:ℂ) + (u:ℂ)) = (D.V (t+u) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, he _ (add_pos (sub_pos.mpr hx) hu),
      Data.actual, Complex.ofReal_re, show T + (t - T + u) = t + u by ring]
  rw [horizontal, hh]
  simpa only [Data.V, Function.comp_apply, mul_one, neg_mul, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_exp, neg_neg] using! hd

/-- Horizontal integration of a bounded holomorphic extension of normalized velocity
recovers the real wall and gives a holomorphic tail with integrable vertical traces. -/
theorem Data.half_plane {D : Data} {Q : ℂ → ℂ} (hm : D.Model Q) {T M : ℝ}
    (ht : 0 < T) (hM : 0 < M) {U : ℂ → ℂ}
    (hu : Smooth {w : ℂ | 0 < w.re} U) (hb : Bounded {w : ℂ | 0 < w.re} M U)
    (he : ∀ t : ℝ, 0 < t → U t = D.actual T t) :
    ∃ G g, HalfPlaneBound G g T D.ρ ∧ ∀ t : ℝ, T < t → G t = (D.F t : ℂ) := by
  refine ⟨fun z => ∫ u in Ioi 0, horizontal D.ρ T U z u, fun y => M/D.ρ * shape |y|,
    ⟨fun _ hz => horizontal_hol D.ρpos ht hM hu hb hz, abs_shape_int.const_mul _,
      abs_shape_decay _, fun _ hx => horizontal_line D.ρpos hM hb hx⟩, ?_⟩
  intro t hx
  have hz : T < (t:ℂ).re := hx
  have hi : IntegrableOn (horizontal D.ρ T U t) (Ioi 0) := by
    apply Integrable.mono' (Integrable.const_mul
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr D.ρpos) 0) M)
    · exact horizontal_meas D.ρ hu hz
    · exact horizontal_majorant D.ρpos ht hM hb hz
  have hc : ContinuousAt (fun u : ℝ => -(D.F (t+u) : ℂ)) 0 := by
    have hF := D.cont (show 0 < t + 0 by simpa using ht.trans hx)
    exact (Complex.continuous_ofReal.continuousAt.comp
      (hF.comp (continuousAt_const.add (continuousAt_id' _)))).neg
  have hf : Tendsto (fun u : ℝ => -(D.F (t+u) : ℂ)) atTop (𝓝 0) := by
    have h := D.vanish.comp (tendsto_atTop_add_const_left atTop t tendsto_id)
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h).neg
  exact (integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun _ h => horizontal_deriv hm ht he hx h) hi hf).trans (by simp)

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
