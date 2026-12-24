/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Estimates
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Hol
public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Kernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Holomorphy of the recent and old wall integrals

Motion makes the singularity of the recent integrand integrable at the
endpoint. In the old history, a positive lower bound for the real part of
the complex lag suffices locally.

## Main results

* `recent_smooth`: on an open radial set `E`, if `X` and `U` are complex differentiable on `E`,
  `Motion E c X` with `c > 0`, and `Bounded E M U` with `M > 0`, then `recent X U` is complex
  differentiable on `E`.
* `Data.old_smooth`: for `T > 0`, an open radial set `E` and `X` complex differentiable on `E`,
  `w ↦ D.old T w (X w)` is complex differentiable on `E`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

holomorphic parametric integral, history integral, heat kernel, MSC 35K10, MSC 35R35,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

private theorem local_motion_bound {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d u : ℂ}, 0 < u.re → ‖d‖ ≤ c * min ‖u‖ 1 →
      ‖kernel d u‖ ≤ C / Real.sqrt ‖u‖ := by
  obtain ⟨C,hC,hbound⟩ := kernel_bounds hc
  refine ⟨C*c, mul_pos hC hc, ?_⟩
  intro d u hu hd
  have hp := hu.trans_le (Complex.re_le_norm u)
  have hs : min ‖u‖ 1 ≤ Real.sqrt ‖u‖ := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min hp.le zero_le_one) hp.le).trans (mul_one _).le
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hs hc.le)
  refine (hbound hu hd' hd').1.trans ?_
  have hd'' := hd.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd'' hC.le)
    (amp_pos hp).le).trans ?_
  unfold amp
  exact le_of_eq (by field_simp)

private theorem kernel_meas_pair : Measurable (fun p : ℂ × ℂ => kernel p.1 p.2) := by
  unfold kernel
  fun_prop

theorem recent_smooth {E : Set ℂ} {X U : ℂ → ℂ} {M c : ℝ}
    (ho : IsOpen E) (he : Radial E) (hx : Smooth E X) (hu : Smooth E U)
    (hm : 0 < M) (hc : 0 < c) (hX : Motion E c X) (hU : Bounded E M U) :
    Smooth E (recent X U) := by
  have endpoint_integrable :
      IntegrableOn (fun s : ℝ => (Real.sqrt (1-s))⁻¹) (Ioo 0 1) := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (show -1 < -(1/2:ℝ) by norm_num)).comp_sub_left 1
    rw [sub_self, sub_zero] at hi
    refine (hi.1.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
    intro s hs
    dsimp only
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (sub_nonneg.mpr hs.2.le)]
  intro z hz
  let F := fun (w : ℂ) (s : ℝ) =>
    kernel (hover X w s) (((1-s:ℝ):ℂ)*w) * U ((s:ℂ)*w)
  let a := ‖z‖ / 2
  have hz0 := (he.pos hz).trans_le (Complex.re_le_norm z)
  have ha : 0 < a := half_pos hz0
  obtain ⟨C,hC,hbound⟩ := local_motion_bound hc
  have hseg {w : ℂ} (hw : w ∈ E) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
      (s:ℂ)*w ∈ E := he.seg hw s (Ioo_subset_Ioc_self hs)
  have hlag {w : ℂ} (hw : w ∈ E) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
      0 < (((1-s:ℝ):ℂ)*w).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (sub_pos.mpr hs.2) (he.pos hw)
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ E := eventually_mem_set.mpr (ho.mem_nhds hz)
  have hi : IntegrableOn (fun s : ℝ => C*M/Real.sqrt a * (Real.sqrt (1-s))⁻¹)
      (Ioo 0 1) := Integrable.const_mul endpoint_integrable _
  have hI : DifferentiableAt ℂ (fun w => ∫ s in Ioo (0:ℝ) 1, F w s) z := by
    refine hol_int (f := F) hi ?_ ?_ ?_
    · filter_upwards [hmem] with w hw
      have hcomp {Y : ℂ → ℂ} (hy : Smooth E Y) :
          AEStronglyMeasurable (fun s : ℝ => Y ((s:ℂ)*w))
            (volume.restrict (Ioo (0:ℝ) 1)) := by
        have hY : ContinuousOn Y E := fun y hy' => (hy hy').continuousAt.continuousWithinAt
        exact (hY.comp (f := fun s : ℝ => (s:ℂ)*w) (by fun_prop)
          (fun _ hs => hseg hw hs)).aestronglyMeasurable measurableSet_Ioo
      have hpair := (aestronglyMeasurable_const (b := X w) |>.sub (hcomp hx)).prodMk
        (show AEStronglyMeasurable (fun s : ℝ => ((1-s:ℝ):ℂ)*w)
          (volume.restrict (Ioo (0:ℝ) 1)) from (by fun_prop : Measurable _).aestronglyMeasurable)
      exact (kernel_meas_pair.comp_aemeasurable hpair.aemeasurable).aestronglyMeasurable.mul
        (hcomp hu)
    · have hn : ∀ᶠ w in 𝓝 z, a < ‖w‖ :=
        (continuous_norm.tendsto z).eventually (lt_mem_nhds (half_lt_self hz0))
      filter_upwards [hmem,hn] with w hw hw'
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hv : ‖U ((s:ℂ)*w)‖ ≤ M := (hU (hseg hw hs)).trans
        (mul_le_of_le_one_right hm.le (shape_le (norm_nonneg _)))
      have hs0 := sub_pos.mpr hs.2
      have hl : ‖((1-s:ℝ):ℂ)*w‖ = (1-s)*‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have hk := hbound (d := hover X w s) (hlag hw hs) (by rw [hl]; exact hX hw s hs)
      rw [hl, Real.sqrt_mul hs0.le] at hk
      unfold F
      rw [norm_mul]
      refine (mul_le_mul hk hv (norm_nonneg _) (by positivity)).trans ?_
      have hq := div_le_div_of_nonneg_left hC.le
        (mul_pos (Real.sqrt_pos.mpr hs0) (Real.sqrt_pos.mpr ha))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw'.le) (Real.sqrt_nonneg _))
      refine (mul_le_mul_of_nonneg_right hq hm.le).trans ?_
      exact le_of_eq (by field_simp)
    · refine ⟨E,ho.mem_nhds hz,?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs w hw
      have hcomp {Y : ℂ → ℂ} (hy : Smooth E Y) :
          DifferentiableAt ℂ (fun y => Y ((s:ℂ)*y)) w :=
        (hy (hseg hw hs)).comp (f := fun y => (s:ℂ)*y) w (by fun_prop)
      exact (kernel_diff (u := fun y => ((1-s:ℝ):ℂ)*y)
        ((hx hw).sub (hcomp hx)) (by fun_prop) (hlag hw hs)).mul (hcomp hu)
  exact differentiableAt_id.mul hI

private theorem local_kernel_bound {a K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d u : ℂ}, a ≤ u.re → ‖d‖ ≤ K →
      ‖kernel d u‖ ≤ C := by
  have hs := Real.sqrt_pos.mpr ha
  obtain ⟨C,hC,hbound⟩ := kernel_bounds (div_pos hK hs)
  refine ⟨C*K / amp a, div_pos (mul_pos hC hK) (amp_pos ha), ?_⟩
  intro d u hu hd
  have hau := hu.trans (Complex.re_le_norm u)
  have hd' : ‖d‖ ≤ K / Real.sqrt a * Real.sqrt ‖u‖ := by
    refine hd.trans ?_
    calc
      K = K / Real.sqrt a * Real.sqrt a := (div_mul_cancel₀ _ hs.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hau) (div_pos hK hs).le
  exact (hbound (ha.trans_le hu) hd' hd').1.trans
    (div_le_div₀ (mul_pos hC hK).le (mul_le_mul_of_nonneg_left hd hC.le)
      (amp_pos ha) (amp_mono ha.le hau))

theorem Data.old_smooth (D : Data) {T : ℝ} (ht : 0 < T)
    {E : Set ℂ} {X : ℂ → ℂ} (ho : IsOpen E) (he : Radial E) (hx : Smooth E X) :
    Smooth E (fun w => D.old T w (X w)) := by
  intro z hz
  let F := fun (w : ℂ) (y : ℝ) =>
    kernel (((y - D.F T:ℝ):ℂ) + X w) (((T-D.τ y:ℝ):ℂ)+w) * (D.mass y:ℂ)
  let a := z.re / 2
  let K := D.L + (‖X z‖ + 1)
  have ha : 0 < a := half_pos (he.pos hz)
  have hK : 0 < K := add_pos D.Lpos (by positivity)
  obtain ⟨C,hC,hbound⟩ := local_kernel_bound ha hK
  have hT {y : ℝ} (hy : y ∈ Ioo (D.F T) D.L) : 0 < T - D.τ y :=
    sub_pos.mpr ((D.east ((D.pos ht).trans hy.1) ht).mpr hy.1)
  have hi0 : IntegrableOn D.mass (Ioo (D.F T) D.L) :=
    D.int.mono_set (fun _ hy => ⟨(D.pos ht).trans hy.1,hy.2⟩)
  have hi : IntegrableOn (fun y => C * ‖D.mass y‖) (Ioo (D.F T) D.L) :=
    (Integrable.norm hi0).const_mul _
  have hI : DifferentiableAt ℂ (fun w => ∫ y in Ioo (D.F T) D.L, F w y) z := by
    refine hol_int (f := F) hi ?_ ?_ ?_
    · refine Eventually.of_forall fun w => Measurable.aestronglyMeasurable ?_
      have hτ := D.meas
      have hm := D.mass_meas
      unfold F kernel
      fun_prop
    · have hn : ∀ᶠ w in 𝓝 z, ‖X w‖ < ‖X z‖ + 1 :=
        (hx hz).continuousAt.norm.eventually (gt_mem_nhds (by linarith))
      have hr : ∀ᶠ w in 𝓝 z, a < w.re :=
        (Complex.continuous_re.tendsto z).eventually (lt_mem_nhds (half_lt_self (he.pos hz)))
      filter_upwards [hr,hn] with w hw hw'
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hl : a ≤ (((T-D.τ y:ℝ):ℂ)+w).re := by
        rw [Complex.add_re, Complex.ofReal_re]
        exact hw.le.trans (le_add_of_nonneg_left (hT hy).le)
      have hd : ‖((y - D.F T:ℝ):ℂ) + X w‖ ≤ K := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hw'.le)
        rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hy.1.le)]
        exact (sub_le_self _ (D.pos ht).le).trans hy.2.le
      unfold F
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hbound hl hd) (norm_nonneg _)
    · refine ⟨E,ho.mem_nhds hz,?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy w hw
      have hl : 0 < (((T-D.τ y:ℝ):ℂ)+w).re := by
        rw [Complex.add_re, Complex.ofReal_re]
        exact add_pos (hT hy) (he.pos hw)
      exact (kernel_diff (d := fun v => ((y-D.F T:ℝ):ℂ) + X v)
        (u := fun v => ((T-D.τ y:ℝ):ℂ) + v) (differentiableAt_const _ |>.add (hx hw))
        (by fun_prop) hl).mul_const _
  have hl : 0 < ((T:ℂ)+z).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact add_pos ht (he.pos hz)
  exact ((kernel_diff (d := fun v => ((D.L-D.F T:ℝ):ℂ) + X v)
    (u := fun v => (T:ℂ)+v) (differentiableAt_const _ |>.add (hx hz))
    (by fun_prop) hl).const_mul (D.M:ℂ)).sub hI

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
