/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Estimates
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Velocity
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Flux
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Major
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The old layers weighted by the history majorant

Under `D.Model Q`, the layers between the wall `F T` and the cap `L`, weighted by the old history
majorant at their time lag `T - τ y`, have total mass bounded by a multiple of `shape R`, uniform
in maturities `T ≥ a` and radii `R > 0`. On the last half-step the Jacobian of the inverse clock
cancels the layer density except for the flux.

## Main results

* `Data.old_mass`: under `D.Model Q` and `a > 0` there is `C > 0` such that for `T ≥ a` and
  `R > 0`, `oldMajor R T ≤ C * shape R`, the function `y ↦ oldMajor R (T - τ y) * |mass y|` is
  integrable on `(F T, L)`, and its integral there is at most `C * shape R`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

history integral, layer mass, change of variables, free boundary, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data

private theorem oldMajor_nn {R u : ℝ} (hR : 0 < R) (hu : 0 ≤ u) : 0 ≤ oldMajor R u :=
  div_nonneg (add_nonneg (le_min hu zero_le_one) (small_pos hR).le)
    (amp_pos (add_pos_of_pos_of_nonneg hR hu)).le

private theorem old_mass_near {D : Data} {Q : ℂ → ℂ} (hm : D.Model Q) {T b R B : ℝ}
    (hb : 0 < b) (hT : b < T) (hR : 0 < R) (hJ : ∀ u ∈ Ioo 0 b, D.J (T-u) ≤ B) :
    IntegrableOn (fun y => oldMajor R (T-D.τ y) * |D.mass y|) (Ioo (D.F T) (D.F (T-b))) ∧
    (∫ y in Ioo (D.F T) (D.F (T-b)), oldMajor R (T-D.τ y) * |D.mass y|) ≤
      B * ∫ u in Ioo 0 b, oldMajor R u := by
  have ht := sub_pos.mpr hT
  have hT' := hb.trans hT
  let f := fun u => D.F (T-u)
  let v := fun u => Real.exp (-D.ρ * (T-u)) * (D.J (T-u) / D.q (f u))
  let g := fun y => oldMajor R (T-D.τ y) * |D.mass y|
  have hpos : ∀ u ∈ Ioo 0 b, 0 < T-u := fun _ hu => sub_pos.mpr (hu.2.trans hT)
  have hder : ∀ u ∈ Ioo 0 b, HasDerivWithinAt f (v u) (Ioo 0 b) u := by
    intro u hu
    have h := (D.velocity hm.exterior hm.lip (hpos u hu)).comp u
      ((hasDerivAt_id' u).const_sub T)
    rw [mul_neg_one, neg_mul, neg_neg] at h
    exact h.hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 b) := by
    intro u hu w hw he
    exact sub_right_injective (b := T) (D.anti.injOn (hpos u hu) (hpos w hw) he)
  have him : f '' (Ioo 0 b) = Ioo (D.F T) (D.F (T-b)) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨D.anti (hpos u hu) hT' (sub_lt_self T hu.1),
        D.anti ht (hpos u hu) (sub_lt_sub_left hu.2 T)⟩
    · intro hy
      have hy' := (D.pos hT').trans hy.1
      have h₁ := (D.east hy' hT').mpr hy.1
      have h₂ : T-b < D.τ y := lt_of_not_ge fun h => hy.2.not_ge ((D.west hy' ht).mp h)
      refine ⟨T-D.τ y, ⟨sub_pos.mpr h₁, by linarith⟩, ?_⟩
      simp only [f, sub_sub_cancel, D.hit hy' (ht.trans h₂)]
  have heq : EqOn (fun u => |v u| • g (f u)) (fun u => oldMajor R u * D.J (T-u))
      (Ioo 0 b) := by
    intro u hu
    have hs := hpos u hu
    have hj := D.J_nonneg hm.exterior hm.lip hs
    have hq := D.qp hs
    have hv : 0 ≤ v u := mul_nonneg (Real.exp_pos _).le (div_nonneg hj hq.le)
    simp only [abs_of_nonneg hv]
    simp only [smul_eq_mul, v, g, f, mass, D.time hs, sub_sub_cancel,
      abs_of_pos (mul_pos hq (Real.exp_pos _)), neg_mul, Real.exp_neg]
    field_simp
  have hcm : ContinuousOn (oldMajor R) (Icc 0 b) := by
    unfold oldMajor amp
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro u hu
    exact (amp_pos (by linarith [hu.1] : 0 < R+u)).ne'
  have hci : IntegrableOn (fun u => oldMajor R u * D.J (T-u)) (Ioo 0 b) := by
    have hc : ContinuousOn (fun u => D.J (T-u)) (Icc 0 b) := fun u hu =>
      ((D.J_cont hm.lip (sub_pos.mpr (hu.2.trans_lt hT))).comp
        (continuousAt_const.sub (continuousAt_id' u))).continuousWithinAt
    exact (hcm.mul hc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← him]
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hder hinj g).mpr (hci.congr_fun heq.symm measurableSet_Ioo), ?_⟩
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj g,
      setIntegral_congr_fun measurableSet_Ioo heq, ← integral_const_mul]
  apply setIntegral_mono_on hci ((hcm.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul B)
    measurableSet_Ioo
  intro u hu
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hJ u hu) (oldMajor_nn hR hu.1.le)

private theorem old_mass_far {D : Data} {T b R C : ℝ}
    (hb : 0 < b) (hT : b < T) (hR : 0 < R) (hC : 0 < C)
    (hMaj : ∀ u, b ≤ u → oldMajor R u ≤ C) :
    IntegrableOn (fun y => oldMajor R (T-D.τ y) * |D.mass y|) (Ioo (D.F (T-b)) D.L) ∧
    (∫ y in Ioo (D.F (T-b)) D.L, oldMajor R (T-D.τ y) * |D.mass y|) ≤
      C * ∫ y in Ioo 0 D.L, |D.mass y| := by
  have ht := sub_pos.mpr hT
  have hsub := Ioo_subset_Ioo_left (b := D.L) (D.pos ht).le
  have hi : IntegrableOn (fun y => |D.mass y|) (Ioo 0 D.L) := D.int.abs
  have hci : IntegrableOn (fun y => C * |D.mass y|) (Ioo (D.F (T-b)) D.L) :=
    (hi.mono_set hsub).const_mul C
  have hbound : ∀ y ∈ Ioo (D.F (T-b)) D.L,
      ‖oldMajor R (T-D.τ y) * |D.mass y|‖ ≤ C * |D.mass y| := by
    intro y hy
    have hu : b ≤ T-D.τ y := by
      linarith [(D.east ((D.pos ht).trans hy.1) ht).mpr hy.1]
    have hnon : 0 ≤ oldMajor R (T-D.τ y) :=
      oldMajor_nn hR (hb.le.trans hu)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnon, abs_abs]
    exact mul_le_mul_of_nonneg_right (hMaj _ hu) (abs_nonneg _)
  have hf : IntegrableOn (fun y => oldMajor R (T-D.τ y) * |D.mass y|) (Ioo (D.F (T-b)) D.L) := by
    apply Integrable.mono' hci
    · apply Measurable.aestronglyMeasurable
      have hm := D.meas
      have hn := D.mass_meas
      unfold oldMajor amp
      fun_prop
    · exact (ae_restrict_mem measurableSet_Ioo).mono hbound
  refine ⟨hf, (setIntegral_mono_on hf hci measurableSet_Ioo (fun y hy =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbound y hy))).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi (Eventually.of_forall
    (fun y => abs_nonneg _)) (Eventually.of_forall hsub)) hC.le

/-- Uniform bound on the old layer. On the last half-step the Jacobian of
    the inverse clock cancels the entire density except for the flux. -/
theorem old_mass {D : Data} {Q : ℂ → ℂ} (hm : D.Model Q) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, a ≤ T → ∀ R, 0 < R →
      oldMajor R T ≤ C * shape R ∧
      IntegrableOn (fun y => oldMajor R (T-D.τ y) * |D.mass y|) (Ioo (D.F T) D.L) ∧
      (∫ y in Ioo (D.F T) D.L, oldMajor R (T-D.τ y) * |D.mass y|) ≤ C * shape R := by
  let b := a/2
  have hb : 0 < b := half_pos ha
  obtain ⟨C,hC,hMaj⟩ := oldMajor_int hb
  obtain ⟨B,hB,hFlux⟩ := D.J_upper hb
  let A := ∫ y in Ioo 0 D.L, |D.mass y|
  have hA : 0 ≤ A := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨(1+B+A)*C, by positivity, ?_⟩
  intro T hT R hR
  have hbt : b < T := (half_lt_self ha).trans_le hT
  have hs := shape_pos hR.le
  obtain ⟨hMaj₁,hMaj₂⟩ := hMaj hR
  have hJ : ∀ u ∈ Ioo 0 b, D.J (T-u) ≤ B := by
    intro u hu
    have ht : b ≤ T-u := by unfold b at *; linarith [hu.2]
    have h := hFlux (T-u) ht 0 le_rfl
    rw [add_zero] at h
    exact h.trans (mul_le_of_le_one_right hB.le (shape_le le_rfl))
  obtain ⟨hi₁,h₁⟩ := old_mass_near hm hb hbt hR hJ
  obtain ⟨hi₂,h₂⟩ := old_mass_far (D := D) hb hbt hR (mul_pos hC hs) hMaj₂
  have hc₁ := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hi₁
  have hc₂ := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hi₂
  have hu := Ioc_union_Ioc_eq_Ioc
    (D.anti (sub_pos.mpr hbt) (hb.trans hbt) (sub_lt_self T hb)).le
    (D.lt (sub_pos.mpr hbt)).le
  refine ⟨(hMaj₂ T hbt.le).trans ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_pos hC hs).le (by linarith)
  · apply (integrableOn_Ioc_iff_integrableOn_Ioo).mp
    rw [← hu]
    exact hc₁.union hc₂
  · rw [← integral_Ioc_eq_integral_Ioo, ← hu,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hc₁ hc₂,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hMaj₁ hB.le)) h₂).trans
    change B * (C * shape R) + C * shape R * A ≤ _
    linarith [mul_pos hC hs]

end MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
end
