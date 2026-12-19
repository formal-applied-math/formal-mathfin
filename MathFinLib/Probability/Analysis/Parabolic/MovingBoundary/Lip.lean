/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Analysis.Parabolic.MovingBoundary.Core

/-! # Local Lipschitz regularity from the exterior heat identity

If the layer data satisfy the exterior heat identity and the gap has a local square-root modulus
(`D.Holder`), then the gap has a local one-sided Lipschitz modulus (`D.Lip`): on each `[a, b]`
with `0 < a < b`, `F s - F t ≤ C (t - s)` for `a ≤ s ≤ t ≤ b`.

## Main results

* `Data.lip`: `D.Exterior → D.Holder → D.Lip`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Lipschitz regularity, free boundary, heat identity, exercise boundary, MSC 35R35, MSC 35K10,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem lip_lower {δ d u C : ℝ} (hδ : 0 < δ) (hd : Real.sqrt δ ≤ d)
    (hd' : d^2 ≤ C*δ) (hu : δ ≤ u) (hu' : u ≤ 2*δ) :
    (1 / (8 * Real.sqrt Real.pi) * Real.exp (-C/4)) / δ ≤ ray d u := by
  have hu0 := hδ.trans_le hu
  have hd0 := (Real.sqrt_pos.mpr hδ).trans_le hd
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg d).trans hd') hδ
  have hs : Real.sqrt u ≤ 2 * Real.sqrt δ := by
    nlinarith [Real.sq_sqrt hδ.le, Real.sq_sqrt hu0.le, Real.sqrt_nonneg u, Real.sqrt_nonneg δ]
  have he : -C / 4 ≤ -(d^2) / (4*u) := by
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu hC]
  rw [ray_eq hu0, mul_div_right_comm]
  apply mul_le_mul _ (Real.exp_le_exp.mpr he) (by positivity) (by positivity)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hb := mul_le_mul hu' hs (Real.sqrt_nonneg u) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg Real.pi),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ Real.sqrt Real.pi * δ)]

private theorem lip_upper {d t a B : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hd : 0 ≤ d) (hd' : d ≤ B) :
    ray d t ≤ B / (2 * Real.sqrt Real.pi * (a * Real.sqrt a)) := by
  have ht := ha.trans_le hat
  rw [ray_eq ht]
  apply (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
  exact div_le_div₀ (hd.trans hd') hd' (by positivity) (mul_le_mul_of_nonneg_left
    (mul_le_mul hat (Real.sqrt_le_sqrt hat) (by positivity) ht.le) (by positivity))

namespace Data
variable (D : Data)

private theorem lip_mass {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ m : ℝ, 0 < m ∧ ∀ y, 0 < y → D.τ y ∈ Icc a b → m ≤ D.mass y := by
  have hc : ContinuousOn (fun t => D.q (D.F t)) (Icc a b) :=
    fun _ ht => (D.qc.continuousAt.comp (D.cont (ha.trans_le ht.1))).continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  refine ⟨_,D.qp (ha.trans_le hz.1),?_⟩
  intro y hy ht
  have ht0 := ha.trans_le ht.1
  have he : 1 ≤ Real.exp (D.ρ * D.τ y) := Real.one_le_exp (mul_pos D.ρpos ht0).le
  have hw : D.q (D.F z) ≤ D.q y := by
    rw [← D.hit hy ht0]
    exact hmin ht
  exact hw.trans (le_mul_of_one_le_right ((D.qp (ha.trans_le hz.1)).le.trans hw) he)

private theorem lip_integral (he : D.Exterior) {x t V W P B : ℝ}
    (ht : 0 < t) (hx : x < D.F t) (hV : 0 < V) (hW : W < D.L) (hVW : V ≤ W)
    (hB : 0 ≤ B) (hu : ∀ d : ℝ, 0 ≤ d → d ≤ D.L - x → ray d t ≤ B)
    (hP : ∀ y ∈ Icc V W, P ≤ ray (y-x) (t-D.τ y) * D.mass y) :
    (W - V) * P ≤ D.M * B + B * (∫ y in Ioo 0 D.L, ‖D.mass y‖) := by
  let R (y : ℝ) := ray (y-x) (t-D.τ y) * D.mass y
  let G (y : ℝ) := B * ‖D.mass y‖
  have hg (y : ℝ) : 0 ≤ G y := mul_nonneg hB (norm_nonneg _)
  have hdx := sub_pos.mpr (hx.trans (D.lt ht))
  have heq : D.M * ray (D.L - x) t = ∫ y in Ioo 0 D.L, R y := he ht hx
  have hri : IntegrableOn R (Ioo 0 D.L) := by
    by_contra h
    rw [integral_undef h, ray_eq ht] at heq
    have hm := D.Mpos
    exact (ne_of_gt (by positivity)) heq
  have hgi : IntegrableOn G (Ioo 0 D.L) := D.int.norm.const_mul B
  have h0 : 0 ≤ᵐ[volume.restrict (Ioo 0 D.L)] (fun y => R y + G y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    change 0 ≤ R y + G y
    unfold R
    rcases le_or_gt t (D.τ y) with hty | hty
    · rw [ray_zero (sub_nonpos.mpr hty), zero_mul, zero_add]
      exact hg y
    have hxy := sub_pos.mpr (hx.trans ((D.east hy.1 ht).mp hty))
    rcases (D.nonneg y).eq_or_lt with hτ | hτ
    · rw [← hτ, sub_zero, ← neg_le_iff_add_nonneg']
      apply (neg_le_abs _).trans
      rw [abs_mul, abs_of_nonneg (ray_nonneg hxy.le _)]
      exact mul_le_mul_of_nonneg_right (hu _ hxy.le (by linarith [hy.2])) (abs_nonneg _)
    · exact add_nonneg (mul_nonneg (ray_nonneg hxy.le _) (D.mass_pos hy.1 hτ).le) (hg y)
  have hsub : Icc V W ⊆ Ioo 0 D.L :=
    fun _ hy => ⟨hV.trans_le hy.1,hy.2.trans_lt hW⟩
  have hi : IntegrableOn (fun y => R y + G y) (Ioo 0 D.L) := hri.add hgi
  have hlo := setIntegral_mono_on
    (integrableOn_const (C := P) (isCompact_Icc (a:=V) (b:=W)).measure_ne_top)
    (hi.mono_set hsub) measurableSet_Icc
    (fun y hy => (hP y hy).trans (le_add_of_nonneg_right (hg y)))
  have hh := hlo.trans (setIntegral_mono_set hi h0 (Eventually.of_forall hsub))
  rw [setIntegral_const, Real.volume_real_Icc_of_le hVW, smul_eq_mul,
    integral_add hri hgi, ← heq] at hh
  unfold G at hh
  rw [integral_const_mul] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (hu _ hdx.le le_rfl) D.Mpos.le) _)

/-- A single exterior evaluation one time-step past the later endpoint
controls the full interval of levels between the two endpoints. -/
theorem lip (he : D.Exterior) (hh : D.Holder) : D.Lip := by
  intro a b ha hab
  have hb := ha.trans hab
  obtain ⟨C,hC,hhold⟩ := hh ha (by linarith : a < 2*b)
  obtain ⟨m,hm,hmass⟩ := D.lip_mass ha hab
  let B := (D.L + Real.sqrt b) / (2 * Real.sqrt Real.pi * (a * Real.sqrt a))
  let p := 1 / (8 * Real.sqrt Real.pi) * Real.exp (-(4*C+2)/4) * m
  let R := D.M * B + B * (∫ y in Ioo 0 D.L, ‖D.mass y‖)
  have hB : 0 < B := by
    have := D.Lpos
    unfold B
    positivity
  have hp : 0 < p := by unfold p; positivity
  have hR : 0 < R := add_pos_of_pos_of_nonneg (mul_pos D.Mpos hB)
    (mul_nonneg hB.le (integral_nonneg fun _ => norm_nonneg _))
  refine ⟨R / p, div_pos hR hp, ?_⟩
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl | huv
  · simp
  let δ := v-u
  let t := v+δ
  let x := D.F t - Real.sqrt δ
  have hu0 := ha.trans_le hu.1
  have hv0 := ha.trans_le hv.1
  have hδ : 0 < δ := sub_pos.mpr huv
  have hvt : v < t := lt_add_of_pos_right _ hδ
  have ht := hv0.trans hvt
  have hx : x < D.F t := sub_lt_self _ (Real.sqrt_pos.mpr hδ)
  have hupper : ∀ d, 0 ≤ d → d ≤ D.L - x → ray d t ≤ B := by
    intro d hd hdx
    apply lip_upper ha (hv.1.trans hvt.le) hd
    have hs := Real.sqrt_le_sqrt (show δ ≤ b by unfold δ; linarith [hv.2])
    unfold x at hdx
    linarith [D.pos ht]
  have hF := D.anti hu0 hv0 huv
  have hmain : (D.F u - D.F v) * (p / δ) ≤ R := by
    apply D.lip_integral he ht hx (D.pos hv0) (D.lt hu0) hF.le hB.le hupper
    intro y hy
    have hy0 := (D.pos hv0).trans_le hy.1
    have hτu : u ≤ D.τ y := le_of_not_gt fun h =>
      (not_lt_of_ge hy.2) ((D.east hy0 hu0).mp h)
    have hτv := (D.west hy0 hv0).mpr hy.1
    have hm' := hmass y hy0 ⟨hu.1.trans hτu,hτv.trans hv.2⟩
    have hd : Real.sqrt δ ≤ y - x := by
      unfold x
      linarith [D.anti hv0 ht hvt,hy.1]
    have hdt : (y-x)^2 ≤ (4*C+2)*δ := by
      have hhold' := hhold u ⟨hu.1,by linarith [hu.2]⟩ t
        ⟨hv.1.trans hvt.le, by unfold t δ; linarith [hv.2]⟩ (huv.trans hvt).le
      rw [show t-u = 2*δ by unfold t δ; ring] at hhold'
      have hyt : 0 ≤ y-D.F t := by linarith [D.anti hv0 ht hvt,hy.1]
      have hyt' := pow_le_pow_left₀ hyt (show y-D.F t ≤ D.F u-D.F t by linarith [hy.2]) 2
      unfold x
      nlinarith [sq_nonneg ((y-D.F t)-Real.sqrt δ), Real.sq_sqrt hδ.le]
    have hlo := lip_lower hδ hd hdt (by unfold t; linarith : δ ≤ t-D.τ y)
      (by unfold t δ; linarith)
    unfold p
    rw [mul_div_right_comm]
    exact mul_le_mul hlo hm' hm.le (ray_nonneg ((Real.sqrt_nonneg δ).trans hd) _)
  rw [← mul_div_assoc, div_le_iff₀ hδ] at hmain
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  exact hmain

end Data

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
