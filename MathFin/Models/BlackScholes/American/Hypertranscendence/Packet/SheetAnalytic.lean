/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.SheetData
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.TraceLaw
public import MathFin.Probability.Analysis.AnalyticParametricIntegral

/-!
# Analyticity of the transforms on a lower sheet

The compact part of the continued transform is the rate transform of a cut-off signal, hence
entire. Strictly below the real axis the Cauchy kernel has a uniform denominator bound, so the
Cauchy part is analytic there.

## Main results

* `partialM_entire`: the compact part of the `m`-th power of the log gap is entire.
* `sheetM_analytic`: `sheetM (logGap k h ^ m) w D` is analytic at every `z` with `Im z < 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

analytic continuation, Cauchy integral, Laplace transform,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet

open Set MeasureTheory Filter
open scoped Topology

variable {k h T ρ D : ℝ} {w : ℝ → ℂ} {z : ℂ}

private theorem partialM_cut (f : ℝ → ℂ) (D : ℝ) :
    partialM f D = rateTransform 0 ((Iic D).indicator f) := by
  funext y
  have heq : rateKernel ((Iic D).indicator f) y = (Iic D).indicator (rateKernel f y) := by
    funext t
    by_cases ht : t ∈ Iic D <;> simp [rateKernel, ht]
  rw [rateTransform, heq, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  rfl

theorem partialM_entire (hk : 0 < k) (hh : 0 ≤ h) (m : ℕ) (D : ℝ) (hD : 0 < D) :
    AnalyticOnNhd ℂ (partialM (logGap k h ^ m) D) univ := by
  rw [partialM_cut]
  obtain ⟨B,hB,hdec⟩ := power_decay hk hh m
  intro z _
  let R := |z.re| + D
  have hR : 0 < R := by unfold R; positivity
  have hz : z.re < R := (le_abs_self _).trans_lt (lt_add_of_pos_right _ hD)
  have hm := ((measurable_log_gap hk h).pow_const m).indicator (measurableSet_Iic (a := D))
  have hb : ∀ t > (0:ℝ), ‖(Iic D).indicator (logGap k h ^ m) t‖ ≤
      B * Real.exp (R*D) * Real.exp (-R*t) := by
    intro t ht
    by_cases htD : t ≤ D
    · rw [indicator_of_mem (mem_Iic.mpr htD), mul_assoc, ← Real.exp_add]
      refine (hdec t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
      have hn : 0 ≤ (m:ℝ) * speed k h ^ 2 * t := by positivity
      linarith only [hn, mul_le_mul_of_nonneg_left htD hR.le]
    · rw [indicator_of_notMem (show t ∉ Iic D from htD), norm_zero]
      positivity
  exact rate_analytic hm le_rfl (by positivity) hb z hz

private theorem cauchy_analytic (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (hD : T < D) (hz : z.im < 0) :
    AnalyticAt ℂ (fun y => ∫ x : ℝ, exponentialTilt D w x / ((x:ℂ)-y)) z := by
  let F := fun (y : ℂ) (x : ℝ) => exponentialTilt D w x / ((x:ℂ)-y)
  have heq : (fun y => ∫ x : ℝ, exponentialTilt D w x / ((x:ℂ)-y)) =
      fun y => ∫ x in Ioi 0, F y x := by
    funext y
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : x < ρ := (le_of_not_gt (show ¬ 0 < x from hx)).trans_lt hρ
    simp [F, exponentialTilt, hw.below x hx']
  rw [heq]
  let δ := -z.im / 2
  have hδ : 0 < δ := by unfold δ; linarith
  let U := {y : ℂ | y.im < -δ}
  have hu : U ∈ 𝓝 z := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds
    (show z.im < -δ by unfold δ; linarith)
  have hden (y : ℂ) (hy : y ∈ U) (x : ℝ) : δ ≤ ‖(x:ℂ)-y‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    apply le_trans _ (le_abs_self _)
    rw [Complex.sub_im, Complex.ofReal_im]
    change y.im < -δ at hy
    linarith
  refine analytic_integral_local (F := F) (b := fun x => ‖exponentialTilt D w x‖ / δ) hu ?_ ?_
    ((hw.int D hD).norm.div_const δ).integrableOn ?_
  · intro x _ y hy
    exact analyticAt_const.div (analyticAt_const.sub analyticAt_id)
      (norm_pos_iff.mp (hδ.trans_le (hden y hy x)))
  · intro y _
    have hm := hw.cont.measurable
    unfold F exponentialTilt
    fun_prop
  · intro y hy x _
    dsimp only [F]
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hden y hy x)

theorem sheetM_analytic (hk : 0 < k) (hh : 0 ≤ h) (m : ℕ)
    (hD : T < D) (hD0 : 0 < D) (hw : Spectrum T ρ w) (hρ : 0 < ρ) (hz : z.im < 0) :
    AnalyticAt ℂ (sheetM (logGap k h ^ m) w D) z :=
  (partialM_entire hk hh m D hD0 z (mem_univ _)).add
    ((analyticAt_const.mul analyticAt_id).cexp.mul (cauchy_analytic hρ hw hD hz))

end MathFin.BlackScholes.AmericanPut.Hyper.Packet
