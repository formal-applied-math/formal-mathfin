/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.SheetData
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.TraceLaw

/-!
# Matching the continued formula to the rate transform

In the open left half-plane the time-frequency integrand is dominated by an integrable
exponential times the exponentialTilt density. Fubini then shows that the continued formula `sheetM`
equals the rate transform there.

## Main results

* `sheetM_eq_rateTransform`: if `w` is a spectrum, `f t = twoSidedLaplace w t` for `t ≥ D` with
  `D > max T 0`, `Re z < 0` and the rate kernel is integrable, then
  `sheetM f w D z = rateTransform 0 f z`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, Fubini theorem, resolvent formula, Cauchy integral,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet

open Set MeasureTheory Filter
open scoped Topology

variable {T ρ D : ℝ} {f w : ℝ → ℂ} {z : ℂ}

private noncomputable def jointKernel (w : ℝ → ℂ) (z : ℂ) (t x : ℝ) : ℂ :=
  Complex.exp ((z-(x:ℂ))*t) * w x

private theorem joint_integrable (hρ : 0 < ρ) (hw : Spectrum T ρ w) (hD : T < D)
    (hz : z.re < 0) :
    Integrable (Function.uncurry (jointKernel w z)) ((volume.restrict (Ioi D)).prod volume) := by
  have hi := (integrableOn_exp_mul_Ioi hz D).mul_prod (hw.int D hD).norm
  have hm : Continuous (Function.uncurry (jointKernel w z)) := by
    have hwc := hw.cont
    unfold Function.uncurry jointKernel
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable ?_
  have htime : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi D)).prod volume, D < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [htime] with p hp
  rcases p with ⟨t,x⟩
  change D < t at hp
  change ‖Complex.exp ((z-(x:ℂ))*t) * w x‖ ≤ Real.exp (z.re*t) * ‖exponentialTilt D w x‖
  by_cases hx : x < ρ
  · simp [exponentialTilt, hw.below x hx]
  have hx0 := hρ.le.trans (le_of_not_gt hx)
  simp only [exponentialTilt, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.sub_re,
    Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hp.le hx0])) (norm_nonneg _)

private theorem joint_time_integral (hρ : 0 < ρ) (hw : Spectrum T ρ w) (D : ℝ)
    (hz : z.re < 0) (x : ℝ) :
    (∫ t in Ioi D, jointKernel w z t x) =
      Complex.exp ((D:ℂ)*z) * (exponentialTilt D w x / ((x:ℂ)-z)) := by
  by_cases hx : x < ρ
  · simp [jointKernel, exponentialTilt, hw.below x hx]
  have hn : (z-(x:ℂ)).re < 0 := by
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  unfold jointKernel exponentialTilt
  rw [integral_mul_const, integral_exp_mul_complex_Ioi hn,
    show (z - (x:ℂ)) * D = (D:ℂ)*z + (-(D:ℂ))*x by ring, Complex.exp_add,
    show z - (x:ℂ) = -((x:ℂ)-z) by ring, neg_div_neg_eq]
  ring

theorem sheetM_eq_rateTransform (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (hD : T < D) (hD0 : 0 < D) (htail : ∀ t : ℝ, D ≤ t → f t = twoSidedLaplace w t)
    (hz : z.re < 0) (hi : IntegrableOn (rateKernel f z) (Ioi 0)) :
    sheetM f w D z = rateTransform 0 f z := by
  have htail' : (∫ t in Ioi D, rateKernel f z t) =
      Complex.exp ((D:ℂ)*z) * ∫ x : ℝ, exponentialTilt D w x / ((x:ℂ)-z) := by
    calc
      _ = ∫ t in Ioi D, ∫ x : ℝ, jointKernel w z t x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        rw [rateKernel, htail t (le_of_lt ht), twoSidedLaplace, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        unfold jointKernel
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        ring
      _ = ∫ x : ℝ, ∫ t in Ioi D, jointKernel w z t x :=
        integral_integral_swap (joint_integrable hρ hw hD hz)
      _ = _ := by
        simp_rw [joint_time_integral hρ hw D hz]
        rw [integral_const_mul]
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := D))
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hD0.le))
  rw [Ioc_union_Ioi_eq_Ioi hD0.le, htail'] at hsplit
  exact hsplit.symm

end MathFin.BlackScholes.AmericanPut.Hyper.Packet
