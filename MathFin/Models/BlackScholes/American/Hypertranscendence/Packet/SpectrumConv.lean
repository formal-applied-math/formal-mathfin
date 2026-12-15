/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import Mathlib.Analysis.Convolution

/-!
# Products of Laplace representations with a common lower cutoff

Convolution preserves spectra with a common cutoff `ρ > 0`, and a product of represented
functions is represented by the convolution of their densities.

## Main results

* `Spectrum.conv`: `Spectrum T ρ w` and `Spectrum T ρ v` give `Spectrum T ρ ((w
  ⋆[ContinuousLinearMap.mul ℂ ℂ] v))`.
* `Rep.conv`: `Rep T ρ f w` and `Rep T ρ g v` give `Rep T ρ (f * g) ((w ⋆[ContinuousLinearMap.mul
  ℂ ℂ] v))`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, convolution, product, spectral density,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped Convolution

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {T ρ : ℝ} {f g w v : ℝ → ℂ}

private theorem conv_continuous (hw : Spectrum T ρ w) (hv : Spectrum T ρ v) :
    Continuous ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) := by
  rw [continuous_iff_continuousAt]
  intro y
  let F := fun x s : ℝ => w s * v (x-s)
  have hF : Continuous F.uncurry :=
    (hw.cont.comp continuous_snd).mul (hv.cont.comp (continuous_fst.sub continuous_snd))
  have hc : Continuous (fun x => ∫ s in Icc ρ (y+1-ρ), F x s) :=
    continuous_parametric_integral_of_continuous (f := F) hF isCompact_Icc
  apply hc.continuousAt.congr
  filter_upwards [eventually_lt_nhds (show y < y+1 by linarith)] with x hx
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with s
  simp only [ContinuousLinearMap.mul_apply']
  by_cases hs : s ∈ Icc ρ (y+1-ρ)
  · rw [indicator_of_mem hs]
  rw [indicator_of_notMem hs]
  by_cases ht : s < ρ
  · rw [hw.below s ht, zero_mul]
  · have hu : y+1-ρ < s := lt_of_not_ge fun h => hs ⟨not_lt.mp ht,h⟩
    rw [hv.below _ (by linarith : x-s < ρ), mul_zero]

/-- Exponential tilting distributes over convolution. -/
theorem tilt_conv (t : ℝ) (w v : ℝ → ℂ) :
    exponentialTilt t ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) = ((exponentialTilt t w)
      ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (exponentialTilt t v)) := by
  funext x
  rw [exponentialTilt, MeasureTheory.convolution_def, ← integral_const_mul,
    MeasureTheory.convolution_def]
  apply integral_congr_ae
  filter_upwards with s
  simp only [exponentialTilt, ContinuousLinearMap.mul_apply']
  rw [mul_mul_mul_comm, ← Complex.exp_add, Complex.ofReal_sub]
  congr 2
  ring

theorem Spectrum.conv (hρ : 0 < ρ) (hw : Spectrum T ρ w) (hv : Spectrum T ρ v) :
    Spectrum T ρ ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) := by
  refine ⟨conv_continuous hw hv, ?_, ?_⟩
  · intro x hx
    rw [MeasureTheory.convolution_def]
    apply integral_eq_zero_of_ae
    filter_upwards with s
    change w s * v (x-s) = 0
    by_cases hs : s < ρ
    · rw [hw.below _ hs, zero_mul]
    · rw [hv.below _ (by linarith : x-s < ρ), mul_zero]
  · intro t ht
    rw [tilt_conv]
    exact (hw.int t ht).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (hv.int t ht)

theorem Rep.conv (hρ : 0 < ρ) (hf : Rep T ρ f w) (hg : Rep T ρ g v) :
    Rep T ρ (f*g) ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) := by
  refine ⟨Spectrum.conv hρ hf.toSpectrum hg.toSpectrum, ?_⟩
  filter_upwards [hf.tail, hg.tail, eventually_gt_atTop T] with t hf' hg' ht
  rw [Pi.mul_apply, hf', hg']
  change (∫ x, exponentialTilt t w x) * (∫ x, exponentialTilt t v x) = (∫ x, exponentialTilt t
    ((w ⋆[ContinuousLinearMap.mul ℂ ℂ]
    v)) x)
  rw [tilt_conv]
  exact (integral_convolution (ContinuousLinearMap.mul ℂ ℂ) (hf.int t ht) (hg.int t ht)).symm

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
