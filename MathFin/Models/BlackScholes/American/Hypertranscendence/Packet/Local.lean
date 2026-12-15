/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Regular
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Locality of the leading Fourier coefficient

If `f` is continuous on `s` and smooth on `s` away from a point `b`, its local Fourier
coefficient at `b` can be computed on any small neighborhood of `b`: a larger test differs by a
rapidly decreasing contribution away from `b`.

## Main results

* `extend_limit`: if `limit p b f χ (C * χ b)` holds for tests near `b`, it holds for every test
  supported in `s`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Fourier coefficient, localization, smooth test function, oscillatory integral,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet

open Filter Set MeasureTheory CauchyWindow
open scoped Topology ContDiff
noncomputable section

variable {s : Set ℝ} {b δ p : ℝ} {C : ℂ} {f : ℝ → ℂ}

private theorem packet_integrable {χ : ℝ → ℂ} (hc : ∀ x ∈ s, ContinuousAt f x)
    (hχ : Test s χ) (y : ℝ) :
    Integrable (fun x => phase y x * χ x * f x) := by
  have hp : Continuous (phase y) :=
    phase_cont.comp (continuous_const.prodMk continuous_id)
  have h : Continuous (fun x => phase y x * χ x * f x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact (hp.continuousAt.mul hχ.smooth.continuous.continuousAt).mul (hc _ (hχ.sub hx))
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with u hu
      simp [hu]
  exact h.integrable_of_hasCompactSupport (hχ.compact.mul_left.mul_right)

/-- It suffices to compute the coefficient on one neighborhood of the
center. Any larger test contributes only a rapidly decreasing correction
from its support away from the center. -/
theorem extend_limit (hp : 0 ≤ p) (hd : 0 < δ)
    (hc : ∀ x ∈ s, ContinuousAt f x) (hs : ∀ x ∈ s, x ≠ b → ContDiffAt ℝ ∞ f x)
    (hl : ∀ χ, Test (Ioo (b-δ) (b+δ)) χ → limit p b f χ (C * χ b))
    {χ : ℝ → ℂ} (hχ : Test s χ) : limit p b f χ (C * χ b) := by
  let φ : ContDiffBump b := ⟨δ/4, δ/2, by linarith, by linarith⟩
  let η := fun u => (φ u : ℂ)
  have hdη : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have he : η =ᶠ[𝓝 b] (fun _ => 1) := by
    filter_upwards [φ.eventuallyEq_one] with u hu
    simp [η, hu]
  have hη : tsupport η ⊆ Ioo (b-δ) (b+δ) := by
    have hm : tsupport η ⊆ tsupport φ := by
      apply closure_mono
      exact fun _ hx hz => hx (by simp [η,hz])
    rw [φ.tsupport_eq] at hm
    intro x hx
    have hu : |x - b| ≤ δ/2 := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hm hx
    exact ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  let ψ := fun x => χ x * η x
  let σ := fun x => χ x * (1 - η x)
  have hψ : Test s ψ :=
    ⟨hχ.smooth.mul hdη, hχ.compact.mul_right, tsupport_mul_subset_left.trans hχ.sub⟩
  have hσ : Test s σ := ⟨hχ.smooth.mul (contDiff_const.sub hdη), hχ.compact.mul_right,
    tsupport_mul_subset_left.trans hχ.sub⟩
  have hσb : b ∉ tsupport σ := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [he] with u hu
    simp [σ, hu]
  have h₁ : limit p b f ψ (C * χ b) := by
    have h := hl ψ ⟨hψ.smooth, hψ.compact, tsupport_mul_subset_right.trans hη⟩
    rwa [show ψ b = χ b by simp [ψ, he.eq_of_nhds]] at h
  have h₂ : limit p b f σ 0 := by
    have hr := regular_wave (f := f) (s := tsupport σ)
      (show Test (tsupport σ) σ from ⟨hσ.smooth, hσ.compact, Subset.rfl⟩)
      (fun x hx => hs x (hσ.sub hx) (fun h => hσb (h ▸ hx))) p hp
    unfold limit at hr ⊢
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_mul, phase_norm] using tendsto_zero_iff_norm_tendsto_zero.mp hr
  have hsum (y : ℝ) : windowFourier f χ y = windowFourier f ψ y + windowFourier f σ y := by
    rw [windowFourier, windowFourier, windowFourier, ← integral_add (packet_integrable hc hψ y)
      (packet_integrable hc hσ y)]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    dsimp [ψ, σ]
    ring
  unfold limit at h₁ h₂ ⊢
  simp_rw [hsum, mul_add]
  simpa only [add_zero] using h₁.add h₂

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
