/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import MathFin.Probability.Fourier.CauchyWindow.Regular
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic

/-!
# Smooth local contributions and continuous vertical traces

A function smooth on the support of a test has rapidly decreasing tested Fourier transform. A
function continuous up to the real axis from below has tested integrals that converge to the
tested trace.

## Main results

* `regular_wave`: if `f` is smooth at every point of `s` and `χ` is a test in `s`, then
  `rapid f χ`.
* `trace_limit`: if `H` is continuous within `e ≥ 0` at every `(e, x)` with `x ∈ s`, the tested
  integrals of `H (e, ·)` tend to `windowFourier (H (0, ·)) χ y` as `e → 0⁺`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Fourier transform, rapid decay, boundary trace, smooth test function,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory CauchyWindow
open scoped Topology ContDiff
noncomputable section

/-- Only smoothness on the test support matters for rapid decay. -/
theorem regular_wave {s : Set ℝ} {χ f : ℝ → ℂ} (hc : Test s χ)
    (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) : rapid f χ := by
  have hd : ContDiff ℝ ∞ (χ * f) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact hc.smooth.contDiffAt.mul (hf x (hc.sub hx))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with u hu
      simp [hu]
  have hs : HasCompactSupport (χ * f) := hc.compact.mul_right
  intro p hp
  obtain ⟨n, hn⟩ := exists_nat_gt p
  have hπ : 0 < 2*Real.pi := by positivity
  have ht : Tendsto (fun y : ℝ => 2*Real.pi*y) atTop atTop :=
    tendsto_id.const_mul_atTop hπ
  have hr : Tendsto (fun y : ℝ => ((2*Real.pi*y : ℝ):ℂ)^n * windowFourier f χ y) atTop (𝓝 0) := by
    apply ((schwartz_rapid (hs.toSchwartzMap hd) n).comp ht).congr'
    filter_upwards with y
    simp only [Function.comp_apply, windowFourier]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change osc (2*Real.pi*y) x * (χ x * f x) = _
    rw [← angular_phase, mul_div_cancel_left₀ _ hπ.ne', mul_assoc]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp hr)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hy' := zero_lt_one.trans_le hy
  have hle : 1+y ≤ 2*Real.pi*y := by nlinarith [Real.pi_gt_three]
  have hw : rayWeight p y ≤ (2*Real.pi*y)^n := by
    unfold rayWeight
    rw [max_eq_left hy'.le, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) hle hp).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hn.le)
  have hw0 : 0 ≤ rayWeight p y := by unfold rayWeight; positivity
  rw [norm_mul, norm_mul, norm_mul, phase_norm, mul_one, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hw0, Real.norm_of_nonneg (mul_pos hπ hy').le]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

/-- Continuity over the support suffices to take a one-sided trace under a
compactly supported test. The multiplier may be arbitrary off the support. -/
theorem trace_limit {s : Set ℝ} {χ : ℝ → ℂ} {H : ℝ × ℝ → ℂ} (hc : Test s χ)
    (hH : ∀ e : ℝ, 0 ≤ e → ∀ x ∈ s, ContinuousWithinAt H (Ici 0 ×ˢ univ) (e,x))
    (y : ℝ) :
    Tendsto (fun e : ℝ => ∫ x : ℝ, phase y x * χ x * H (e,x)) (𝓝[>] 0)
      (𝓝 (windowFourier (fun x => H (0,x)) χ y)) := by
  let F := fun e x : ℝ => phase y x * χ x * H (e,x)
  have hF : ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ univ) := by
    rintro ⟨e, x⟩ he
    by_cases hx : x ∈ tsupport χ
    · have hp : Continuous (fun z : ℝ × ℝ => phase y z.2 * χ z.2) :=
        (phase_cont.comp (continuous_const.prodMk continuous_snd)).mul
          (hc.smooth.continuous.comp continuous_snd)
      exact hp.continuousWithinAt.mul (hH e he.1 x (hc.sub hx))
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      have ht : Tendsto Prod.snd (𝓝 (e,x)) (𝓝 x) := continuousAt_snd
      filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with z hz
      simp [F, Function.uncurry, hz]
  have hI : ContinuousOn (fun e => ∫ x, F e x) (Ici 0) := by
    apply continuousOn_integral_of_compact_support hc.compact.isCompact hF
    intro e x _ hx
    simp [F, image_eq_zero_of_notMem_tsupport hx]
  exact (hI 0 self_mem_Ici).mono Ioi_subset_Ici_self

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
