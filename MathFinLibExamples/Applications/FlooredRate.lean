/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Can a bond cost more than its face value when the short rate has a floor at zero?

In the Vasicek model `dr = κ (θ - r) dt + v dB` the short rate can fall below zero, and then a
zero-coupon bond can cost more than the unit it pays. Suppose that a central bank does not let the
rate fall below zero: whenever the rate is at zero and the noise pushes it down, the bank adds just
enough to keep it there. The rate then solves the equation reflected at zero,

`dr = κ (θ - r) dt + v dB + dL`,

where `L` is the total that the bank has added. It is nondecreasing and it grows only while the rate
is at zero. For every start `r₀ ≥ 0` there is exactly one such pair `(r, L)` (`exists_unique_rate`).
The rate is nonnegative, so the price `E[e^{-∫₀ᵀ r ds}]` of a bond lies in `(0, 1]` (`bond_mem`):
no bond costs more than its face value.

## Scope

The parameters `κ`, `θ`, `v` are any real numbers. `Q` is read as the pricing measure. The price is
not computed.

## What the library supplies

* `MathFinLib.ReflectedSDE.exists_isReflectedSDESolution`,
  `MathFinLib.ReflectedSDE.IsReflectedSDESolution.ae_forall_eq`: existence and uniqueness for the
  reflected equation.
* `MathFinLib.ReflectedSDE.IsReflectedSDESolution.ae_forall_nonneg`: the solution is nonnegative.

## References

* [Skorokhod, *Diffusion processes in a bounded region*][Skorokhod1961]
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.FlooredRate

open MeasureTheory ProbabilityTheory Set
open MathFinLib.AdaptedDrift MathFinLib.ReflectedSDE
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {κ θ v r₀ : ℝ} {T : ℝ≥0} {r L : ℝ≥0 → Ω → ℝ}

/-- The rate `r` starts at `r₀`, reverts to `θ` at the speed `κ` with the volatility `v`, and the
bank keeps it from falling below zero by adding `L`. -/
abbrev IsFlooredRate (hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ Q) (κ θ v r₀ : ℝ) (T : ℝ≥0)
    (r L : ℝ≥0 → Ω → ℝ) : Prop :=
  IsReflectedSDESolution hB (fun _ x ↦ κ * (θ - x)) (fun _ _ _ ↦ v) T (fun _ ↦ r₀) r L

/-- **One rate and one policy**: for every start `r₀ ≥ 0` the equation has a solution on `[0, T]`,
and two solutions agree at all times, with the amounts that the bank adds. -/
theorem exists_unique_rate (hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ Q)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : nullsAlg mΩ Q ≤ ℱ 0) (κ θ v : ℝ) (hr₀ : 0 ≤ r₀)
    (T : ℝ≥0) : ∃ r L, IsFlooredRate hB κ θ v r₀ T r L ∧
      ∀ r' L', IsFlooredRate hB κ θ v r₀ T r' L' →
        ∀ᵐ ω ∂Q, ∀ t ≤ T, r' t ω = r t ω ∧ L' t ω = L t ω := by
  obtain ⟨_, hc⟩ := isLipschitzCoeff_scalar (J := Unit) (b := fun x ↦ κ * (θ - x))
    (σ := fun _ _ ↦ v) (Lb := ‖κ‖₊) (.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_sub_comm y x,
        coe_nnNorm, Real.norm_eq_abs]) (fun _ ↦ .const v) T
  obtain ⟨r, L, h⟩ := exists_isReflectedSDESolution (b := fun _ x ↦ κ * (θ - x))
    (σ := fun _ _ _ ↦ v) (y := fun _ ↦ r₀) hc h0 hB (fun _ ↦ hBc) measurable_const (memLp_const _)
    (ae_of_all _ fun _ ↦ hr₀)
  exact ⟨r, L, h, fun r' L' h' ↦ IsReflectedSDESolution.ae_forall_eq (b := fun _ x ↦ κ * (θ - x))
    (σ := fun _ _ _ ↦ v) (fun _ ↦ hBc) hc h' h⟩

/-- **No bond costs more than its face value**: the price `E[e^{-∫₀ᵀ r ds}]` of one unit paid at `T`
lies in `(0, 1]`. -/
theorem bond_mem {hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ Q}
    (h : IsFlooredRate hB κ θ v r₀ T r L) :
    ∫ ω, Real.exp (-driftPath r T ω) ∂Q ∈ Ioc (0 : ℝ) 1 := by
  have h1 : ∀ᵐ ω ∂Q, 0 ≤ driftPath r T ω := h.ae_forall_nonneg.mono fun ω h2 ↦
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ h2 s hs.2
  have hr := h.adapted.isStronglyPredictable_of_leftContinuous fun ω _ ↦
    (h.continuous ω).continuousWithinAt
  have h2 : Integrable (fun ω ↦ Real.exp (-driftPath r T ω)) Q :=
    MixingJensen.integrable_exp_neg_of_nonneg ((stronglyAdapted_driftPath_of_isStronglyProgressive
      hr.isStronglyProgressive T).mono (ℱ.le T)).aestronglyMeasurable h1
  refine ⟨integral_exp_pos h2, ?_⟩
  calc ∫ ω, Real.exp (-driftPath r T ω) ∂Q ≤ ∫ _, (1 : ℝ) ∂Q :=
        integral_mono_ae h2 (integrable_const 1)
          (h1.mono fun ω h3 ↦ Real.exp_le_one_iff.2 (neg_nonpos.2 h3))
    _ = 1 := by simp

/-- The canonical Brownian motion, with the null sets added to its filtration, carries such a rate,
so the statements are not vacuous. -/
theorem exists_rate_canonical (κ θ v : ℝ) (hr₀ : 0 ≤ r₀) (T : ℝ≥0) :
    ∃ r L, IsFlooredRate (isBrownianFamily_natFiltration
      isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian).nullAugmentation κ θ v r₀ T
        r L :=
  have ⟨r, L, h, _⟩ := exists_unique_rate _ continuous_brownian le_sup_right κ θ v hr₀ T
  ⟨r, L, h⟩

end MathFinLib.Examples.FlooredRate
