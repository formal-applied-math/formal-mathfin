/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Yang Ye
-/
module

public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralGaussian

/-!
# The Ornstein–Uhlenbeck kernel

The solution of `dX = −κ X dt + σ dB` is `X_T = e^{−κT} X_0 + σ ∫₀ᵀ e^{−κ(T−s)} dB_s`. This file
has the kernel `s ↦ e^{−κ(T−s)}` of its noise: it is in `L²((0, T])`, and the integral of its square
is `(1 − e^{−2κT})/(2κ)`, the variance of the Wiener integral of the kernel. The transition law of
the Ornstein–Uhlenbeck process (`Probability/Brownian/SDE/OUSemigroupForward.lean`) and the Gaussian
short-rate and commodity models use it.

## Main definitions

* `ouKernel`, `ouKernelLp`: the kernel `s ↦ e^{−κ(T−s)}`, and the same kernel as an element of
  `L²((0, T])`.
* `ouKernelSqAntideriv`: the antiderivative `u ↦ e^{−2κ(T−u)}/(2κ)` of the squared kernel.

## Main results

* `integral_ouKernel_sq_eq_sub`: the integral of the squared kernel over any interval.
* `ouKernel_integral_sq`: `∫₀ᵀ (e^{−κ(T−s)})² ds = (1 − e^{−2κT})/(2κ)`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Example 5.6.8

## Tags

Ornstein–Uhlenbeck process, exponential kernel, Wiener integral, mean reversion, variance,
MSC 60H05, MSC 60G15
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set
open scoped NNReal

/-! ### The kernel `e^{−κ(T−s)}` as an `L²` integrand -/

/-- The **Ornstein–Uhlenbeck kernel** `s ↦ e^{−κ(T−s)}`, the weight of the noise at time `s` in the
value at time `T`. -/
noncomputable def ouKernel (κ T : ℝ) : ℝ → ℝ := fun s ↦ Real.exp (-(κ * (T - s)))

/-- The kernel is continuous. -/
lemma continuous_ouKernel (κ T : ℝ) : Continuous (ouKernel κ T) := by
  unfold ouKernel
  fun_prop

/-- The kernel is in `L²((0, T])` (continuous, bounded by `1` on the support
for `κ ≥ 0`). -/
lemma ouKernel_memLp (κ : ℝ) (hκ : 0 ≤ κ) (T : ℝ≥0) :
    MemLp (ouKernel κ T) 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := by
  refine (memLp_top_of_bound (continuous_ouKernel κ T).aestronglyMeasurable 1 ?_).mono_exponent
    le_top
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ ?_)
  intro s hs
  rw [ouKernel, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_one_iff.mpr ?_
  have hTs : 0 ≤ (T : ℝ) - s := by linarith [hs.2]
  nlinarith [mul_nonneg hκ hTs]

/-- The kernel as an element of `L²((0, T])`. -/
noncomputable def ouKernelLp (κ : ℝ) (hκ : 0 ≤ κ) (T : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
  (ouKernel_memLp κ hκ T).toLp _

/-! ### The integral of the squared kernel -/

/-- The antiderivative `u ↦ e^{−2κ(T−u)}/(2κ)` of the squared kernel `(e^{−κ(T−u)})²`. -/
noncomputable def ouKernelSqAntideriv (κ T u : ℝ) : ℝ :=
  Real.exp (-(2 * κ * (T - u))) / (2 * κ)

/-- For `κ ≠ 0`, `ouKernelSqAntideriv` differentiates to the squared kernel
`(e^{−κ(T−u)})² = e^{−2κ(T−u)}`. -/
lemma hasDerivAt_ouKernelSqAntideriv (κ T u : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (ouKernelSqAntideriv κ T) ((ouKernel κ T u) ^ 2) u := by
  have hsq : (ouKernel κ T u) ^ 2 = Real.exp (-(2 * κ * (T - u))) := by
    rw [ouKernel, sq, ← Real.exp_add]
    congr 1
    ring
  have h1 : HasDerivAt (fun u ↦ -(2 * κ * (T - u))) (2 * κ) u := by
    have : HasDerivAt (fun u ↦ -(2 * κ * (T - u))) (-(2 * κ * (-1))) u := by
      apply HasDerivAt.neg
      apply HasDerivAt.const_mul
      simpa using (hasDerivAt_id u).const_sub T
    simpa using this
  have h3 := ((Real.hasDerivAt_exp _).comp u h1).div_const (2 * κ)
  rw [hsq]
  rwa [mul_div_assoc, div_self (mul_ne_zero two_ne_zero hκ), mul_one] at h3

/-- The FTC form over any interval, for `κ ≠ 0`:
`∫_A^B (e^{−κ(T−u)})² du = e^{−2κ(T−B)}/(2κ) − e^{−2κ(T−A)}/(2κ)`. -/
lemma integral_ouKernel_sq_eq_sub (κ T A B : ℝ) (hκ : κ ≠ 0) :
    ∫ u in A..B, (ouKernel κ T u) ^ 2
      = ouKernelSqAntideriv κ T B - ouKernelSqAntideriv κ T A :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_ouKernelSqAntideriv κ T u hκ)
    (((continuous_ouKernel κ T).pow 2).intervalIntegrable _ _)

/-- **The integral of the squared kernel**, the variance of the noise:
`∫₀ᵀ (e^{−κ(T−s)})² ds = (1 − e^{−2κT})/(2κ)`, by the FTC with antiderivative
`ouKernelSqAntideriv`. -/
lemma ouKernel_integral_sq (κ : ℝ) (hκ : κ ≠ 0) (T : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ) (T : ℝ), (ouKernel κ T s) ^ 2 ∂volume
      = (1 - Real.exp (-(2 * κ * T))) / (2 * κ) := by
  rw [← intervalIntegral.integral_of_le T.coe_nonneg, integral_ouKernel_sq_eq_sub κ T 0 T hκ]
  simp only [ouKernelSqAntideriv, sub_self, sub_zero, mul_zero, neg_zero, Real.exp_zero]
  ring

end MathFinLib
