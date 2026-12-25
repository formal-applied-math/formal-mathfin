/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Reflected.ReflectedOUPath
public import MathFinLib.Probability.Brownian.Wiener.ExponentialWienerIntegral

/-!
# The integrating-factor driver is a time-changed Brownian motion

For a Brownian motion `B`, the Wiener integral `M_t = ∫₀ᵗ G e^{νs} dB_s`, taken by parts on every
path (`MathFinLib.WienerByParts.expWienerIntegral`), is a centred Gaussian process with continuous
paths. Its covariance is `clock ν G (s ∧ t)`, where `clock` is the quadratic-variation clock
`G² (e^{2νt} - 1) / (2ν)`. Read at the inverse clock, `s ↦ M (clock⁻¹ s)` is a Brownian motion.

## Main definitions

* `MathFinLib.ReflectedOU.clockBrownian`: `M` read at the inverse clock.

## Main results

* `MathFinLib.ReflectedOU.covariance_expWienerIntegral`: the covariance of `M` is
  `clock ν G (s ∧ t)`.
* `MathFinLib.ReflectedOU.clockBrownian_isBrownian`: `s ↦ M (clock⁻¹ s)` is a Brownian motion.

## Source

The covariance and the clocked Brownian motion are Anoop R. Menon's, from MindFormal (commit
`f21542b`, `MindFormal/Tools/ReflectedOU/ProcessLaw.lean`, Apache-2.0).

## References

* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/ReflectedOU/ProcessLaw.lean`
* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.4

## Tags

Ornstein–Uhlenbeck, time change, Wiener integral, Gaussian process, Brownian motion, MSC 60G15,
MSC 60J65
-/

@[expose] public section

noncomputable section

namespace MathFinLib.ReflectedOU

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace
open MathFinLib.WienerByParts MathFinLib.WienerCut WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The energy of the kernel: `∫₀ᵗ (G e^{νs})² ds = clock ν G t`. -/
theorem integral_expKernel_sq {ν : ℝ} (hν : 0 < ν) (G : ℝ) (t : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ) (t : ℝ), (G * Real.exp (ν * s)) ^ 2) = clock ν G t := by
  rw [← intervalIntegral.integral_of_le t.coe_nonneg]
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ G ^ 2 * Real.exp (2 * ν * r) / (2 * ν))
      ((G * Real.exp (ν * s)) ^ 2) s := by
    have hd := ((((hasDerivAt_id s).const_mul (2 * ν)).exp).const_mul (G ^ 2)).div_const (2 * ν)
    change HasDerivAt (fun r : ℝ ↦ G ^ 2 * Real.exp (2 * ν * r) / (2 * ν)) _ s at hd
    apply hd.congr_deriv
    simp only [mul_one, id_eq]
    have he : Real.exp (ν * s) ^ 2 = Real.exp (2 * ν * s) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, he]
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ (G * Real.exp (ν * s)) ^ 2)).intervalIntegrable 0
      (t : ℝ))
  rw [hi]
  simp only [mul_zero, Real.exp_zero, mul_one, clock]
  ring

theorem kernelCut_kernelLp_coeFn {g : ℝ → ℝ} (hgc : Continuous g) (t : ℝ≥0) {T : ℝ≥0} :
    kernelCut t (kernelLp hgc T) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)]
      (Ioc (0 : ℝ) t).indicator g := by
  have hx : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) T), (kernelLp hgc T) x = g x :=
    MemLp.coeFn_toLp (memLp_kernel hgc T)
  filter_upwards [kernelCut_coeFn t (kernelLp hgc T), hx] with x h1 h2
  rw [h1]
  simp only [Set.indicator_apply, h2]

/-- The inner product of two cut-off kernels is the energy up to the earlier cut. -/
theorem inner_kernelCut {ν : ℝ} (hν : 0 < ν) (G : ℝ) {s t T : ℝ≥0} (hs : s ≤ T) :
    ⟪kernelCut s (kernelLp (continuous_expKernel ν G) T),
      kernelCut t (kernelLp (continuous_expKernel ν G) T)⟫_ℝ = clock ν G (min s t) := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  calc
    _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), (Ioc (0 : ℝ) ((min s t : ℝ≥0) : ℝ)).indicator
          (fun r ↦ (G * Real.exp (ν * r)) ^ 2) r := by
      apply integral_congr_ae
      filter_upwards [kernelCut_kernelLp_coeFn (continuous_expKernel ν G) s,
        kernelCut_kernelLp_coeFn (continuous_expKernel ν G) t] with r hr hr'
      rw [hr, hr']
      simp only [Set.indicator_apply, Set.mem_Ioc, NNReal.coe_min]
      by_cases h0 : 0 < r <;> by_cases h1 : r ≤ (s : ℝ) <;> by_cases h2 : r ≤ (t : ℝ) <;>
        simp [h0, h1, h2, pow_two]
    _ = ∫ r in Ioc (0 : ℝ) ((min s t : ℝ≥0) : ℝ), (G * Real.exp (ν * r)) ^ 2 := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right (show ((min s t : ℝ≥0) : ℝ) ≤ T from
          (min_le_left s t).trans hs))]
    _ = _ := integral_expKernel_sq hν G _

/-- **The covariance of the integral process** is the clock at the earlier time. -/
theorem covariance_expWienerIntegral (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {ν : ℝ} (hν : 0 < ν) (G : ℝ) (s t : ℝ≥0) :
    cov[expWienerIntegral ν G B s, expWienerIntegral ν G B t; μ] = clock ν G (min s t) := by
  have hcov := covariance_wienerIntegralLp hB (max s t)
    (kernelCut s (kernelLp (continuous_expKernel ν G) (max s t)))
    (kernelCut t (kernelLp (continuous_expKernel ν G) (max s t)))
  rw [inner_kernelCut hν G (le_max_left s t)] at hcov
  rw [← hcov, covariance, covariance, integral_expWienerIntegral hB hBm hBc ν G s,
    integral_expWienerIntegral hB hBm hBc ν G t, integral_wienerIntegralLp hB,
    integral_wienerIntegralLp hB]
  apply integral_congr_ae
  filter_upwards [expWienerIntegral_ae_eq_kernelCut hB hBm hBc ν G (le_max_left s t),
    expWienerIntegral_ae_eq_kernelCut hB hBm hBc ν G (le_max_right s t)] with ω h1 h2
  simp only [sub_zero]
  rw [h1, h2]

/-- The integral process read at the inverse clock. -/
def clockBrownian {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : Ω → ℝ :=
  expWienerIntegral ν G B (inverseClock hν hG s)

/-- **The integrating-factor driver at the inverse clock is a Brownian motion.** -/
theorem clockBrownian_isBrownian (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) :
    IsBrownianReal (clockBrownian hν hG B) μ := by
  have hg := (isGaussianProcess_expWienerIntegral hB hBm hBc ν G).comp_right (inverseClock hν hG)
  refine ⟨hg.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_),
    ae_of_all _ fun ω ↦ ?_⟩
  · exact integral_expWienerIntegral hB hBm hBc ν G _
  · have hi : inverseClock hν hG s ≤ inverseClock hν hG t := by
      apply (clockNN_strictMono hν hG).le_iff_le.mp
      simpa only [clock_inverse] using hst
    change cov[expWienerIntegral ν G B (inverseClock hν hG s),
      expWienerIntegral ν G B (inverseClock hν hG t); μ] = (s : ℝ)
    rw [covariance_expWienerIntegral hB hBm hBc hν G,
      min_eq_left (show (inverseClock hν hG s : ℝ) ≤ inverseClock hν hG t from hi)]
    exact congrArg NNReal.toReal (clock_inverse hν hG s)
  · exact (continuous_expWienerIntegral ν G (hBc ω)).comp (inverseClock_continuous hν hG)

omit [IsProbabilityMeasure μ] in
theorem expWienerIntegral_clock {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : expWienerIntegral ν G B t ω = clockBrownian hν hG B (clockNN hν G t) ω := by
  simp only [clockBrownian, inverse_clock]

end MathFinLib.ReflectedOU
