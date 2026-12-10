/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Reflected.ReflectedOUPath
public import MathFin.Probability.Brownian.Wiener.WienerIntegralByParts
public import MathFin.Probability.Brownian.Wiener.WienerIntegralCut

/-!
# The integrating-factor driver is a time-changed Brownian motion

For a Brownian motion `B`, the pathwise integral process

  `M_t = e^{νt} G (B_t - B_0) - ν ∫₀ᵗ e^{νs} G (B_s - B_0) ds`

is, at each fixed time, the Wiener integral `∫₀ᵗ G e^{νs} dB_s` (`WienerByParts`). It is therefore
a centred Gaussian process with covariance `clock ν G (s ∧ t)`, where `clock` is the
quadratic-variation clock `G² (e^{2νt} - 1) / (2ν)`, and has continuous paths. Read at the
inverse clock, `s ↦ M (clock⁻¹ s)` is a Brownian motion.

## Main definitions

* `MathFin.ReflectedOU.integralProcess`: the pathwise integral process `M`.
* `MathFin.ReflectedOU.clockBrownian`: `M` read at the inverse clock.

## Main results

* `MathFin.ReflectedOU.integralProcess_ae_eq_wiener`: at each `t ≤ T`, `M_t` is almost surely the
  Wiener integral over the horizon `T` of the kernel `G e^{ν·} 𝟙_{(0,t]}`.
* `MathFin.ReflectedOU.isGaussianProcess_integralProcess`,
  `MathFin.ReflectedOU.integralProcess_covariance`: `M` is a centred Gaussian process with
  covariance `clock ν G (s ∧ t)`.
* `MathFin.ReflectedOU.clockBrownian_isBrownian`: `s ↦ M (clock⁻¹ s)` is a Brownian motion.

## Source

The integral process, its Gaussianity and covariance, and the clocked Brownian motion are Anoop R.
Menon's, from MindFormal (commit `f21542b`, `MindFormal/Tools/ReflectedOU/ExpIntegral.lean`,
`ProcessLaw.lean`, Apache-2.0). Changes in this port: the identification of the pathwise integral
with the Wiener integral goes through this library's Riemann-sum bridge
(`MathFin.WienerByParts.wienerIntegralLp_kernelLp_ae_eq`) and the cut-off kernels of
`MathFin.WienerCut`, in place of MindFormal's Itô filtration.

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

namespace MathFin.ReflectedOU

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal InnerProductSpace
open MathFin.WienerByParts MathFin.WienerCut WienerIntegralL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The pathwise integral process
`M_t = e^{νt} G (B_t - B_0) - ν ∫₀ᵗ e^{νs} G (B_s - B_0) ds`, defined on every sample. -/
def integralProcess (ν G : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (ν * t) * (G * (B t ω - B 0 ω)) -
    ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) * (G * (B s.toNNReal ω - B 0 ω))

omit mΩ in
theorem integralProcess_continuous (ν G : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t ↦ B t ω)) : Continuous (fun t ↦ integralProcess ν G B t ω) := by
  have hi : Continuous (fun s : ℝ ↦ ν * Real.exp (ν * s) * (G * (B s.toNNReal ω - B 0 ω))) :=
    (by fun_prop : Continuous (fun s : ℝ ↦ ν * Real.exp (ν * s))).mul
      (continuous_const.mul ((hc.comp continuous_real_toNNReal).sub continuous_const))
  exact ((by fun_prop : Continuous (fun t : ℝ≥0 ↦ Real.exp (ν * t))).mul
    (continuous_const.mul (hc.sub continuous_const))).sub
    ((intervalIntegral.continuous_primitive (fun a b ↦ hi.intervalIntegrable a b)
      (a := (0 : ℝ))).comp NNReal.continuous_coe)

omit mΩ in
theorem measurable_integralProcess [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (ν G : ℝ) (t : ℝ≥0) :
    Measurable (integralProcess ν G B t) := by
  have hu : Measurable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦
      ν * Real.exp (ν * s) * (G * (B s.toNNReal ω - B 0 ω))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (by fun_prop : Continuous (fun s : ℝ ↦ ν * Real.exp (ν * s))).mul
        (continuous_const.mul ((hBc ω).comp continuous_real_toNNReal |>.sub continuous_const)))
      (fun s ↦ ((hBm _).sub (hBm 0)).const_mul G |>.const_mul _)
  have hi := (hu.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ)))
  unfold integralProcess
  simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
  exact (((hBm t).sub (hBm 0)).const_mul G |>.const_mul _).sub hi.measurable

/-- The kernel `s ↦ G e^{νs}`. -/
theorem continuous_expKernel (ν G : ℝ) : Continuous fun s : ℝ ↦ G * Real.exp (ν * s) := by
  fun_prop

theorem hasDerivAt_expKernel (ν G s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ G * Real.exp (ν * x)) (G * ν * Real.exp (ν * s)) s := by
  have h := (((hasDerivAt_id s).const_mul ν).exp).const_mul G
  refine h.congr_deriv ?_
  simp only [id]
  ring

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

theorem kernelRestrict_kernelLp {g : ℝ → ℝ} (hgc : Continuous g) {t T : ℝ≥0} (htT : t ≤ T) :
    kernelRestrict htT (kernelLp hgc T) = kernelLp hgc t := by
  refine Lp.ext ?_
  have h2 : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) T), (kernelLp hgc T) x = g x :=
    MemLp.coeFn_toLp (memLp_kernel hgc T)
  have h3 : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) t), (kernelLp hgc t) x = g x :=
    MemLp.coeFn_toLp (memLp_kernel hgc t)
  filter_upwards [kernelRestrict_coeFn htT (kernelLp hgc T),
    h2.filter_mono (ae_mono (volume_restrict_Ioc_mono htT)), h3] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- **At each time the integral process is a Wiener integral.** For `t ≤ T`, almost surely `M_t`
is the Wiener integral over the horizon `T` of the cut-off kernel `G e^{ν·} 𝟙_{(0,t]}`. -/
theorem integralProcess_ae_eq_wiener (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) (ν G : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    integralProcess ν G B t =ᵐ[μ]
      wienerIntegralLp B hB T (kernelCut htT (kernelLp (continuous_expKernel ν G) T)) := by
  rw [wienerIntegralLp_kernelCut hB htT, kernelRestrict_kernelLp (continuous_expKernel ν G) htT]
  filter_upwards [wienerIntegralLp_kernelLp_ae_eq hB hBm hBc (continuous_expKernel ν G)
    (hasDerivAt_expKernel ν G) (by fun_prop) t, hB.eval_zero_ae_eq_zero] with ω h1 h0
  have hI : ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) * (G * B s.toNNReal ω) =
      ∫ s in (0 : ℝ)..(t : ℝ), G * ν * Real.exp (ν * s) * B s.toNNReal ω :=
    intervalIntegral.integral_congr fun s _ ↦ by simp only; ring
  rw [h1]
  simp only [integralProcess, h0, sub_zero]
  rw [hI]
  ring

/-- **The integral process is a Gaussian process.** Finitely many of its values are Wiener
integrals over the common horizon `max I`. -/
theorem isGaussianProcess_integralProcess (hB : IsPreBrownianReal B μ)
    (hBm : ∀ s, Measurable (B s)) (hBc : ∀ ω, Continuous fun s ↦ B s ω) (ν G : ℝ) :
    IsGaussianProcess (integralProcess ν G B) μ := by
  classical
  refine ⟨fun I ↦ ?_⟩
  let T := I.sup id
  have hT (i : I) : (i : ℝ≥0) ≤ T := Finset.le_sup (f := id) i.2
  refine (hasGaussianLaw_wienerIntegralLp hB T fun i : I ↦
    kernelCut (hT i) (kernelLp (continuous_expKernel ν G) T)).congr ?_
  filter_upwards [ae_all_iff.mpr fun i : I ↦
    integralProcess_ae_eq_wiener hB hBm hBc ν G (hT i)] with ω hω
  funext i
  exact (hω i).symm

theorem integralProcess_mean (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) (ν G : ℝ) (t : ℝ≥0) :
    ∫ ω, integralProcess ν G B t ω ∂μ = 0 :=
  (integral_congr_ae (integralProcess_ae_eq_wiener hB hBm hBc ν G (le_refl t))).trans
    (integral_wienerIntegralLp hB t _)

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

theorem kernelCut_kernelLp_coeFn {g : ℝ → ℝ} (hgc : Continuous g) {t T : ℝ≥0} (htT : t ≤ T) :
    kernelCut htT (kernelLp hgc T) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)]
      (Ioc (0 : ℝ) t).indicator g := by
  have hx : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) T), (kernelLp hgc T) x = g x :=
    MemLp.coeFn_toLp (memLp_kernel hgc T)
  filter_upwards [kernelCut_coeFn htT (kernelLp hgc T), hx] with x h1 h2
  rw [h1]
  simp only [Set.indicator_apply, h2]

/-- The inner product of two cut-off kernels is the energy up to the earlier cut. -/
theorem inner_kernelCut {ν : ℝ} (hν : 0 < ν) (G : ℝ) {s t T : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    ⟪kernelCut hs (kernelLp (continuous_expKernel ν G) T),
      kernelCut ht (kernelLp (continuous_expKernel ν G) T)⟫_ℝ = clock ν G (min s t) := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  calc
    _ = ∫ r in Ioc (0 : ℝ) (T : ℝ), (Ioc (0 : ℝ) ((min s t : ℝ≥0) : ℝ)).indicator
          (fun r ↦ (G * Real.exp (ν * r)) ^ 2) r := by
      apply integral_congr_ae
      filter_upwards [kernelCut_kernelLp_coeFn (continuous_expKernel ν G) hs,
        kernelCut_kernelLp_coeFn (continuous_expKernel ν G) ht] with r hr hr'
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
theorem integralProcess_covariance (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {ν : ℝ} (hν : 0 < ν) (G : ℝ) (s t : ℝ≥0) :
    cov[integralProcess ν G B s, integralProcess ν G B t; μ] = clock ν G (min s t) := by
  have hcov := covariance_wienerIntegralLp hB (max s t)
    (kernelCut (le_max_left s t) (kernelLp (continuous_expKernel ν G) (max s t)))
    (kernelCut (le_max_right s t) (kernelLp (continuous_expKernel ν G) (max s t)))
  rw [inner_kernelCut hν G (le_max_left s t) (le_max_right s t)] at hcov
  rw [← hcov, covariance, covariance, integralProcess_mean hB hBm hBc ν G s,
    integralProcess_mean hB hBm hBc ν G t, integral_wienerIntegralLp hB,
    integral_wienerIntegralLp hB]
  apply integral_congr_ae
  filter_upwards [integralProcess_ae_eq_wiener hB hBm hBc ν G (le_max_left s t),
    integralProcess_ae_eq_wiener hB hBm hBc ν G (le_max_right s t)] with ω h1 h2
  simp only [sub_zero]
  rw [h1, h2]

/-- The integral process read at the inverse clock. -/
def clockBrownian {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : Ω → ℝ :=
  integralProcess ν G B (inverseClock hν hG s)

/-- **The integrating-factor driver at the inverse clock is a Brownian motion.** -/
theorem clockBrownian_isBrownian (hB : IsPreBrownianReal B μ) (hBm : ∀ s, Measurable (B s))
    (hBc : ∀ ω, Continuous fun s ↦ B s ω) {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) :
    IsBrownianReal (clockBrownian hν hG B) μ := by
  have hg := (isGaussianProcess_integralProcess hB hBm hBc ν G).comp_right (inverseClock hν hG)
  refine ⟨hg.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_),
    ae_of_all _ fun ω ↦ ?_⟩
  · exact integralProcess_mean hB hBm hBc ν G _
  · have hi : inverseClock hν hG s ≤ inverseClock hν hG t := by
      apply (clockNN_strictMono hν hG).le_iff_le.mp
      simpa only [clock_inverse] using hst
    change cov[integralProcess ν G B (inverseClock hν hG s),
      integralProcess ν G B (inverseClock hν hG t); μ] = (s : ℝ)
    rw [integralProcess_covariance hB hBm hBc hν G,
      min_eq_left (show (inverseClock hν hG s : ℝ) ≤ inverseClock hν hG t from hi)]
    exact congrArg NNReal.toReal (clock_inverse hν hG s)
  · exact (integralProcess_continuous ν G (hBc ω)).comp (inverseClock_continuous hν hG)

omit [IsProbabilityMeasure μ] in
theorem integralProcess_clock {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : integralProcess ν G B t ω = clockBrownian hν hG B (clockNN hν G t) ω := by
  simp only [clockBrownian, inverse_clock]

end MathFin.ReflectedOU
