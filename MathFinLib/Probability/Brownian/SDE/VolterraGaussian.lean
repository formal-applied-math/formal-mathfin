/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.VolterraExistence
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralGaussian
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralProcess

/-!
# The Volterra equation with constant volatility

With no drift and a constant volatility `σ`, the convolution equation reads

`X t = g t + σ ∫₀ᵗ K(t - s) dB s`

for one Brownian motion `B`. The integral of a deterministic integrand is Gaussian, so every
solution has at each time the law `N(g t, σ² ∫₀ᵗ K²)`. A solution exists when the kernel has
Hölder increments in `L²` (`IsVolterraKernel`), which give it the continuous paths that
`IsVolterraSolution` asks for. For the fractional kernel `t^(H - 1/2)`,
`0 < H ≤ 1/2`, the variance is `σ² t^(2H) / (2H)`.

## Main results

* `PathwiseSquareIntegrable.hasLaw_localItoMod_of_deterministic`: the localised Itô integral of a
  deterministic integrand is a centred Gaussian.
* `IsVolterraSolution.hasLaw_of_const`: the law of a solution.
* `exists_isVolterraSolution_rpow_const`: the Riemann-Liouville process solves the equation with
  the fractional kernel.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Example 2.3

## Tags

stochastic Volterra equation, Riemann-Liouville process, fractional kernel, Wiener integral,
MSC 60G15, MSC 60G22, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.ItoIntegralL2 (timeMeasure natFiltration measurePreserving_sub_left_timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.WienerIntegralL2 (wienerIntegralLp wienerIntegralLp_hasLaw_gaussian_of_integral_sq)
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- **The Itô integral of a deterministic integrand is Gaussian**: `∫₀ᵗ k dB` has the law
`N(0, ∫₀ᵗ k²)`. -/
theorem LocalIto.PathwiseSquareIntegrable.hasLaw_localItoMod_of_deterministic {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {k : ℝ≥0 → ℝ}
    (hk : Measurable k) {t : ℝ≥0} (hσ : PathwiseSquareIntegrable ℱ t fun s _ ↦ k s) :
    HasLaw (localItoMod hB hσ t)
      (gaussianReal 0 (∫ s in Ioc 0 t, k s ^ 2 ∂timeMeasure).toNNReal) μ := by
  have hBm := hB.measurable_eval
  have hB' : IsFilteredPreBrownian B (natFiltration hBm) μ :=
    hB.toIsPreBrownianReal.isFilteredPreBrownian hBm
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hσ' : PathwiseSquareIntegrable (natFiltration hBm) t fun s _ ↦ k s :=
    ⟨isStronglyPredictable_of_time _ hk.stronglyMeasurable, hσ.integrable_sq⟩
  set F : ℝ → ℝ := fun x ↦ k x.toNNReal with hF
  have hFm : Measurable F := hk.comp measurable_real_toNNReal
  have hco := MathFinLib.WienerIntegralIto.measurePreserving_coe_timeMeasureHorizon t
  have hFk : F ∘ ((↑) : ℝ≥0 → ℝ) = k := funext fun s ↦ by simp [hF]
  have hk2 : MemLp k 2 (timeMeasureT t) :=
    (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).2 (hσ.integrable_sq ω₀)
  have hFm2 : MemLp F 2 (volume.restrict (Ioc (0 : ℝ) t)) := by
    rw [← hco.map_eq, memLp_map_measure_iff hFm.aestronglyMeasurable
      measurable_coe_nnreal_real.aemeasurable, hFk]
    exact hk2
  set f := hFm2.toLp F with hf
  set φ := MathFinLib.WienerIntegralIto.detEmbed (μ := μ) t hBm f with hφ
  have hφF : ⇑φ =ᵐ[trimMeasureT (μ := μ) t (natFiltration hBm)] fun p ↦ F (p.1 : ℝ) :=
    MathFinLib.WienerIntegralIto.coeFn_detEmbed t hBm hFm2.coeFn_toLp
  have hφk : ⇑φ =ᵐ[trimMeasureT (μ := μ) t (natFiltration hBm)]
      Function.uncurry fun s (_ : Ω) ↦ k s :=
    hφF.trans (Eventually.of_forall fun p ↦ by simp [hF, Function.uncurry])
  have hv : ∫ s in Ioc (0 : ℝ) t, (f s) ^ 2 ∂volume = ∫ s in Ioc 0 t, k s ^ 2 ∂timeMeasure := by
    have h1 : ∫ s in Ioc (0 : ℝ) t, (f s) ^ 2 ∂volume = ∫ s in Ioc (0 : ℝ) t, F s ^ 2 ∂volume :=
      integral_congr_ae (hFm2.coeFn_toLp.mono fun x h ↦ by simp only [hf, h])
    rw [h1, ← hco.map_eq, integral_map measurable_coe_nnreal_real.aemeasurable
      (hFm.pow_const 2).aestronglyMeasurable]
    simp only [hF, Real.toNNReal_coe]
    rfl
  have h := wienerIntegralLp_hasLaw_gaussian_of_integral_sq hB.toIsPreBrownianReal t f hv
  refine h.congr ?_
  have h1 := localItoMod_eq_of_le_filtration (CommonLift.natural_le hB) hB' hB hBc hσ' hσ
  have h2 := localItoMod_eq_continuousMod hB' hBc hσ' φ hφk
  have h3 := CommonContinuous.itoContinuousMod_modification hB' t hBc φ le_rfl
  have h4 := MathFinLib.WienerIntegralIto.itoProcessCLM_eq_wiener_of_det hB.toIsPreBrownianReal
    hBm le_rfl φ f F hFm2.coeFn_toLp (by
      filter_upwards [hφF] with p hp _ using hp)
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  rw [h1 t le_rfl, h2 t le_rfl, h3, h4]

variable {ι : Type*} [Finite ι] {B : Unit → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ}
  {K : ℝ≥0 → ℝ} {T : ℝ≥0}

omit [Finite ι] in
/-- **The law of a solution with no drift and a constant volatility**: at each time `t ≤ T` the
coordinate `i` of the solution has the law `N(g t i, σ i² ∫₀ᵗ K²)`. -/
theorem IsVolterraSolution.hasLaw_of_const (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hK : Measurable K) {g : ℝ≥0 → ι → ℝ} {σ : ι → ℝ} {X : ℝ≥0 → Ω → ι → ℝ}
    (hX : IsVolterraSolution hB (convCoeff K fun _ _ ↦ 0) (convCoeff K fun _ _ i _ ↦ σ i) T
      (fun t _ ↦ g t) X) {t : ℝ≥0} (ht : t ≤ T) (i : ι) :
    HasLaw (fun ω ↦ X t ω i)
      (gaussianReal (g t i) (σ i ^ 2 * ∫ s in Ioc 0 t, K s ^ 2 ∂timeMeasure).toNNReal) μ := by
  have hk : Measurable fun s ↦ K (t - s) * σ i :=
    (hK.comp (measurable_const.sub measurable_id)).mul_const _
  have hσ : PathwiseSquareIntegrable ℱ t fun s _ ↦ K (t - s) * σ i := hX.diffusion t ht i ()
  have h := hσ.hasLaw_localItoMod_of_deterministic (hB.filtered ()) (hBc ()) hk
  have hv : ∫ s in Ioc 0 t, (K (t - s) * σ i) ^ 2 ∂timeMeasure
      = σ i ^ 2 * ∫ s in Ioc 0 t, K s ^ 2 ∂timeMeasure := by
    have hp := measurePreserving_sub_left_timeMeasure t
    have h1 : ∫ s in Ioc 0 t, K (t - s) ^ 2 ∂timeMeasure
        = ∫ s in Ioc 0 t, K s ^ 2 ∂timeMeasure := by
      conv_rhs => rw [← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable
        (hK.pow_const 2).aestronglyMeasurable).symm
    simp only [mul_pow]
    rw [integral_mul_const, h1, mul_comm]
  rw [hv] at h
  have h2 := gaussianReal_const_add h (g t i)
  rw [zero_add] at h2
  refine h2.congr ?_
  filter_upwards [hX.equation t ht] with ω e
  rw [e i, Fintype.sum_unique]
  have hd : ∫ s in Ioc 0 t, convCoeff K (fun _ _ ↦ (0 : ι → ℝ)) t s (X s ω) i ∂timeMeasure
      = 0 := by
    simp [convCoeff]
  rw [hd, add_zero]
  rfl

/-- **The equation with the fractional kernel and a constant volatility has a solution**, for
`0 < H ≤ 1/2`: a process `X = g + σ ∫₀ᵗ (t - s)^(H - 1/2) dB s` on every `[0, T]`, with
`X t i ~ N(g t i, σ i² t^(2H) / (2H))`. -/
theorem exists_isVolterraSolution_rpow_const (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) {H : ℝ} (hH : 0 < H)
    (hH2 : H ≤ 1 / 2) {g : ℝ≥0 → ι → ℝ} (hg : Continuous g) (σ : ι → ℝ) :
    ∃ X : ℝ≥0 → Ω → ι → ℝ,
      (∀ T, IsVolterraSolution hB (convCoeff (fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2)) fun _ _ ↦ 0)
        (convCoeff (fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2)) fun _ _ i _ ↦ σ i) T
        (fun t _ ↦ g t) X) ∧
      ∀ t i, HasLaw (fun ω ↦ X t ω i)
        (gaussianReal (g t i) (σ i ^ 2 * ((t : ℝ) ^ (2 * H) / (2 * H))).toNNReal) μ := by
  have := Fintype.ofFinite ι
  have hL : IsLipschitzCoeff (ι := ι) (J := Unit) (fun _ _ ↦ 0) (fun _ _ i _ ↦ σ i) := by
    intro T
    set c : ι → Unit → ℝ := fun i _ ↦ σ i with hc
    exact ⟨‖c‖₊, ⟨measurable_const, measurable_const, fun _ _ ↦ LipschitzWith.const' _,
      fun _ _ ↦ LipschitzWith.const' _, fun _ _ ↦ by simp, fun _ _ ↦ le_rfl⟩⟩
  have hK := isVolterraKernel_rpow hH hH2
  obtain ⟨X, hX, -⟩ := exists_isVolterraSolution_of_isLipschitzCoeff hB hBc h0 hK hL hg
  refine ⟨X, hX, fun t i ↦ ?_⟩
  have h := (hX t).hasLaw_of_const hBc hK.measurable le_rfl i
  rwa [integral_sq_rpow_kernel hH t] at h

end MathFinLib.FilteredIto
