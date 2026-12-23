/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.DoleansMeasure
public import MathFinLib.Probability.Martingales.StochasticIntegral
public import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale

/-!
# The integral against a finite-variation process

For a continuous adapted process `F` with paths of locally bounded variation, started at `0`, and
a predictable `H` bounded on bounded time intervals, `∫₀ᵗ H dF` is defined path by path as the
difference of the Lebesgue–Stieltjes integrals against the total variation `V` of `F` and against
`V − F`. Any other way of writing `F` as a difference of increasing processes gives the same
integral. It is linear in `H`, adapted, continuous in `t`, of locally bounded variation, equal to
the elementary integral on simple integrands, and continuous under dominated convergence.

## Main definitions

* `IsIncreasingProcess.pathIntegral`: `∫ H(s, ω) dA_s(ω)` over `(0, t]`.
* `IsFiniteVariationProcess`: continuous, adapted, of locally bounded variation, started at `0`.
* `IsFiniteVariationProcess.integral`: the pathwise integral `∫₀ᵗ H dF`.

## Main results

* `IsFiniteVariationProcess.integral_eq_sub`: independence of the decomposition of `F`.
* `IsFiniteVariationProcess.integral_simple`: on simple integrands it is the elementary sum.
* `IsFiniteVariationProcess.tendsto_measure_integral_sub`: dominated convergence, uniformly on
  `[0, T]` in probability.

## References

* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], IV.1

## Tags

finite variation, Lebesgue–Stieltjes integral, semimartingale, predictable integrand, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B C F : ℝ≥0 → Ω → ℝ} {H G : ℝ≥0 × Ω → ℝ}

/-- `H` is bounded on every bounded time interval along the path `ω`. -/
def IsPathBounded (H : ℝ≥0 × Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T : ℝ≥0, ∃ c : ℝ, ∀ s ∈ Ioc 0 T, |H (s, ω)| ≤ c

theorem IsPathBounded.add {ω : Ω} (hH : IsPathBounded H ω) (hG : IsPathBounded G ω) :
    IsPathBounded (H + G) ω := fun T ↦ by
  obtain ⟨c, hc⟩ := hH T
  obtain ⟨c', hc'⟩ := hG T
  exact ⟨c + c', fun s hs ↦ (abs_add_le _ _).trans (add_le_add (hc s hs) (hc' s hs))⟩

/-- A locally bounded integrand is bounded on bounded time intervals along almost every path. -/
theorem IsLocallyBounded.ae_isPathBounded (hH : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, IsPathBounded H ω := by
  obtain ⟨ρ, c, hρ, hb⟩ := hH
  filter_upwards [hρ.tendsto_top] with ω hω T
  obtain ⟨n, hn⟩ := (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
  exact ⟨c n, fun s hs ↦ hb n ω s hs.1 ((WithTop.coe_le_coe.2 hs.2).trans hn.le)⟩

namespace IsIncreasingProcess

variable (hA : IsIncreasingProcess 𝓕 A)

include hA

theorem add (hB : IsIncreasingProcess 𝓕 B) : IsIncreasingProcess 𝓕 (A + B) where
  adapted := hA.adapted.add hB.adapted
  continuous ω := (hA.continuous ω).add (hB.continuous ω)
  zero ω := by simp [hA.zero, hB.zero]
  mono ω := (hA.mono ω).add (hB.mono ω)

theorem pathMeasure_singleton (T : ℝ≥0) (ω : Ω) (x : ℝ≥0) : hA.pathMeasure T ω {x} = 0 := by
  have hc : Continuous (hA.pathStieltjes T ω) :=
    (hA.continuous ω).comp (continuous_id.min continuous_const)
  have h : Function.leftLim (hA.pathStieltjes T ω) x = hA.pathStieltjes T ω x := by
    rcases eq_or_neBot (𝓝[<] x) with hx | hx
    · exact leftLim_eq_of_eq_bot _ hx
    · have := hx
      exact leftLim_eq_of_tendsto hc.continuousWithinAt
  rw [pathMeasure, StieltjesFunction.measure_singleton, h, sub_self, ENNReal.ofReal_zero]

/-- The measure `dA` on `(0, t]` is the restriction of the one on `(0, T]`. -/
theorem pathMeasure_eq_restrict {t T : ℝ≥0} (htT : t ≤ T) (ω : Ω) :
    hA.pathMeasure t ω = (hA.pathMeasure T ω).restrict (Iic t) := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, hA.pathMeasure_Iic,
    hA.pathMeasure_Iic]
  rw [min_eq_left ((min_le_right x t).trans htT)]

theorem ae_mem_Ioc_pathMeasure (t : ℝ≥0) (ω : Ω) : ∀ᵐ s ∂hA.pathMeasure t ω, s ∈ Ioc 0 t := by
  have h0 : ∀ᵐ s ∂hA.pathMeasure t ω, s ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (hA.pathMeasure_singleton t ω 0)
  have ht : ∀ᵐ s ∂hA.pathMeasure t ω, s ∈ Iic t := by
    rw [hA.pathMeasure_eq_restrict le_rfl]
    exact ae_restrict_mem measurableSet_Iic
  filter_upwards [h0, ht] with s h1 h2
  exact ⟨pos_iff_ne_zero.2 h1, h2⟩

/-- `∫ H(s, ω) dA_s(ω)` over `(0, t]`. -/
noncomputable def pathIntegral (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s, H (s, ω) ∂hA.pathMeasure t ω

theorem integrable_pathMeasure (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) (t : ℝ≥0) :
    Integrable (fun s ↦ H (s, ω)) (hA.pathMeasure t ω) := by
  obtain ⟨c, hc⟩ := hb t
  have hm : StronglyMeasurable fun s ↦ H (s, ω) :=
    (hH.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right
  exact Integrable.of_bound hm.aestronglyMeasurable c
    ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ hc s hs)

theorem pathIntegral_zero (H : ℝ≥0 × Ω → ℝ) (ω : Ω) : hA.pathIntegral H 0 ω = 0 := by
  have h : hA.pathMeasure 0 ω = 0 := by
    rw [← Measure.measure_univ_eq_zero, hA.pathMeasure_univ, hA.zero, ENNReal.ofReal_zero]
  rw [pathIntegral, h, integral_zero_measure]

theorem stronglyAdapted_pathIntegral (hH : StronglyMeasurable[𝓕.predictable] H) :
    StronglyAdapted 𝓕 (hA.pathIntegral H) := fun t ↦ by
  -- the process frozen at `t`, as an increasing process over the single σ-algebra `𝓕 t`
  have hB : @IsIncreasingProcess Ω (𝓕 t) (Filtration.const ℝ≥0 (𝓕 t) le_rfl)
      fun s ω ↦ A (min s t) ω :=
    @IsIncreasingProcess.mk Ω (𝓕 t) (Filtration.const ℝ≥0 (𝓕 t) le_rfl) _
      (fun s ↦ (hA.adapted (min s t)).mono (𝓕.mono (min_le_right s t)))
      (fun ω ↦ (hA.continuous ω).comp (continuous_id.min continuous_const))
      (fun ω ↦ by simp only [zero_min, hA.zero])
      (fun ω _ _ h ↦ hA.mono ω (min_le_min h le_rfl))
  set K := @unitKernel Ω (𝓕 t) _ _ hB t with hK
  have hKf : @IsFiniteKernel Ω ℝ≥0 (𝓕 t) _ K := by
    rw [hK]
    infer_instance
  have hprog : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
      fun p : Iic t × Ω ↦ H (p.1, p.2) :=
    (show IsStronglyPredictable 𝓕 (Function.curry H) from hH).isStronglyProgressive t
  have hH' : StronglyMeasurable[(𝓕 t).prod inferInstance]
      fun q : Ω × ℝ≥0 ↦ H (min q.2 t, q.1) := by
    let : MeasurableSpace Ω := 𝓕 t
    exact hprog.comp_measurable (g := fun q : Ω × ℝ≥0 ↦
        ((⟨min q.2 t, min_le_right _ _⟩ : Iic t), q.1))
      (((measurable_snd.min measurable_const).subtype_mk).prodMk measurable_fst)
  have hint : StronglyMeasurable[𝓕 t] fun ω ↦ ∫ s, H (min s t, ω) ∂K ω := by
    let : MeasurableSpace Ω := 𝓕 t
    exact hH'.integral_kernel_prod_right'
  have hmass : Measurable[𝓕 t] (mass (fun s ω ↦ A (min s t) ω) t) := by
    refine measurable_const.add (Measurable.ennreal_ofReal ?_)
    exact ((hA.adapted (min t t)).mono (𝓕.mono (min_le_right t t))).measurable
  have e : hA.pathIntegral H t = fun ω ↦ (mass (fun s ω ↦ A (min s t) ω) t ω).toReal
      * ∫ s, H (min s t, ω) ∂K ω := by
    funext ω
    have hμ : @pathMeasure Ω (𝓕 t) _ _ hB t ω = hA.pathMeasure t ω := by
      refine Measure.ext_of_Iic _ _ fun x ↦ ?_
      rw [@pathMeasure_Iic Ω (𝓕 t) _ _ hB, hA.pathMeasure_Iic, min_assoc, min_self]
    have hKω : K ω = (mass (fun s ω ↦ A (min s t) ω) t ω)⁻¹ • hA.pathMeasure t ω := by
      rw [← hμ]
      rfl
    rw [hKω, integral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.toReal_inv,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨mass_ne_zero t ω, mass_ne_top t ω⟩), one_mul]
    refine integral_congr_ae ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ ?_)
    change H (s, ω) = H (min s t, ω)
    rw [min_eq_left hs.2]
  rw [e]
  exact hmass.ennreal_toReal.stronglyMeasurable.mul hint

/-- Along a path on which `H` is bounded on bounded intervals the integral is continuous. -/
theorem continuous_pathIntegral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) : Continuous fun t ↦ hA.pathIntegral H t ω := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hc := continuous_setIntegral_Iic (hA.pathMeasure_singleton (x + 1) ω)
    (hA.integrable_pathMeasure hH hb (x + 1))
  refine hc.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one x)] with t ht
  rw [pathIntegral, hA.pathMeasure_eq_restrict (le_of_lt ht)]

/-- The integral of a nonnegative integrand is nondecreasing. -/
theorem monotone_pathIntegral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) (h0 : ∀ z, 0 ≤ H z) : Monotone fun t ↦ hA.pathIntegral H t ω := by
  intro s t hst
  change ∫ u, H (u, ω) ∂hA.pathMeasure s ω ≤ ∫ u, H (u, ω) ∂hA.pathMeasure t ω
  rw [hA.pathMeasure_eq_restrict hst]
  exact setIntegral_le_integral (hA.integrable_pathMeasure hH hb t) (.of_forall fun _ ↦ h0 _)

theorem pathMeasure_add (hB : IsIncreasingProcess 𝓕 B) (t : ℝ≥0) (ω : Ω) :
    (hA.add hB).pathMeasure t ω = hA.pathMeasure t ω + hB.pathMeasure t ω := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [add_apply, pathMeasure_Iic, hA.pathMeasure_Iic, hB.pathMeasure_Iic]
  exact ENNReal.ofReal_add ((hA.zero ω).symm.trans_le (hA.mono ω zero_le))
    ((hB.zero ω).symm.trans_le (hB.mono ω zero_le))

/-- On a band `(a, b]` the integral is the increment of `A`. -/
theorem pathIntegral_band (a b : ℝ≥0) (hab : a ≤ b) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    ∫ s, (Ioc a b).indicator (fun _ ↦ c) s ∂hA.pathMeasure t ω
      = c * (A (min b t) ω - A (min a t) ω) := by
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_def, hA.pathMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hA.mono ω (min_le_min hab le_rfl))), smul_eq_mul,
    mul_comm]

end IsIncreasingProcess

/-- A continuous adapted process with paths of locally bounded variation, started at `0`. -/
structure IsFiniteVariationProcess (𝓕 : Filtration ℝ≥0 mΩ) (F : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 F
  continuous : ∀ ω, Continuous fun t ↦ F t ω
  zero : ∀ ω, F 0 ω = 0
  boundedVariation : ∀ ω, LocallyBoundedVariationOn (fun t ↦ F t ω) univ

theorem IsIncreasingProcess.isFiniteVariationProcess_sub (hB : IsIncreasingProcess 𝓕 B)
    (hC : IsIncreasingProcess 𝓕 C) : IsFiniteVariationProcess 𝓕 (B - C) where
  adapted := hB.adapted.sub hC.adapted
  continuous ω := (hB.continuous ω).sub (hC.continuous ω)
  zero ω := by simp [hB.zero, hC.zero]
  boundedVariation ω := locallyBoundedVariationOn_sub
    ((hB.mono ω).monotoneOn _).locallyBoundedVariationOn
    ((hC.mono ω).monotoneOn _).locallyBoundedVariationOn

namespace IsFiniteVariationProcess

variable (hF : IsFiniteVariationProcess 𝓕 F)

include hF

/-- The total variation of `F` is an increasing process. -/
theorem variation : IsIncreasingProcess 𝓕 (variationProcess F 0) where
  adapted _ := (hF.adapted.measurable_variationProcess_of_continuous (a := 0)
    (fun ω ↦ (hF.continuous ω).continuousOn) (zero_le)).stronglyMeasurable
  continuous ω :=
    continuous_variationOnFromTo_of_continuous (hF.continuous ω) (hF.boundedVariation ω)
  zero _ := variationOnFromTo.self _ _ _
  mono ω := monotoneOn_univ.1
    (variationOnFromTo.monotoneOn (hF.boundedVariation ω) (mem_univ 0))

/-- The variation minus `F` is an increasing process. -/
theorem variationSub : IsIncreasingProcess 𝓕 (variationProcess F 0 - F) where
  adapted := hF.variation.adapted.sub hF.adapted
  continuous ω := (hF.variation.continuous ω).sub (hF.continuous ω)
  zero ω := by simp [hF.variation.zero, hF.zero]
  mono ω := monotoneOn_univ.1
    (variationOnFromTo.sub_self_monotoneOn (hF.boundedVariation ω) (mem_univ 0))

/-- **The integral `∫₀ᵗ H dF`**, path by path. -/
noncomputable def integral (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hF.variation.pathIntegral H t ω - hF.variationSub.pathIntegral H t ω

/-- **The integral does not depend on how `F` is written** as a difference of increasing
processes. -/
theorem integral_eq_sub (hB : IsIncreasingProcess 𝓕 B) (hC : IsIncreasingProcess 𝓕 C)
    (h : ∀ ω t, F t ω = B t ω - C t ω) (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) (t : ℝ≥0) :
    hF.integral H t ω = hB.pathIntegral H t ω - hC.pathIntegral H t ω := by
  have hm : hF.variation.pathMeasure t ω + hC.pathMeasure t ω
      = hF.variationSub.pathMeasure t ω + hB.pathMeasure t ω := by
    rw [← hF.variation.pathMeasure_add hC, ← hF.variationSub.pathMeasure_add hB]
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [IsIncreasingProcess.pathMeasure_Iic, IsIncreasingProcess.pathMeasure_Iic]
    congr 1
    simp only [Pi.add_apply, Pi.sub_apply, h]
    ring
  have e := congrArg (fun μ : Measure ℝ≥0 ↦ ∫ s, H (s, ω) ∂μ) hm
  rw [integral_add_measure (hF.variation.integrable_pathMeasure hH hb t)
      (hC.integrable_pathMeasure hH hb t),
    integral_add_measure (hF.variationSub.integrable_pathMeasure hH hb t)
      (hB.integrable_pathMeasure hH hb t)] at e
  simp only [integral, IsIncreasingProcess.pathIntegral]
  linarith

theorem stronglyAdapted_integral (hH : StronglyMeasurable[𝓕.predictable] H) :
    StronglyAdapted 𝓕 (hF.integral H) := fun t ↦
  (hF.variation.stronglyAdapted_pathIntegral hH t).sub
    (hF.variationSub.stronglyAdapted_pathIntegral hH t)

theorem continuous_integral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) : Continuous fun t ↦ hF.integral H t ω :=
  (hF.variation.continuous_pathIntegral hH hb).sub (hF.variationSub.continuous_pathIntegral hH hb)

theorem integral_zero (H : ℝ≥0 × Ω → ℝ) (ω : Ω) : hF.integral H 0 ω = 0 := by
  rw [integral, hF.variation.pathIntegral_zero, hF.variationSub.pathIntegral_zero, sub_zero]

theorem integral_add (hH : StronglyMeasurable[𝓕.predictable] H)
    (hG : StronglyMeasurable[𝓕.predictable] G) {ω : Ω} (hb : IsPathBounded H ω)
    (hb' : IsPathBounded G ω) (t : ℝ≥0) :
    hF.integral (H + G) t ω = hF.integral H t ω + hF.integral G t ω := by
  simp only [integral, IsIncreasingProcess.pathIntegral, Pi.add_apply]
  rw [MeasureTheory.integral_add (hF.variation.integrable_pathMeasure hH hb t)
      (hF.variation.integrable_pathMeasure hG hb' t),
    MeasureTheory.integral_add (hF.variationSub.integrable_pathMeasure hH hb t)
      (hF.variationSub.integrable_pathMeasure hG hb' t)]
  ring

theorem integral_smul (a : ℝ) (H : ℝ≥0 × Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    hF.integral (a • H) t ω = a * hF.integral H t ω := by
  simp only [integral, IsIncreasingProcess.pathIntegral, Pi.smul_apply, smul_eq_mul,
    integral_const_mul, mul_sub]

/-- The integral has paths of locally bounded variation. -/
theorem locallyBoundedVariationOn_integral (hH : StronglyMeasurable[𝓕.predictable] H) {ω : Ω}
    (hb : IsPathBounded H ω) : LocallyBoundedVariationOn (fun t ↦ hF.integral H t ω) univ := by
  set Hp : ℝ≥0 × Ω → ℝ := fun z ↦ max (H z) 0 with hHp
  set Hm : ℝ≥0 × Ω → ℝ := fun z ↦ max (-H z) 0 with hHm
  have hp : StronglyMeasurable[𝓕.predictable] Hp :=
    (continuous_id.max continuous_const).comp_stronglyMeasurable hH
  have hm : StronglyMeasurable[𝓕.predictable] Hm :=
    (continuous_neg.max continuous_const).comp_stronglyMeasurable hH
  have hbp : IsPathBounded Hp ω := fun T ↦ (hb T).imp fun c hc s hs ↦ by
    rw [hHp, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hc s hs)) ((abs_nonneg _).trans (hc s hs))
  have hbm : IsPathBounded Hm ω := fun T ↦ (hb T).imp fun c hc s hs ↦ by
    rw [hHm, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hc s hs)) ((abs_nonneg _).trans (hc s hs))
  have hmono {D : ℝ≥0 → Ω → ℝ} (hD : IsIncreasingProcess 𝓕 D) {K : ℝ≥0 × Ω → ℝ}
      (hK : StronglyMeasurable[𝓕.predictable] K) (hbK : IsPathBounded K ω) (h0 : ∀ z, 0 ≤ K z) :
      LocallyBoundedVariationOn (fun t ↦ hD.pathIntegral K t ω) univ :=
    ((hD.monotone_pathIntegral hK hbK h0).monotoneOn _).locallyBoundedVariationOn
  have hsplit : H = Hp - Hm := by
    funext z
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have e : (fun t ↦ hF.integral H t ω)
      = fun t ↦ (hF.variation.pathIntegral Hp t ω - hF.variation.pathIntegral Hm t ω)
        - (hF.variationSub.pathIntegral Hp t ω - hF.variationSub.pathIntegral Hm t ω) := by
    funext t
    have h {D : ℝ≥0 → Ω → ℝ} (hD : IsIncreasingProcess 𝓕 D) :
        hD.pathIntegral H t ω = hD.pathIntegral Hp t ω - hD.pathIntegral Hm t ω := by
      simp only [IsIncreasingProcess.pathIntegral]
      rw [← MeasureTheory.integral_sub (hD.integrable_pathMeasure hp hbp t)
        (hD.integrable_pathMeasure hm hbm t)]
      exact integral_congr_ae (.of_forall fun s ↦ congrFun hsplit (s, ω))
    rw [integral, h hF.variation, h hF.variationSub]
  rw [e]
  exact locallyBoundedVariationOn_sub
    (locallyBoundedVariationOn_sub
      (hmono hF.variation hp hbp fun _ ↦ le_max_right _ _)
      (hmono hF.variation hm hbm fun _ ↦ le_max_right _ _))
    (locallyBoundedVariationOn_sub
      (hmono hF.variationSub hp hbp fun _ ↦ le_max_right _ _)
      (hmono hF.variationSub hm hbm fun _ ↦ le_max_right _ _))

/-- On a simple integrand the integral is the elementary sum. -/
theorem integral_simple (V : SimpleProcess ℝ 𝓕) (t : ℝ≥0) (ω : Ω) :
    hF.integral (Function.uncurry ⇑V) t ω
      = SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V F t ω := by
  have h {D : ℝ≥0 → Ω → ℝ} (hD : IsIncreasingProcess 𝓕 D) :
      hD.pathIntegral (Function.uncurry ⇑V) t ω
        = ∑ p ∈ V.value.support, V.value p ω * (D (min p.2 t) ω - D (min p.1 t) ω) := by
    have e : (fun s ↦ Function.uncurry ⇑V (s, ω)) =ᵐ[hD.pathMeasure t ω]
        fun s ↦ ∑ p ∈ V.value.support, (Ioc p.1 p.2).indicator (fun _ ↦ V.value p ω) s := by
      filter_upwards [hD.ae_mem_Ioc_pathMeasure t ω] with s hs
      have h0 : s ∉ ({⊥} : Set ℝ≥0) := fun h ↦ hs.1.ne' h
      rw [Function.uncurry_apply_pair, SimpleProcess.apply_eq, indicator_of_notMem h0, zero_add]
      rfl
    have hi (p : ℝ≥0 × ℝ≥0) : Integrable
        ((Ioc p.1 p.2).indicator fun _ ↦ V.value p ω) (hD.pathMeasure t ω) :=
      (integrable_const _).indicator measurableSet_Ioc
    rw [IsIncreasingProcess.pathIntegral, integral_congr_ae e, integral_finsetSum _ fun p _ ↦ hi p]
    exact Finset.sum_congr rfl fun p hp ↦
      hD.pathIntegral_band p.1 p.2 (V.le_of_mem_support_value p hp) _ t ω
  rw [integral, h hF.variation, h hF.variationSub, simpleIntegral_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- **Dominated convergence** for the pathwise integral, uniformly on `[0, T]` in probability. -/
theorem tendsto_measure_integral_sub [IsFiniteMeasure P] {Hk : ℕ → ℝ≥0 × Ω → ℝ}
    (hHk : ∀ k, StronglyMeasurable[𝓕.predictable] (Hk k))
    (hH : StronglyMeasurable[𝓕.predictable] H) {ρ : ℕ → Ω → WithTop ℝ≥0} {c : ℕ → ℝ}
    (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hbk : ∀ k n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |Hk k (t, ω)| ≤ c n)
    (hb : ∀ n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |H (t, ω)| ≤ c n)
    (hlim : ∀ ω (t : ℝ≥0), 0 < t → Tendsto (fun k ↦ Hk k (t, ω)) atTop (𝓝 (H (t, ω))))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ∃ t ≤ T, ε ≤ |hF.integral (Hk k) t ω - hF.integral H t ω|}) atTop
      (𝓝 0) := by
  set D : ℕ → ℝ≥0 × Ω → ℝ := fun k z ↦ |Hk k z - H z| with hD
  have hDm (k : ℕ) : StronglyMeasurable[𝓕.predictable] (D k) :=
    continuous_abs.comp_stronglyMeasurable ((hHk k).sub hH)
  set Y : ℕ → Ω → ℝ := fun k ω ↦
    hF.variation.pathIntegral (D k) T ω + hF.variationSub.pathIntegral (D k) T ω with hY
  have hYm (k : ℕ) : StronglyMeasurable (Y k) :=
    (((hF.variation.stronglyAdapted_pathIntegral (hDm k)) T).mono (𝓕.le T)).add
      (((hF.variationSub.stronglyAdapted_pathIntegral (hDm k)) T).mono (𝓕.le T))
  have hbounds : ∀ᵐ ω ∂P, ∃ C : ℝ, (∀ k, ∀ s ∈ Ioc 0 T, |Hk k (s, ω)| ≤ C)
      ∧ ∀ s ∈ Ioc 0 T, |H (s, ω)| ≤ C := by
    filter_upwards [hρ.tendsto_top] with ω hω
    obtain ⟨n, hn⟩ := (hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
    have hle (s : ℝ≥0) (hs : s ∈ Ioc 0 T) : (s : WithTop ℝ≥0) ≤ ρ n ω :=
      (WithTop.coe_le_coe.2 hs.2).trans hn.le
    exact ⟨c n, fun k s hs ↦ hbk k n ω s hs.1 (hle s hs), fun s hs ↦ hb n ω s hs.1 (hle s hs)⟩
  have hYlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k ω) atTop (𝓝 0) := by
    filter_upwards [hbounds] with ω ⟨C, h1, h2⟩
    have h {E : ℝ≥0 → Ω → ℝ} (hE : IsIncreasingProcess 𝓕 E) :
        Tendsto (fun k ↦ hE.pathIntegral (D k) T ω) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := hE.pathMeasure T ω)
        (F := fun k s ↦ D k (s, ω)) (f := fun _ ↦ 0) (fun _ ↦ C + C)
        (fun k ↦ ((hDm k).mono 𝓕.predictable_le_prod).comp_measurable
          measurable_prodMk_right |>.aestronglyMeasurable) (integrable_const _)
        (fun k ↦ (hE.ae_mem_Ioc_pathMeasure T ω).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, hD, abs_abs]
          exact (abs_sub _ _).trans (add_le_add (h1 k s hs) (h2 s hs)))
        ((hE.ae_mem_Ioc_pathMeasure T ω).mono fun s hs ↦ by
          have h := ((hlim ω s hs.1).sub_const (H (s, ω))).abs
          rwa [sub_self, abs_zero] at h)
      rw [MeasureTheory.integral_zero] at this
      exact this
    have := (h hF.variation).add (h hF.variationSub)
    rwa [add_zero] at this
  have hm := tendstoInMeasure_of_tendsto_ae (fun k ↦ (hYm k).aestronglyMeasurable) hYlim
  have h0 := tendstoInMeasure_iff_norm.1 hm ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun k ↦ measure_mono_ae ?_
  filter_upwards [hbounds] with ω ⟨C, h1, h2⟩
  rintro ⟨t, htT, ht⟩
  have key {E : ℝ≥0 → Ω → ℝ} (hE : IsIncreasingProcess 𝓕 E) :
      |hE.pathIntegral (Hk k) t ω - hE.pathIntegral H t ω| ≤ hE.pathIntegral (D k) T ω := by
    have hi {K : ℝ≥0 × Ω → ℝ} (hK : StronglyMeasurable[𝓕.predictable] K)
        (h : ∀ s ∈ Ioc 0 T, |K (s, ω)| ≤ C) :
        Integrable (fun s ↦ K (s, ω)) (hE.pathMeasure T ω) :=
      Integrable.of_bound ((hK.mono 𝓕.predictable_le_prod).comp_measurable
        measurable_prodMk_right).aestronglyMeasurable C
        ((hE.ae_mem_Ioc_pathMeasure T ω).mono h)
    have hik := hi (hHk k) (h1 k)
    have hiH := hi hH h2
    simp only [IsIncreasingProcess.pathIntegral]
    rw [hE.pathMeasure_eq_restrict htT, ← MeasureTheory.integral_sub hik.restrict hiH.restrict]
    exact (abs_integral_le_integral_abs).trans (setIntegral_le_integral (hik.sub hiH).abs
      (.of_forall fun _ ↦ abs_nonneg _))
  change ε ≤ ‖Y k ω - 0‖
  rw [sub_zero]
  refine le_trans (ht.trans ?_) (le_abs_self _)
  have e : hF.integral (Hk k) t ω - hF.integral H t ω
      = (hF.variation.pathIntegral (Hk k) t ω - hF.variation.pathIntegral H t ω)
        - (hF.variationSub.pathIntegral (Hk k) t ω - hF.variationSub.pathIntegral H t ω) := by
    simp only [integral]
    ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (key hF.variation) (key hF.variationSub))

end IsFiniteVariationProcess

end MathFinLib
