/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralFiltration
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralGaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Wiener integrals over a common horizon

The Wiener integral `∫₀ᵗ f dB` of a kernel on `(0, t]` is the Wiener integral on a longer horizon
`T` of the kernel cut off at `t`:
`wienerIntegralLp T (𝟙_{(0,t]} f) = wienerIntegralLp t (f|_{(0,t]})`.
On one horizon every finite family of Wiener integrals is jointly Gaussian, so a stochastic
process of integrals over varying upper limits is a Gaussian process.

## Main definitions

* `MathFinLib.WienerCut.kernelCut`: multiplication of a kernel in `L²((0, T])` by `𝟙_{(0, t]}`.

## Main results

* `MathFinLib.WienerCut.wienerIntegralLp_kernelCut`: the integral of the cut kernel is the integral
  of the restriction, `∫₀ᵀ 𝟙_{(0,t]} f dB = ∫₀ᵗ f dB`.
* `MathFinLib.WienerCut.hasGaussianLaw_wienerIntegralLp`: finitely many Wiener integrals over one
  horizon are jointly Gaussian.

## Source

The joint Gaussianity of a family of Wiener integrals is Anoop R. Menon's
`wiener_family_gaussian`, from MindFormal (commit `f21542b`,
`MindFormal/Tools/ReflectedOU/WienerFamily.lean`, Apache-2.0), restated for finite families; the
cut-off identity replaces MindFormal's identification through its own Itô filtration and is new.

## References

* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/ReflectedOU/WienerFamily.lean`

## Tags

Wiener integral, Gaussian process, deterministic integrand, MSC 60H05, MSC 60G15
-/

@[expose] public section

namespace MathFinLib.WienerCut

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open WienerIntegralL2

variable {t T : ℝ≥0}

/-- **Cutting a kernel off at `t`**: the continuous linear map `f ↦ 𝟙_{(0, t]} f` on
`L²((0, T])`. -/
noncomputable def kernelCut (t : ℝ≥0) {T : ℝ≥0} :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet).toLp _
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp g).indicator
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet),
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).indicator
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet).toLp _)
            (((Lp.memLp g).indicator
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet).toLp _)]
          with x h1 h2 h3 h4 h5
        rw [h5, Pi.add_apply, h2, h3, h1]
        by_cases hx : x ∈ Ioc (0 : ℝ) t
        · simp only [Set.indicator_of_mem hx]
          exact h4
        · simp [hx]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c (((Lp.memLp f).indicator
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet).toLp _)]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h4, Pi.smul_apply, h2, h1]
        by_cases hx : x ∈ Ioc (0 : ℝ) t <;> simp [hx, h3] }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le _
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet)

lemma kernelCut_coeFn (t : ℝ≥0) {T : ℝ≥0} (f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    kernelCut t f =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] (Ioc (0 : ℝ) t).indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (t : ℝ))).nullMeasurableSet)

/-- The step `(s ∧ t, u ∧ t]` of a step `(s, u]`, as a step of the longer horizon `T`. -/
def stepClipT (htT : t ≤ T) (i : StepIndex T) : StepIndex T :=
  ⟨(min i.1.1 t, min i.1.2 t), min_le_min_right _ i.2.1, (min_le_right _ _).trans htT⟩

lemma kernelCut_stepIndicatorLp (htT : t ≤ T) (i : StepIndex T) :
    kernelCut t (stepIndicatorLp T i) = stepIndicatorLp T (stepClipT htT i) := by
  classical
  refine Lp.ext ?_
  have h2 : (stepIndicatorLp T i : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)]
      (i.interval).indicator fun _ ↦ (1 : ℝ) := indicatorConstLp_coeFn
  have h3 : (stepIndicatorLp T (stepClipT htT i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) T)]
      ((stepClipT htT i).interval).indicator fun _ ↦ (1 : ℝ) := indicatorConstLp_coeFn
  filter_upwards [kernelCut_coeFn t (stepIndicatorLp T i), h2, h3] with x h1 h2 h3
  have hiff : (x ∈ Ioc (0 : ℝ) t ∧ x ∈ i.interval) ↔ x ∈ (stepClipT htT i).interval := by
    simp only [StepIndex.interval, StepIndex.lo, StepIndex.hi, stepClipT, mem_Ioc, NNReal.coe_min,
      min_lt_iff, le_min_iff]
    constructor
    · rintro ⟨⟨_, ht⟩, hl, hh⟩
      exact ⟨Or.inl hl, hh, ht⟩
    · rintro ⟨hl | hl, hh, ht⟩
      · exact ⟨⟨i.1.1.coe_nonneg.trans_lt hl, ht⟩, hl, hh⟩
      · exact absurd ht (not_le.2 hl)
  rw [h1, h3, Set.indicator_apply, Set.indicator_apply, h2]
  by_cases hc : x ∈ (stepClipT htT i).interval
  · obtain ⟨ha, hb⟩ := hiff.2 hc
    simp [hc, ha, hb]
  · by_cases ha : x ∈ Ioc (0 : ℝ) t
    · have hb : x ∉ i.interval := fun hb ↦ hc (hiff.1 ⟨ha, hb⟩)
      simp [hc, ha, hb]
    · simp [hc, ha]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The integral of a cut-off kernel is the integral on the shorter horizon.**
`∫₀ᵀ 𝟙_{(0,t]} f dB = ∫₀ᵗ f dB`, both sides being Wiener integrals. The two sides are continuous
linear in `f` and agree on step indicators, where both are the Brownian increment between the
clipped endpoints. -/
theorem wienerIntegralLp_kernelCut (hB : IsPreBrownianReal B μ) (htT : t ≤ T)
    (f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    wienerIntegralLp B hB T (kernelCut t f) = wienerIntegralLp B hB t (kernelRestrict htT f) := by
  have hcl : IsClosed {f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T)) |
      wienerIntegralLp B hB T (kernelCut t f) =
        wienerIntegralLp B hB t (kernelRestrict htT f)} :=
    isClosed_eq ((wienerIntegralLp B hB T).continuous.comp (kernelCut t).continuous)
      ((wienerIntegralLp B hB t).continuous.comp (kernelRestrict htT).continuous)
  refine (stepAssembly_denseRange T).induction_on (p := fun f ↦
    wienerIntegralLp B hB T (kernelCut t f) =
      wienerIntegralLp B hB t (kernelRestrict htT f)) f hcl fun x ↦ ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [hx, hy]
  | single i a =>
    rw [stepAssembly, Finsupp.linearCombination_single, map_smul, map_smul, map_smul, map_smul,
      kernelCut_stepIndicatorLp htT, kernelRestrict_stepIndicatorLp, wienerIntegralLp_stepIndicator,
      wienerIntegralLp_stepIndicator]
    rfl

/-- **Finitely many Wiener integrals over one horizon are jointly Gaussian.** -/
theorem hasGaussianLaw_wienerIntegralLp (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    {A : Type*} [Finite A] (f : A → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    HasGaussianLaw (fun ω (a : A) ↦ wienerIntegralLp B hB T (f a) ω) μ := by
  classical
  have := Fintype.ofFinite A
  let F := wienerIntegralLp B hB T
  let X : Ω → A → ℝ := fun ω a ↦ F (f a) ω
  have hm : AEMeasurable X μ := AEMeasurable.of_eval fun a ↦
    (Lp.aestronglyMeasurable (F (f a))).aemeasurable
  refine ⟨hm, isGaussian_of_isGaussian_map (fun L ↦ ?_)⟩
  let c : A → ℝ := fun a ↦ L (Pi.single a 1)
  let g := ∑ a : A, c a • f a
  have he : (fun ω ↦ L (X ω)) =ᵐ[μ] ⇑(F g) := by
    have hsum : F g = ∑ a : A, c a • F (f a) := by simp [g]
    rw [hsum]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun a : A ↦ c a • F (f a)),
      ae_all_iff.mpr (fun a : A ↦ Lp.coeFn_smul (c a) (F (f a)))] with ω hs hc
    rw [hs]
    change L (fun a : A ↦ F (f a) ω) = _
    calc
      _ = ∑ a : A, F (f a) ω • L (fun b ↦ if a = b then 1 else 0) :=
        L.toLinearMap.pi_apply_eq_sum_univ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hc a]
        simp only [Pi.smul_apply, smul_eq_mul, c]
        have hb : (fun b : A ↦ if a = b then (1 : ℝ) else 0) = Pi.single a 1 := by
          ext b
          simp [Pi.single_apply, eq_comm]
        rw [hb, mul_comm]
  have hg : HasGaussianLaw (F g) μ :=
    ⟨(Lp.aestronglyMeasurable _).aemeasurable, by
      change IsGaussian (μ.map (wienerIntegralLp B hB T g))
      rw [wienerIntegralLp_map_eq_gaussianReal hB T g]
      infer_instance⟩
  have hh := hg.congr he.symm
  change IsGaussian ((μ.map X).map L)
  rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hm]
  exact hh.isGaussian_map

end MathFinLib.WienerCut
