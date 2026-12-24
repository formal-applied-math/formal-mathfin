/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.Auxiliary.Adapted
public import MathFinLib.Probability.Martingales.LocalBracket
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableProcess
public import MathFinLib.Probability.Martingales.SemimartingaleIntegral

/-!
# Integrals of optional processes along paths of finite variation

Let `A` be a càdlàg process of finite variation. The library integrates predictable processes with
respect to `A` path by path (`IsCadlagFiniteVariation.integral`). For a predictable integrand the
integral is adapted. The theorem of Girsanov and Meyer needs the integrand `1 / Z` for a density
process `Z` with jumps, which is not predictable. Along a path the integral makes sense for every
measurable integrand, and this file supplies what is then missing.

* If the integrand `H` is progressively measurable and bounded on every bounded time interval along
  each path, then `∫ H dA` is again a càdlàg adapted process of finite variation
  (`IsCadlagFiniteVariation.isCadlagFiniteVariation_integral`). An optional process, for example a
  càdlàg adapted one, is progressively measurable.
* The rules of the calculus hold path by path for measurable integrands: `∫ G d(∫ H dA) = ∫ G H dA`
  (`IsCadlagFiniteVariation.integral_integral`), linearity, and `Δ(∫ H dA) = H ΔA`.
* An integrand which vanishes outside countably many times gives the sum of its values times the
  jumps of `A` (`IsCadlagFiniteVariation.hasSum_integral_of_countable`).

The measurable case follows from the predictable one: a single path is a process on a space with one
point, where every measurable integrand is predictable.

## Main results

* `IsCadlagFiniteVariation.isCadlagFiniteVariation_integral`,
  `IsCadlagFiniteVariation.isCadlagFiniteVariation_stieltjesOperator_of_isStronglyProgressive`: the
  integral is a càdlàg adapted process of finite variation.
* `IsCadlagFiniteVariation.integral_integral`: associativity.
* `IsCadlagFiniteVariation.hasSum_integral_of_countable`: the integral as a sum over jumps.

## References

* [Dellacherie and Meyer, *Probabilities and Potential B*][DellacherieMeyer1982], chapter VI
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

optional process, progressively measurable process, finite variation, Lebesgue-Stieltjes integral,
associativity, MSC 60G07, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {A B : ℝ≥0 → Ω → ℝ}
  {H G : ℝ≥0 × Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}

/-! ### Bounded paths -/

/-- A product of two processes which are bounded on bounded time intervals along a path is bounded
there. -/
theorem IsPathBounded.mul (hH : IsPathBounded H ω) (hG : IsPathBounded G ω) :
    IsPathBounded (H * G) ω := fun T ↦ by
  obtain ⟨a, ha⟩ := hH T
  obtain ⟨b, hb⟩ := hG T
  refine ⟨a * b, fun s hs ↦ ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (ha s hs) (hb s hs) (abs_nonneg _) ((abs_nonneg _).trans (ha s hs))

/-- A càdlàg path is bounded on bounded time intervals. -/
theorem isPathBounded_of_isCadlag (hA : IsCadlag (A · ω)) : IsPathBounded (uncurry A) ω :=
  fun T ↦ ⟨(supUpTo T A ω).toReal, fun s hs ↦ by
    have h := ENNReal.toReal_mono (supUpTo_lt_top hA T).ne (enorm_le_supUpTo A hs.2 ω)
    rwa [toReal_eNorm] at h⟩

/-- A process with at most one value along a path which is not zero is bounded there. -/
theorem isPathBounded_of_subsingleton (h : {s | H (s, ω) ≠ 0}.Subsingleton) :
    IsPathBounded H ω := by
  rcases h.eq_empty_or_singleton with h | ⟨r, h⟩
  · exact fun T ↦ ⟨0, fun s _ ↦ (abs_eq_zero.2 (not_ne_iff.1 fun h' ↦
      (h.subset h' : s ∈ (∅ : Set ℝ≥0)))).le⟩
  · refine fun T ↦ ⟨|H (r, ω)|, fun s _ ↦ ?_⟩
    by_cases hs : H (s, ω) = 0
    · rw [hs, abs_zero]
      exact abs_nonneg _
    · rw [show s = r from h.subset hs]

/-! ### One path as a process -/

/-- The constant filtration on a one-point space. -/
private def pointFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
  Filtration.const ℝ≥0 _ le_rfl

private instance : pointFiltration.IsComplete (Measure.dirac ()) :=
  ⟨fun _ _ _ ↦ MeasurableSpace.measurableSet_top⟩

/-- Let `A` be an increasing process and `H` progressively measurable. The integral `∫ H dA` up to
the time `t` is known at `t`. -/
private lemma IsCadlagIncreasing.stronglyMeasurable_pathIntegral (hA : IsCadlagIncreasing 𝓕 A)
    (hH : IsStronglyProgressive 𝓕 (curry H)) (t : ℝ≥0) :
    StronglyMeasurable[𝓕 t] (hA.pathIntegral H t) := by
  -- everything stopped at `t`, over the single σ-algebra `𝓕 t`
  set 𝓖 : @Filtration Ω ℝ≥0 _ (𝓕 t) := @Filtration.const Ω ℝ≥0 (𝓕 t) _ (𝓕 t) le_rfl with h𝓖
  have hB : @IsCadlagIncreasing Ω (𝓕 t) 𝓖 fun s ↦ A (min s t) :=
    hA.min_const t fun s ↦ (hA.adapted (min s t)).mono (𝓕.mono (min_le_right s t))
  have h1 : Measurable[𝓖.predictable] fun z : ℝ≥0 × Ω ↦ z.1 := by
    simpa using (@FilteredIto.CommonClock.measurable_time_predictable Ω (𝓕 t) 𝓖).real_toNNReal
  have h2 : @Measurable _ _ 𝓖.predictable (𝓕 t) (Prod.snd : ℝ≥0 × Ω → Ω) := fun S hS ↦ by
    convert (measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓖) hS).union
      (measurableSet_predictable_Ioi_prod (𝓕 := 𝓖) (i := ⊥) hS)
    ext z
    simpa [← or_and_right] using fun _ ↦ eq_zero_or_pos z.1
  have hH' : StronglyMeasurable[𝓖.predictable] fun z : ℝ≥0 × Ω ↦ H (min z.1 t, z.2) := by
    refine (hH t).comp_measurable (g := fun z : ℝ≥0 × Ω ↦
      ((⟨min z.1 t, min_le_right _ _⟩ : Iic t), z.2)) ?_
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓖.predictable
    let : MeasurableSpace Ω := 𝓕 t
    exact ((h1.min measurable_const).subtype_mk).prodMk h2
  suffices e : hA.pathIntegral H t = @IsCadlagIncreasing.pathIntegral Ω (𝓕 t) 𝓖 _ hB
      (fun z ↦ H (min z.1 t, z.2)) t from
    e ▸ @IsCadlagIncreasing.stronglyAdapted_pathIntegral Ω (𝓕 t) 𝓖 _ _ hB hH' t
  funext ω
  have hμ : @IsCadlagIncreasing.pathMeasure Ω (𝓕 t) _ _ hB t ω = hA.pathMeasure t ω := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [@IsCadlagIncreasing.pathMeasure_Iic Ω (𝓕 t) _ _ hB, hA.pathMeasure_Iic, min_assoc,
      min_self]
  rw [IsCadlagIncreasing.pathIntegral, IsCadlagIncreasing.pathIntegral, hμ]
  refine integral_congr_ae ((hA.ae_mem_Ioc_pathMeasure t ω).mono fun s hs ↦ ?_)
  change H (s, ω) = H (min s t, ω)
  rw [min_eq_left hs.2]

namespace IsCadlagFiniteVariation

variable (hA : IsCadlagFiniteVariation 𝓕 A)

include hA in
/-- One path of a process of finite variation, as a process on a one-point space. -/
private lemma freeze (ω : Ω) :
    IsCadlagFiniteVariation pointFiltration fun t (_ : Unit) ↦ A t ω where
  adapted _ := stronglyMeasurable_const
  cadlag _ := hA.cadlag ω
  zero _ := hA.zero ω
  boundedVariation _ := hA.boundedVariation ω

private lemma isLocallyBounded_freeze (hb : IsPathBounded H ω) :
    IsLocallyBounded pointFiltration (Measure.dirac ()) fun z ↦ H (z.1, ω) := by
  choose c hc using fun n : ℕ ↦ hb n
  exact ⟨_, c, isLocalizingSequence_natCast _ _, fun n _ t h0 ht ↦
    hc n t ⟨h0, WithTop.coe_le_coe.1 ht⟩⟩

/-! ### Rules along one path -/

/-- **Associativity along one path**: if `B = ∫ H dA` on the path `ω`, then
`∫ G dB = ∫ G H dA` there. -/
theorem integral_integral (hB : IsCadlagFiniteVariation 𝓕 B)
    (hH : Measurable fun s ↦ H (s, ω)) (hHb : IsPathBounded H ω)
    (h : ∀ t, B t ω = hA.integral H t ω)
    (hG : Measurable fun s ↦ G (s, ω)) (hGb : IsPathBounded G ω) (t : ℝ≥0) :
    hB.integral G t ω = hA.integral (G * H) t ω := by
  have hH' : StronglyMeasurable[pointFiltration.predictable] fun z ↦ H (z.1, ω) :=
    stronglyMeasurable_predictable_time hH
  have hG' : StronglyMeasurable[pointFiltration.predictable] fun z ↦ G (z.1, ω) :=
    stronglyMeasurable_predictable_time hG
  have h1 := ((hA.freeze ω).isIntegralOperator (P := Measure.dirac ())).assoc hH'
    (isLocallyBounded_freeze hHb)
  have e : (hA.freeze ω).stieltjesOperator (fun z ↦ H (z.1, ω)) = fun t _ ↦ B t ω := by
    ext t u
    rw [(hA.freeze ω).stieltjesOperator_of_isPathBounded hHb, h]
    rfl
  rw [e] at h1
  have h2 := h1.ae_eq_stieltjes (hB.freeze ω) hG' (isLocallyBounded_freeze hGb)
  rw [ae_dirac_eq, eventually_pure] at h2
  have h3 := h2 t
  rw [(hA.freeze ω).stieltjesOperator_of_isPathBounded
    (show IsPathBounded (G * H) ω from hGb.mul hHb)] at h3
  exact h3.symm

/-- **An integrand which vanishes outside a countable set sees only the jumps.** -/
theorem hasSum_integral_of_countable (hH : Measurable fun s ↦ H (s, ω)) (hb : IsPathBounded H ω)
    {t : ℝ≥0} (hs : {s ∈ Ioc 0 t | H (s, ω) ≠ 0}.Countable) :
    HasSum (fun s : Ioc 0 t ↦ H (s, ω) * (A s ω - leftProcess A (s, ω)))
      (hA.integral H t ω) := by
  set G : ℝ≥0 × Ω → ℝ := fun z ↦ (Ioc 0 t).indicator (fun s ↦ H (s, z.2)) z.1 with hG
  have hGm : Measurable fun s ↦ G (s, ω) := hH.indicator measurableSet_Ioc
  have hGb : IsPathBounded G ω := fun T ↦ (hb T).imp fun c hc s hs ↦
    (norm_indicator_le_norm_self (fun s ↦ H (s, ω)) s).trans (hc s hs)
  have e (s : ℝ≥0) (hs : s ∈ Ioc 0 t) : H (s, ω) = G (s, ω) :=
    (indicator_of_mem hs fun s ↦ H (s, ω)).symm
  have h1 := (hA.freeze ω).isIntegralOperator (P := Measure.dirac ())
    |>.ae_hasSum_of_countable (hA.freeze ω) (stronglyMeasurable_predictable_time hGm)
      (isLocallyBounded_freeze hGb) (.of_forall fun _ ↦ hs.mono fun s h ↦ ?_)
  · rw [ae_dirac_eq, eventually_pure] at h1
    have h2 := h1 t
    rw [(hA.freeze ω).stieltjesOperator_of_isPathBounded hGb] at h2
    rw [hA.integral_congr_integrand e]
    rw [show (fun s : Ioc 0 t ↦ H (s, ω) * (A s ω - leftProcess A (s, ω)))
      = fun s : Ioc 0 t ↦ G (s, ω) * (A s ω - leftProcess A (s, ω)) from
      funext fun s ↦ by rw [e s s.2]]
    exact h2
  · by_cases h' : s ∈ Ioc 0 t
    · exact ⟨h', (e s h').trans_ne h⟩
    · exact absurd (indicator_of_notMem h' _) h

/-- The integral along one path is linear. -/
theorem integral_add_smul_of_measurable (a : ℝ) (hH : Measurable fun s ↦ H (s, ω))
    (hG : Measurable fun s ↦ G (s, ω)) (hb : IsPathBounded H ω) (hb' : IsPathBounded G ω)
    (t : ℝ≥0) : hA.integral (H + a • G) t ω = hA.integral H t ω + a * hA.integral G t ω :=
  (hA.freeze ω).integral_add_smul (ω := ()) a (stronglyMeasurable_predictable_time hH)
    (stronglyMeasurable_predictable_time hG) hb hb' t

/-- The integral of the constant `1` is the process. -/
theorem integral_one (t : ℝ≥0) (ω : Ω) : hA.integral 1 t ω = A t ω := by
  have h := ((hA.freeze ω).isIntegralOperator (P := Measure.dirac ())).one_ae_eq
  rw [ae_dirac_eq, eventually_pure] at h
  have h1 := h t
  rw [(hA.freeze ω).stieltjesOperator_of_isPathBounded fun _ ↦ ⟨1, fun _ _ ↦ by simp⟩] at h1
  refine h1.trans ?_
  rw [hA.zero, sub_zero]

/-- **The jump of the integral** is the integrand times the jump of `A`. -/
theorem integral_sub_leftProcess (hH : Measurable fun s ↦ H (s, ω)) (hb : IsPathBounded H ω)
    (t : ℝ≥0) : hA.integral H t ω - leftProcess (hA.integral H) (t, ω)
      = H (t, ω) * (A t ω - leftProcess A (t, ω)) :=
  (hA.freeze ω).integral_sub_leftLim (ω := ()) (stronglyMeasurable_predictable_time hH) hb t

/-! ### Optional integrands -/

/-- **The integral of a progressively measurable process is adapted.** -/
theorem stronglyAdapted_integral_of_isStronglyProgressive
    (hH : IsStronglyProgressive 𝓕 (curry H)) : StronglyAdapted 𝓕 (hA.integral H) := fun t ↦
  (hA.variation.stronglyMeasurable_pathIntegral hH t).sub
    (hA.variationSub.stronglyMeasurable_pathIntegral hH t)

/-- A progressively measurable process is measurable along each path. -/
theorem _root_.MeasureTheory.IsStronglyProgressive.measurable_path
    (hH : IsStronglyProgressive 𝓕 (curry H)) (ω : Ω) : Measurable fun s ↦ H (s, ω) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) s ↦ H (min s n, ω)) (fun n ↦ ?_)
    (tendsto_pi_nhds.2 fun s ↦ ?_)
  · have h1 : Measurable fun s : ℝ≥0 ↦ ((⟨min s n, min_le_right _ _⟩ : Iic (n : ℝ≥0)), ω) :=
      ((measurable_id.min measurable_const).subtype_mk).prodMk measurable_const
    exact ((hH n).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le n)))).measurable.comp h1
  · obtain ⟨N, hN⟩ := exists_nat_ge s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [min_eq_left (hN.trans (by exact_mod_cast hn))]

/-- The integral of a progressively measurable process which is bounded on bounded time intervals
along every path is a process of finite variation. -/
theorem isCadlagFiniteVariation_integral (hH : IsStronglyProgressive 𝓕 (curry H))
    (hb : ∀ ω, IsPathBounded H ω) : IsCadlagFiniteVariation 𝓕 (hA.integral H) where
  adapted := hA.stronglyAdapted_integral_of_isStronglyProgressive hH
  cadlag ω := (hA.freeze ω).isCadlag_integral (ω := ())
    (stronglyMeasurable_predictable_time (hH.measurable_path ω)) (hb ω)
  zero := hA.integral_zero H
  boundedVariation ω := (hA.freeze ω).locallyBoundedVariationOn_integral (ω := ())
    (stronglyMeasurable_predictable_time (hH.measurable_path ω)) (hb ω)

/-- Let the filtration be complete. The operator `stieltjesOperator` maps a progressively measurable
process which is bounded on bounded time intervals along almost every path to a process of finite
variation. -/
theorem isCadlagFiniteVariation_stieltjesOperator_of_isStronglyProgressive {P : Measure Ω}
    [𝓕.IsComplete P] (hH : IsStronglyProgressive 𝓕 (curry H))
    (hb : ∀ᵐ ω ∂P, IsPathBounded H ω) :
    IsCadlagFiniteVariation 𝓕 (hA.stieltjesOperator H) := by
  have h (ω : Ω) : (∀ t, hA.stieltjesOperator H t ω = 0) ∨
      IsPathBounded H ω ∧ ∀ t, hA.stieltjesOperator H t ω = hA.integral H t ω := by
    by_cases hω : IsPathBounded H ω
    · exact .inr ⟨hω, hA.stieltjesOperator_of_isPathBounded hω⟩
    · exact .inl (hA.stieltjesOperator_of_not_isPathBounded hω)
  refine ⟨fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · exact (hA.stronglyAdapted_integral_of_isStronglyProgressive hH t).indicator
      (.of_compl (Filtration.IsComplete.measurableSet_of_null (ae_iff.1 hb) t))
  · rcases h ω with h1 | ⟨h1, h2⟩
    · simp only [h1, IsCadlag.const]
    · simp only [h2]
      exact (hA.freeze ω).isCadlag_integral (ω := ())
        (stronglyMeasurable_predictable_time (hH.measurable_path ω)) h1
  · rcases h ω with h1 | ⟨h1, h2⟩
    · exact h1 0
    · exact (h2 0).trans (hA.integral_zero H ω)
  · rcases h ω with h1 | ⟨h1, h2⟩
    · simp only [h1]
      exact (monotone_const.monotoneOn _).locallyBoundedVariationOn
    · simp only [h2]
      exact (hA.freeze ω).locallyBoundedVariationOn_integral (ω := ())
        (stronglyMeasurable_predictable_time (hH.measurable_path ω)) h1

end IsCadlagFiniteVariation

end MathFinLib
