/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFinLib.Probability.Jumps.JumpIntensity
public import MathFinLib.Probability.Martingales.Semimartingale.Compensator
public import MathFinLib.Probability.Martingales.Semimartingale.JumpSeries

/-!
# Measures of jumps: integrals against a random measure as sums over the jumps

A measure `μ` on `ℝ × E` is a measure of jumps if, after time `0`, it is a sum of unit masses at
countably many points `(s, x s)` with different times `s`. The integral of a function over
`(0, t] × E` is then the sum of its integrals over the instants `{s} × E`, and at each instant there
is at most one point.

Let `m` be a random measure of this kind and `γ` a field of marks. The jump of `∫ ∫ γ dm` at `s` is
the integral of `γ` over `{s} × E`. If a process `X` has these jumps, then for every `φ` the sum
`∑_{0 < s ≤ t} [φ (s, X_s) - φ (s, X_{s-})]` is the integral against `m` of the field
`φ (s, X_{s-} + γ (s, x)) - φ (s, X_{s-})`.

## Main definitions

* `IsJumpMeasure`: measures of jumps.
* `jumpField`: the change of `φ (s, X_s)` caused by the marks.

## Main results

* `isJumpMeasure_count_restrict`: the counting measure of the points `(s, x s)`.
* `IsJumpMeasure.integrableOn_iff_and_hasSum`: integrals as absolutely convergent sums.
* `HasJumpIntensity.ae_isMarkIntegrable_of_min`: the integral `∫ ∫ γ dm` exists if
  `∫₀ᵗ ∫ min(|γ|, 1) dν ds` is finite.
* `HasJumpIntensity.exists_isPureJumpProcess`: an integral `∫ ∫ γ dm` moves only by jumps.
* `HasJumpIntensity.exists_isCompensator`: `∫₀ᵗ ∫ γ dν ds` is the predictable compensator of
  `∫ ∫ γ dm`.
* `HasJumpIntensity.exists_isCompensator_count`: `t ν(K)` is the predictable compensator of the
  number of points with marks in `K`.
* `IsJumpMeasure.integrableOn_jumpField_iff_and_hasSum`: the sum over the jumps of `φ (s, X_s)` as
  an integral.

## References

* [J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003]
* [R. Cont and P. Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]

## Tags

random measure, jump measure, marked point process, pure jump process, MSC 60G57, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open MathFinLib.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}

/-- `μ` is a **measure of jumps**: after time `0` it is a sum of unit masses at countably many
points `(s, x s)`, at most one for each time `s`. -/
def IsJumpMeasure (μ : Measure (ℝ × E)) : Prop :=
  ∃ (D : Set ℝ≥0) (x : ℝ≥0 → E), D.Countable ∧
    μ.restrict (Ioi 0 ×ˢ univ) = Measure.sum fun s : D ↦ Measure.dirac (((s : ℝ≥0) : ℝ), x s)

/-- The counting measure of a countable set of points `(s, x s)` is a measure of jumps. -/
theorem isJumpMeasure_count_restrict {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {D : Set ℝ≥0} (hD : D.Countable) (x : ℝ≥0 → E) :
    IsJumpMeasure ((Measure.count : Measure (ℝ × E)).restrict
      ((fun s : ℝ≥0 ↦ ((s : ℝ), x s)) '' D)) := by
  have hD' : (D ∩ Ioi 0).Countable := hD.mono inter_subset_left
  have := hD'.to_subtype
  refine ⟨D ∩ Ioi 0, x, hD', ?_⟩
  set γ : ↥(D ∩ Ioi 0) → ℝ × E := fun s ↦ (((s : ℝ≥0) : ℝ), x s)
  have hγ : Injective γ := fun a b h ↦ Subtype.ext (NNReal.coe_injective (congrArg Prod.fst h))
  have h1 : Ioi 0 ×ˢ univ ∩ (fun s : ℝ≥0 ↦ ((s : ℝ), x s)) '' D = range γ := by
    ext z
    constructor
    · rintro ⟨h2, s, hs, rfl⟩
      exact ⟨⟨s, hs, NNReal.coe_pos.1 h2.1⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨⟨NNReal.coe_pos.2 s.2.2, mem_univ _⟩, s, s.2.1, rfl⟩
  rw [Measure.restrict_restrict (measurableSet_Ioi.prod .univ), h1]
  ext B hB
  rw [Measure.restrict_apply hB, ← image_preimage_eq_inter_range,
    Measure.count_injective_image hγ, Measure.count,
    Measure.sum_apply _ (Set.to_countable _).measurableSet, Measure.sum_apply _ hB]
  refine tsum_congr fun s ↦ ?_
  rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
  rfl

namespace IsJumpMeasure

variable {μ : Measure (ℝ × E)} {g : ℝ × E → ℝ}

open Classical in
/-- The points of a measure of jumps in a set of times, and at one instant. -/
private theorem exists_restrict_eq (h : IsJumpMeasure μ) :
    ∃ (D : Set ℝ≥0) (x : ℝ≥0 → E), D.Countable ∧
      (∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 → μ.restrict (B ×ˢ univ) = Measure.sum fun s : D ↦
        (Measure.dirac (((s : ℝ≥0) : ℝ), x s)).restrict (B ×ˢ univ)) ∧
      ∀ a : ℝ≥0, 0 < a → μ.restrict ({(a : ℝ)} ×ˢ univ) =
        if a ∈ D then Measure.dirac ((a : ℝ), x a) else 0 := by
  obtain ⟨D, x, hD, h⟩ := h
  have h1 (B : Set ℝ) (hB : MeasurableSet B) (hB0 : B ⊆ Ioi 0) :
      μ.restrict (B ×ˢ univ) = Measure.sum fun s : D ↦
        (Measure.dirac (((s : ℝ≥0) : ℝ), x s)).restrict (B ×ˢ univ) := by
    rw [← Measure.restrict_restrict_of_subset (prod_mono hB0 subset_rfl), h,
      Measure.restrict_sum _ (hB.prod .univ)]
  refine ⟨D, x, hD, h1, fun a ha ↦ ?_⟩
  rw [h1 _ (measurableSet_singleton _) (singleton_subset_iff.2 (NNReal.coe_pos.2 ha))]
  ext B hB
  have hs : MeasurableSet ({(a : ℝ)} ×ˢ (univ : Set E)) := (measurableSet_singleton _).prod .univ
  simp only [Measure.sum_apply _ hB, restrict_dirac' hs]
  split_ifs with haD
  · rw [tsum_eq_single ⟨a, haD⟩]
    · simp
    · intro b hb
      have : b.1 ≠ a := fun h ↦ hb (Subtype.ext h)
      simp [this]
  · have (b : D) : b.1 ≠ a := fun h ↦ haD (h ▸ b.2)
    simp [this]

/-- A function of an integral over one instant is the integral of the function, because at most one
point sits there. -/
theorem setIntegral_singleton_comp (h : IsJumpMeasure μ) {s : ℝ≥0} (hs : 0 < s) (hg : Measurable g)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : φ 0 = 0) :
    ∫ z in {(s : ℝ)} ×ˢ univ, φ (g z) ∂μ = φ (∫ z in {(s : ℝ)} ×ˢ univ, g z ∂μ) := by
  classical
  obtain ⟨D, x, -, -, h⟩ := h.exists_restrict_eq
  rw [h s hs]
  split_ifs
  · rw [integral_dirac' (fun z ↦ φ (g z)) _ (hφ.comp hg).stronglyMeasurable,
      integral_dirac' _ _ hg.stronglyMeasurable]
  · simp [hφ0]

/-- The integral over a time interval exists exactly if the sum of the integrals over the instants
converges absolutely, and then it is this sum. -/
theorem integrableOn_iff_and_hasSum (h : IsJumpMeasure μ) (hg : Measurable g) (t : ℝ≥0) :
    (IntegrableOn g (Ioc (0 : ℝ) t ×ˢ univ) μ ↔
      Summable fun s : Ioc 0 t ↦ ∫ z in {((s : ℝ≥0) : ℝ)} ×ˢ univ, g z ∂μ) ∧
      (IntegrableOn g (Ioc (0 : ℝ) t ×ˢ univ) μ →
        HasSum (fun s : Ioc 0 t ↦ ∫ z in {((s : ℝ≥0) : ℝ)} ×ˢ univ, g z ∂μ)
          (∫ z in Ioc (0 : ℝ) t ×ˢ univ, g z ∂μ)) := by
  classical
  obtain ⟨D, x, hD, h1, h2⟩ := h.exists_restrict_eq
  have := hD.to_subtype
  let κ (s : ℝ≥0) : Measure (ℝ × E) :=
    (Measure.dirac ((s : ℝ), x s)).restrict (Ioc (0 : ℝ) t ×ˢ univ)
  have hκ (s : ℝ≥0) : κ s = if s ∈ Ioc 0 t then Measure.dirac ((s : ℝ), x s) else 0 := by
    simp only [κ, restrict_dirac' (measurableSet_Ioc.prod .univ)]
    simp
  have h3 : μ.restrict (Ioc (0 : ℝ) t ×ˢ univ) = Measure.sum fun s : D ↦ κ s :=
    h1 (Ioc (0 : ℝ) t) measurableSet_Ioc fun _ hs ↦ hs.1
  have h4 : D.indicator (fun s ↦ ∫ z, g z ∂κ s)
      = (Ioc 0 t).indicator fun s ↦ ∫ z in {(s : ℝ)} ×ˢ univ, g z ∂μ := by
    ext s
    by_cases hs : s ∈ Ioc 0 t
    · rw [indicator_of_mem hs, h2 s hs.1, indicator_apply, hκ, ite_eq_left hs]
      split_ifs <;> simp
    · rw [indicator_of_notMem hs, indicator_apply_eq_zero, hκ, ite_eq_right hs]
      simp
  have h5 (s : ℝ≥0) : ∫ z, ‖g z‖ ∂κ s = ‖∫ z, g z ∂κ s‖ := by
    simp only [hκ]
    split_ifs
    · rw [integral_dirac' _ _ hg.norm.stronglyMeasurable,
        integral_dirac' _ _ hg.stronglyMeasurable]
    · simp
  have h6 (s : ℝ≥0) : Integrable g (κ s) := by
    simp only [hκ]
    split_ifs
    · exact integrable_dirac' hg.stronglyMeasurable (by simp)
    · simp
  constructor
  · rw [IntegrableOn, h3, integrable_sum_measure_iff, and_iff_right fun s ↦ h6 _]
    simp only [h5]
    rw [summable_norm_iff]
    change Summable ((fun s ↦ ∫ z, g z ∂κ s) ∘ ((↑) : D → ℝ≥0)) ↔
      Summable ((fun s : ℝ≥0 ↦ ∫ z in {(s : ℝ)} ×ˢ univ, g z ∂μ) ∘ ((↑) : Ioc 0 t → ℝ≥0))
    rw [summable_subtype_iff_indicator, summable_subtype_iff_indicator, h4]
  · intro hi
    rw [IntegrableOn, h3] at hi
    have h7 := hasSum_integral_measure hi
    rw [← h3] at h7
    change HasSum ((fun s ↦ ∫ z, g z ∂κ s) ∘ ((↑) : D → ℝ≥0)) _ at h7
    rw [hasSum_subtype_iff_indicator, h4, ← hasSum_subtype_iff_indicator] at h7
    exact h7

/-- The integral of `g` against a measure of jumps exists if the integral of `min |g| 1` does: only
finitely many jumps are larger than `1`. -/
theorem integrableOn_of_min (h : IsJumpMeasure μ) (hg : Measurable g) {t : ℝ≥0}
    (hi : IntegrableOn (fun z ↦ min |g z| 1) (Ioc (0 : ℝ) t ×ˢ univ) μ) :
    IntegrableOn g (Ioc (0 : ℝ) t ×ˢ univ) μ := by
  have hφ : Measurable fun x : ℝ ↦ min |x| 1 := by fun_prop
  refine (h.integrableOn_iff_and_hasSum hg t).1.2 ?_
  have h2 : Summable fun s : Ioc (0 : ℝ≥0) t ↦ min |∫ z in {((s : ℝ≥0) : ℝ)} ×ˢ univ, g z ∂μ| 1 :=
    ((h.integrableOn_iff_and_hasSum (hφ.comp hg) t).1.1 hi).congr fun s ↦
      h.setIntegral_singleton_comp s.2.1 hg hφ (by simp)
  refine Summable.of_norm_bounded_eventually h2 ?_
  filter_upwards [h2.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)] with s hs
  have h3 := (min_lt_iff.1 hs).resolve_right (lt_irrefl _)
  rw [Real.norm_eq_abs, min_eq_left h3.le]

end IsJumpMeasure

/-! ### Jumps of integrals against a random measure -/

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : Ω → Measure (ℝ × E)} {ν : Measure E}
  {G : (ℝ≥0 × Ω) × E → ℝ} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}

/-- **Which fields have a jump integral.** Let `m` have the intensity `dt ⊗ ν` for a complete
filtration and be almost surely a measure of jumps. A predictable field `G` is almost surely
integrable against `m` over bounded times if `∫₀ᵗ ∫ min(|G|, 1) dν ds` is almost surely finite for
every `t`. The large jumps need no mean. -/
theorem HasJumpIntensity.ae_isMarkIntegrable_of_min [IsFiniteMeasure P] [SigmaFinite ν]
    [𝓕.IsComplete P] (h : HasJumpIntensity 𝓕 P m ν) (hm : ∀ᵐ ω ∂P, IsJumpMeasure (m ω))
    (hG : Measurable[𝓕.predictable.prod mE] G)
    (hGi : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (fun p ↦ min |G p| 1) ω) :
    ∀ᵐ ω ∂P, IsMarkIntegrable m G ω := by
  have h1 : Measurable[𝓕.predictable.prod mE] fun p ↦ min |G p| 1 :=
    (by fun_prop : Measurable fun x : ℝ ↦ min |x| 1).comp hG
  filter_upwards [hm, (h.exists_isLocalMartingale_compensatedMarkIntegral h1 hGi).1]
    with ω h2 h3 t
  exact h2.integrableOn_of_min (measurable_comp_markPoint hG ω) (h3 t)

/-- **An integral against a measure of jumps is the sum of its jumps.** Let `P` be a finite measure,
`𝓕` complete, let `m` have the intensity `dt ⊗ ν` and be almost surely a measure of jumps, and let
the predictable field `G` be almost surely integrable against `m` over bounded times. Then
`∫_{(0, t]} ∫ G dm` agrees with a process which moves only by jumps, for all `t` almost surely. -/
theorem HasJumpIntensity.exists_isPureJumpProcess [IsFiniteMeasure P] [SigmaFinite ν]
    [𝓕.IsComplete P] (h : HasJumpIntensity 𝓕 P m ν) (hm : ∀ᵐ ω ∂P, IsJumpMeasure (m ω))
    (hG : Measurable[𝓕.predictable.prod mE] G) (hGi : ∀ᵐ ω ∂P, IsMarkIntegrable m G ω) :
    ∃ V, IsPureJumpProcess 𝓕 P V ∧ (∀ ω, V 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, markIntegral m G t ω = V t ω := by
  obtain ⟨V, hV, hp, he⟩ := exists_stronglyAdapted_forall_of_ae (P := P) (𝓕 := 𝓕)
    (A := markIntegral m G) (h.stronglyAdapted_markIntegral hG)
    (p := fun a ↦ IsCadlag a ∧ a 0 = 0) (c := fun _ ↦ 0) ⟨.const, rfl⟩
    (hGi.mono fun ω h ↦ ⟨h.isCadlag, markIntegral_zero_time⟩)
  refine ⟨V, ⟨hV, fun ω ↦ (hp ω).1, ?_⟩, fun ω ↦ (hp ω).2, he⟩
  filter_upwards [hm, hGi, he] with ω h1 h2 h3 t
  have h4 := (h1.integrableOn_iff_and_hasSum (measurable_comp_markPoint hG ω) t).2 (h2 t)
  have h5 : (V · ω) = (markIntegral m G · ω) := funext fun s ↦ (h3 s).symm
  have h6 : V 0 ω = 0 := (hp ω).2
  rw [h6, sub_zero, ← h3 t]
  refine h4.congr_fun fun s ↦ ?_
  rw [← h2.sub_leftLim s.2.1, leftProcess, h5, h3]

/-! ### Compensators -/

/-- The integral against `dt ⊗ ν` has paths of locally bounded variation where it exists: it is the
difference of the integrals of the positive and the negative part, which are monotone. -/
private theorem locallyBoundedVariationOn_markIntegral_referenceIntensity
    (h : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) :
    LocallyBoundedVariationOn (markIntegral (fun _ ↦ referenceIntensity ν) G · ω) univ := by
  have hmono (F : (ℝ≥0 × Ω) × E → ℝ) (hF : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) F ω)
      (h0 : ∀ p, 0 ≤ F p) :
      Monotone (markIntegral (fun _ ↦ referenceIntensity ν) F · ω) := fun s t hst ↦
    setIntegral_mono_set (hF t) (ae_of_all _ fun _ ↦ h0 _)
      (HasSubset.Subset.eventuallyLE
        (prod_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hst)) le_rfl))
  have hp : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (fun p ↦ max (G p) 0) ω :=
    fun t ↦ (h t).pos_part
  have hn : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) (fun p ↦ max (-G p) 0) ω :=
    fun t ↦ (h t).neg_part
  have he : (markIntegral (fun _ ↦ referenceIntensity ν) G · ω) = fun t ↦
      markIntegral (fun _ ↦ referenceIntensity ν) (fun p ↦ max (G p) 0) t ω
        - markIntegral (fun _ ↦ referenceIntensity ν) (fun p ↦ max (-G p) 0) t ω := by
    funext t
    simp only [markIntegral]
    rw [← integral_sub (hp t) (hn t)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm)
  rw [he]
  exact locallyBoundedVariationOn_sub
    ((hmono _ hp fun _ ↦ le_max_right _ _).monotoneOn _).locallyBoundedVariationOn
    ((hmono _ hn fun _ ↦ le_max_right _ _).monotoneOn _).locallyBoundedVariationOn

/-- **The intensity integrated in time is the compensator of the integral against the random
measure.** Let `P` be a finite measure, `𝓕` complete, let `m` have the intensity `dt ⊗ ν`, and let
the predictable field `G` be almost surely integrable against `dt ⊗ ν` over bounded times. Then
there are processes `A` and `B` which are almost surely, for all `t`, `∫_{(0, t]} ∫ G dm` and
`∫₀ᵗ ∫ G dν ds`, and `B` is the predictable compensator of `A`. -/
theorem HasJumpIntensity.exists_isCompensator [IsFiniteMeasure P] [SigmaFinite ν] [𝓕.IsComplete P]
    (h : HasJumpIntensity 𝓕 P m ν) (hG : Measurable[𝓕.predictable.prod mE] G)
    (hGi : ∀ᵐ ω ∂P, IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω) :
    ∃ A B : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P A B ∧ ∀ᵐ ω ∂P, ∀ t,
      A t ω = markIntegral m G t ω ∧
        B t ω = markIntegral (fun _ ↦ referenceIntensity ν) G t ω := by
  have href := hasJumpIntensity_referenceIntensity (ν := ν) 𝓕 P
  obtain ⟨-, M, hM, -, -, hMe⟩ := h.exists_isLocalMartingale_compensatedMarkIntegral hG hGi
  obtain ⟨B, hB, hp, hBe⟩ := exists_stronglyAdapted_forall_of_ae (P := P) (𝓕 := 𝓕)
    (A := markIntegral (fun _ ↦ referenceIntensity ν) G) (href.stronglyAdapted_markIntegral hG)
    (p := fun a ↦ Continuous a ∧ a 0 = 0 ∧ LocallyBoundedVariationOn a univ) (c := fun _ ↦ 0)
    ⟨continuous_const, rfl, (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩
    (hGi.mono fun ω h ↦ ⟨h.continuous, markIntegral_zero_time,
      locallyBoundedVariationOn_markIntegral_referenceIntensity h⟩)
  refine ⟨M + B, B, ⟨⟨hB, fun ω ↦ (hp ω).1.isCadlag, fun ω ↦ (hp ω).2.1, fun ω ↦ (hp ω).2.2⟩,
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hB
      fun ω _ ↦ (hp ω).1.continuousWithinAt,
    by rwa [add_sub_cancel_right]⟩, ?_⟩
  filter_upwards [hMe, hBe] with ω h1 h2 t
  refine ⟨?_, (h2 t).symm⟩
  simp only [Pi.add_apply]
  rw [← h1 t, ← h2 t, compensatedMarkIntegral, sub_add_cancel]

/-- **The compensator of the counting process of a random measure is `t ν(K)`.** Let `P` be a finite
measure, `𝓕` complete, let `m` have the intensity `dt ⊗ ν`, and let `ν K` be finite. There is a
process which is almost surely, for all `t`, the mass `m((0, t] × K)`, and whose predictable
compensator is the deterministic process `t ν(K)`. -/
theorem HasJumpIntensity.exists_isCompensator_count [IsFiniteMeasure P] [SigmaFinite ν]
    [𝓕.IsComplete P] (h : HasJumpIntensity 𝓕 P m ν) {K : Set E} (hK : MeasurableSet K)
    (hKν : ν K ≠ ∞) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P A (fun (t : ℝ≥0) _ ↦ (ν K).toReal * t) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, A t ω = (m ω).real (Ioc (0 : ℝ) t ×ˢ K) := by
  set G : (ℝ≥0 × Ω) × E → ℝ := (univ ×ˢ K).indicator fun _ ↦ 1
  have hG : Measurable[𝓕.predictable.prod mE] G :=
    measurable_const.indicator (@MeasurableSet.prod _ _ 𝓕.predictable mE _ _ MeasurableSet.univ hK)
  have hGi (ω : Ω) : IsMarkIntegrable (fun _ ↦ referenceIntensity ν) G ω :=
    (isMarkIntegrable_indicator_iff hK).2 fun t ↦ integrableOn_const (by
      rw [referenceIntensity_box le_rfl]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKν)
  obtain ⟨-, M, hM, -, -, hMe⟩ :=
    h.exists_isLocalMartingale_compensatedMarkIntegral hG (ae_of_all P hGi)
  have hB := isFiniteVariationProcess_const_mul_time (𝓕 := 𝓕) (ν K).toReal
  refine ⟨M + fun (t : ℝ≥0) _ ↦ (ν K).toReal * t, ⟨hB.toIsCadlagFiniteVariation,
    StronglyAdapted.isStronglyPredictable_of_leftContinuous hB.adapted
      fun ω _ ↦ (hB.continuous ω).continuousWithinAt,
    by rwa [add_sub_cancel_right]⟩, ?_⟩
  filter_upwards [hMe] with ω h1 t
  have h2 : markIntegral m G t ω = (m ω).real (Ioc (0 : ℝ) t ×ˢ K) := by
    rw [markIntegral_indicator hK, setIntegral_const, smul_eq_mul, mul_one]
  have h3 : markIntegral (fun _ ↦ referenceIntensity ν) G t ω = (ν K).toReal * t := by
    rw [markIntegral_indicator hK, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      referenceIntensity_box le_rfl, ENNReal.toReal_mul, sub_zero,
      ENNReal.toReal_ofReal t.coe_nonneg, mul_comm]
  simp only [Pi.add_apply]
  rw [← h1 t, compensatedMarkIntegral, h2, h3, sub_add_cancel]

/-- The change of `φ (s, X_s)` which the mark `x` causes, if it adds `G (s, x)` to `X_{s-}`:
the field `φ (s, X_{s-} + G (s, x)) - φ (s, X_{s-})`. -/
noncomputable def jumpField (φ : ℝ≥0 → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (G : (ℝ≥0 × Ω) × E → ℝ)
    (p : (ℝ≥0 × Ω) × E) : ℝ :=
  φ p.1.1 (leftProcess X p.1 + G p) - φ p.1.1 (leftProcess X p.1)

/-- The change of `φ (s, X_s)` caused by the marks is a predictable field. -/
theorem measurable_jumpField {φ : ℝ≥0 → ℝ → ℝ} (hφ : Measurable (uncurry φ))
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hG : Measurable[𝓕.predictable.prod mE] G) :
    Measurable[𝓕.predictable.prod mE] (jumpField φ X G) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have h1 : Measurable fun p : (ℝ≥0 × Ω) × E ↦ leftProcess X p.1 :=
    (stronglyMeasurable_leftProcess hX hXc).measurable.comp measurable_fst
  have h2 : Measurable fun p : (ℝ≥0 × Ω) × E ↦ p.1.1 :=
    (WienerIntegralIto.measurable_fst_predictable 𝓕).comp measurable_fst
  exact (hφ.comp (h2.prodMk (h1.add hG))).sub (hφ.comp (h2.prodMk h1))

/-- **The sum over the jumps is an integral against the measure of jumps.** Suppose `m ω` is a
measure of jumps and `X` jumps at each time by the integral of the field `G` over this instant.
Then `∫_{(0, t]} ∫ [φ (s, X_{s-} + G (s, x)) - φ (s, X_{s-})] dm` exists exactly if the sum
`∑_{0 < s ≤ t} [φ (s, X_s) - φ (s, X_{s-})]` converges absolutely, and then both are equal. -/
theorem IsJumpMeasure.integrableOn_jumpField_iff_and_hasSum (h : IsJumpMeasure (m ω))
    {φ : ℝ≥0 → ℝ → ℝ} (hφ : ∀ s, Measurable (φ s))
    (hφG : Measurable fun z ↦ jumpField φ X G (markPoint ω z))
    (hG : Measurable fun z ↦ G (markPoint ω z))
    (hX : ∀ s, 0 < s → X s ω - leftProcess X (s, ω)
      = ∫ z in {(s : ℝ)} ×ˢ univ, G (markPoint ω z) ∂m ω) (t : ℝ≥0) :
    (IntegrableOn (fun z ↦ jumpField φ X G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) (m ω) ↔
      Summable fun s : Ioc 0 t ↦ φ s (X s ω) - φ s (leftProcess X (s, ω))) ∧
      (IntegrableOn (fun z ↦ jumpField φ X G (markPoint ω z)) (Ioc (0 : ℝ) t ×ˢ univ) (m ω) →
        HasSum (fun s : Ioc 0 t ↦ φ s (X s ω) - φ s (leftProcess X (s, ω)))
          (markIntegral m (jumpField φ X G) t ω)) := by
  have h1 := h.integrableOn_iff_and_hasSum hφG t
  have h2 (s : Ioc 0 t) :
      ∫ z in {((s : ℝ≥0) : ℝ)} ×ˢ univ, jumpField φ X G (markPoint ω z) ∂m ω
        = φ s (X s ω) - φ s (leftProcess X (s, ω)) := by
    have h3 := h.setIntegral_singleton_comp s.2.1 hG
      (φ := fun y ↦ φ s (leftProcess X (s, ω) + y) - φ s (leftProcess X (s, ω)))
      (((hφ s).comp (measurable_const_add _)).sub_const _) (by simp)
    rw [← hX s s.2.1, add_sub_cancel] at h3
    rw [← h3]
    refine setIntegral_congr_fun ((measurableSet_singleton _).prod .univ) fun z hz ↦ ?_
    have h4 : z.1.toNNReal = s := by rw [show z.1 = _ from hz.1, Real.toNNReal_coe]
    simp only [jumpField, markPoint, h4]
  simp only [h2] at h1
  exact h1

end MathFinLib
