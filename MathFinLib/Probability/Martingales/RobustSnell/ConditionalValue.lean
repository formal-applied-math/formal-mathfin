/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.SemianalyticIntegral
public import MathFinLib.Probability.Martingales.RobustSnell.ConditionalLaws

/-!
# The conditional value of a stopping problem under many laws

Let `𝒫` be a family of laws with conditional laws `𝒫(t, ω)` (`ConditionalLaws`), and `ξ` a payoff
that may be exercised at any time up to `T`. The conditional value `Y_t(ω)` is the best expected
reward over the laws `Q ∈ 𝒫(t, ω)` and the stopping times after `t`. This file shows that `Y_t` is
known at time `t` up to null sets, and that it is the best conditional reward under each `P ∈ 𝒫`: no
stopping time after `t` does better, whatever law in `𝒫` takes over at time `t`, and one law and one
stopping time come within `ε`.

The usual proof goes through randomised stopping times, because these form a convex set of laws on
`Ω × [0, T]`. Here a stopping time is a point of the space `ℕ → ℕ` (`StoppingCode`), so the pair
"law and stopping time" is chosen by one measurable selection, and the chosen times glue to a
stopping time.

## Main definitions

* `ConditionalLaws.IsReward`: the hypotheses on the payoff. It is optional for `𝓕₊`, the reward of
  each stopping time is integrable, and the expected rewards are bounded above. Its paths need not
  have limits or be semicontinuous.
* `ConditionalLaws.value`: the supremum of the expected rewards over the laws and stopping times.
* `ConditionalLaws.condValue`, `ConditionalLaws.realValue`: the conditional value `Y_t`, with values
  in `[-∞, ∞]` and as a real number.
* `conditionalRewards`: what can still be expected at a stopping time, under the laws of the family
  that agree with `P` until then.

## Main results

* `ConditionalLaws.IsReward.isLUB_stoppingValue`: the value is the supremum over the laws of the
  library's `stoppingValue`.
* `ConditionalLaws.measurable_condValue`: `Y_t` is universally measurable for `𝓕 t`.
* `ConditionalLaws.condExp_le_condValue`, `ConditionalLaws.exists_le_condExp_of_lt_condValue`: no
  conditional reward exceeds `Y_t`, and every value below `Y_t` is reached.
* `ConditionalLaws.setIntegral_le_setIntegral_realValue`,
  `ConditionalLaws.exists_setIntegral_realValue_le`: the dynamic programming principle.
* `ConditionalLaws.restrict_add_restrict_mem`: pasting on an event.

## References

* [A. Neufeld and M. Nutz, *Superreplication under volatility uncertainty for measurable
  claims*][NeufeldNutz2013]
* [N. El Karoui and X. Tan, *Capacities, Measurable Selection & Dynamic Programming Part II:
  Application in Stochastic Control Problems*][ElKarouiTan2013], Theorem 2.2

## Tags

dynamic programming, optimal stopping, nondominated model, measurable selection, analytic set,
MSC 60G40, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

/-- What can still be expected at the stopping time `τ` under `P`: the conditional expectations
`E^{P'}[ξ_ρ | 𝓗_τ]`, where `P'` runs over the laws in `𝒬` that agree with `P` on `𝓗_τ` and `ρ` over
the stopping times with `τ ≤ ρ ≤ T`. -/
def conditionalRewards {Ω : Type*} {m : MeasurableSpace Ω} (𝓗 : Filtration ℝ≥0 m)
    (𝒬 : Set (Measure Ω)) (T : ℝ≥0) (ξ : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓗 0 T) : Set (Ω → ℝ) :=
  {X | ∃ P' ∈ 𝒬, (∀ A, MeasurableSet[hτ.1.measurableSpace] A → P' A = P A) ∧
    ∃ ρ ∈ stoppingTimes 𝓗 0 T, τ ≤ ρ ∧ X = P'[fun ω ↦ ξ (ρ ω) ω | hτ.1.measurableSpace]}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

namespace ConditionalLaws

variable [StandardBorelSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} (M : ConditionalLaws 𝓕)

/-! ### The payoff and its value -/

section Definitions

variable (T : ℝ≥0) (ξ : ℝ≥0 → Ω → ℝ)

/-- The expected rewards `E^P[ξ_τ]`, for `P ∈ 𝒫` and `τ ≤ T` a stopping time of `𝓕₊`. -/
def expectedRewards : Set ℝ :=
  {x | ∃ P ∈ M.laws, ∃ τ ∈ stoppingTimes 𝓕₊ 0 T, x = ∫ ω, ξ (τ ω) ω ∂P}

/-- The value `Π`: the supremum of the expected rewards. -/
noncomputable def value : ℝ := sSup (M.expectedRewards T ξ)

/-- The hypotheses on the payoff `ξ`: it is optional for `𝓕₊`, the reward of each stopping time is
integrable under each law, and the expected rewards are bounded above. Paths of `ξ` need not have
limits or be semicontinuous. -/
structure IsReward : Prop where
  isOptional : IsOptionalProcess 𝓕₊ ξ
  integrable : ∀ P ∈ M.laws, ∀ τ ∈ stoppingTimes 𝓕₊ 0 T, Integrable (fun ω ↦ ξ (τ ω) ω) P
  bddAbove : BddAbove (M.expectedRewards T ξ)

/-- The conditional value `Y_t(ω)`: the supremum of `E^Q[ξ_τ]` over the laws `Q ∈ 𝒫(t, ω)` and the
stopping times `τ` of `𝓕₊` with `t ≤ τ ≤ T`. For `t > T` the only stopping time is `T`. -/
noncomputable def condValue (t : ℝ≥0) (ω : Ω) : EReal :=
  ⨆ (Q ∈ M.condLaws t ω) (τ ∈ stoppingTimes 𝓕₊ (min t T) T)
    (_ : Integrable (fun ω' ↦ ξ (τ ω') ω') Q), ((∫ ω', ξ (τ ω') ω' ∂Q : ℝ) : EReal)

/-- The conditional value as a real number. It is finite outside a set that is null for every law
in `𝒫` (`ae_condValue_eq_coe`). -/
noncomputable def realValue (t : ℝ≥0) (ω : Ω) : ℝ := (M.condValue T ξ t ω).toReal

end Definitions

variable (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) {T : ℝ≥0} {ξ : ℝ≥0 → Ω → ℝ}

variable {M} in
/-- No law and no stopping time earn more than the value. -/
theorem IsReward.integral_le_value (hξ : M.IsReward T ξ) {P : Measure Ω} (hP : P ∈ M.laws)
    {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) : ∫ ω, ξ (τ ω) ω ∂P ≤ M.value T ξ :=
  le_csSup hξ.bddAbove ⟨P, hP, τ, hτ, rfl⟩

variable {M} in
/-- **The value is the supremum over the laws of the values under one law.** For each law the value
is the library's `stoppingValue`, over the stopping rules of `𝓕₊` with horizon `T`. -/
theorem IsReward.isLUB_stoppingValue (hξ : M.IsReward T ξ) (hne : M.laws.Nonempty) :
    IsLUB ((fun P ↦ stoppingValue P 𝓕₊ ξ T) '' M.laws) (M.value T ξ) := by
  have hle {P : Measure Ω} (hP : P ∈ M.laws) (θ : StoppingRule 𝓕₊ T) :
      ∫ ω, ξ (θ.time ω) ω ∂P ≤ M.value T ξ :=
    hξ.integral_le_value hP (stoppingTimes_zero_eq_range 𝓕₊ T ▸ mem_range_self θ)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact stoppingValue_le univ_nonempty fun θ _ ↦ hle hP θ
  · obtain ⟨P₀, hP₀⟩ := hne
    refine csSup_le ⟨_, P₀, hP₀, _, const_mem_stoppingTimes 𝓕₊ le_rfl zero_le, rfl⟩ ?_
    rintro _ ⟨P, hP, τ, hτ, rfl⟩
    rw [stoppingTimes_zero_eq_range] at hτ
    obtain ⟨θ, rfl⟩ := hτ
    exact (integral_le_stoppingValue (fun η _ ↦ hle hP η) (mem_univ θ)).trans (hx ⟨P, hP, rfl⟩)

/-! ### Laws and coded stopping times -/

section Code

variable (c : StoppingCode 𝓕) (hξm : Measurable fun p : ℝ≥0 × Ω ↦ ξ p.1 p.2)

/-- The pairs `(ω, (Q, e))` with `Q ∈ 𝒫(t, ω)` for which the reward of the stopping time with code
`e` is integrable. -/
def choices (T : ℝ≥0) (ξ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    Set (Ω × (ProbabilityMeasure Ω × (ℕ → ℕ))) :=
  {p | (p.2.1 : Measure Ω) ∈ M.condLaws t p.1 ∧
    Integrable (fun ω ↦ ξ (c.clamp (min t T) T p.2.2 ω) ω) (p.2.1 : Measure Ω)}

include hξm

omit [StandardBorelSpace Ω] in
theorem measurable_reward (s T : ℝ≥0) :
    Measurable fun p : (ℕ → ℕ) × Ω ↦ ξ (c.clamp s T p.1 p.2) p.2 :=
  hξm.comp ((c.measurable_clamp s T).prodMk measurable_snd)

omit [StandardBorelSpace Ω] in
/-- The expected reward is measurable in the law and the code. -/
theorem measurable_integral_reward (s T : ℝ≥0) :
    Measurable fun z : ProbabilityMeasure Ω × (ℕ → ℕ) ↦
      ∫ ω, ξ (c.clamp s T z.2 ω) ω ∂(z.1 : Measure Ω) :=
  ((measurable_reward c hξm s T).stronglyMeasurable.integral_probabilityMeasure).measurable.comp
    measurable_swap

theorem isMeasurableAnalytic_choices (t : ℝ≥0) :
    IsMeasurableAnalytic (M.choices c T ξ t) := by
  have h1 : IsMeasurableAnalytic {p : Ω × (ProbabilityMeasure Ω × (ℕ → ℕ)) |
      (p.2.1 : Measure Ω) ∈ M.condLaws t p.1} :=
    (M.isMeasurableAnalytic t).preimage (f := fun p : Ω × (ProbabilityMeasure Ω × (ℕ → ℕ)) ↦
      (p.1, (p.2.1 : Measure Ω))) (measurable_fst.prodMk
        (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
  have hm := measurable_reward c hξm (min t T) T
  have h2 : MeasurableSet {z : ProbabilityMeasure Ω × (ℕ → ℕ) |
      Integrable (fun ω ↦ ξ (c.clamp (min t T) T z.2 ω) ω) (z.1 : Measure Ω)} := by
    have h := (hm.eNorm.lintegral_probabilityMeasure.comp
      (measurable_swap (α := ProbabilityMeasure Ω) (β := ℕ → ℕ)))
      (measurableSet_Iio (a := (⊤ : ℝ≥0∞)))
    convert h using 1
    ext z
    have h' : AEStronglyMeasurable (fun ω ↦ ξ (c.clamp (min t T) T z.2 ω) ω) (z.1 : Measure Ω) :=
      (hm.comp measurable_prodMk_left).aestronglyMeasurable
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨h', hz⟩⟩
  exact h1.inter (h2.preimage measurable_snd).isMeasurableAnalytic

omit hξm in
theorem mem_choices_congr {t : ℝ≥0} {ω ω' : Ω} (h : ω' ∈ @measurableAtom Ω (𝓕 t) ω)
    {z : ProbabilityMeasure Ω × (ℕ → ℕ)} :
    (ω, z) ∈ M.choices c T ξ t ↔ (ω', z) ∈ M.choices c T ξ t := by
  simp only [choices, mem_ofPred_eq, M.condLaws_congr h]

omit hξm in
/-- The supremum over all stopping times is a supremum over codes. -/
theorem lt_condValue_iff {t : ℝ≥0} {ω : Ω} {a : EReal} :
    a < M.condValue T ξ t ω ↔ ∃ z : ProbabilityMeasure Ω × (ℕ → ℕ), (ω, z) ∈ M.choices c T ξ t ∧
      a < ((∫ ω', ξ (c.clamp (min t T) T z.2 ω') ω' ∂(z.1 : Measure Ω) : ℝ) : EReal) := by
  simp only [condValue, lt_iSup_iff, exists_prop]
  constructor
  · rintro ⟨Q, hQ, τ, hτ, hint, ha⟩
    have := M.isProbabilityMeasure_of_mem_condLaws hQ
    obtain ⟨e, he⟩ := c.exists_clamp_ae_eq Q hτ.2 fun r ↦
      ⟨_, by simpa only [WithTop.coe_lt_coe] using isStoppingTime_rightCont_iff.1 hτ.1 r, .rfl⟩
    have he' : (fun ω' ↦ ξ (c.clamp (min t T) T e ω') ω') =ᵐ[Q] fun ω' ↦ ξ (τ ω') ω' :=
      he.mono fun ω' h ↦ by simp only [h]
    refine ⟨(⟨Q, this⟩, e), ⟨hQ, hint.congr he'.symm⟩, ?_⟩
    rwa [← integral_congr_ae he'] at ha
  · rintro ⟨⟨Q, e⟩, ⟨hQ, hint⟩, ha⟩
    exact ⟨Q, hQ, _, c.clamp_mem_stoppingTimes (φ := fun _ ↦ e) le_rfl (min_le_right _ _)
      (@measurable_const _ _ _ (𝓕 t) _), hint, ha⟩

end Code

/-! ### Measurability -/

variable (hξ : M.IsReward T ξ)

include h𝓕 hξ

/-- The conditional value at time `t` is measurable for the universal completion of `𝓕 t`. -/
theorem measurable_condValue (t : ℝ≥0) :
    Measurable[@universalCompletion Ω (𝓕 t)] (M.condValue T ξ t) := by
  obtain ⟨c⟩ := exists_stoppingCode h𝓕
  have hξm := hξ.isOptional.measurable_uncurry
  let : MeasurableSpace Ω := @universalCompletion Ω (𝓕 t)
  refine measurable_of_Ioi fun a ↦ ?_
  clear this
  have hA : IsMeasurableAnalytic {p : Ω × (ProbabilityMeasure Ω × (ℕ → ℕ)) |
      p ∈ M.choices c T ξ t ∧
      a < ((∫ ω', ξ (c.clamp (min t T) T p.2.2 ω') ω' ∂(p.2.1 : Measure Ω) : ℝ) : EReal)} :=
    (M.isMeasurableAnalytic_choices c hξm t).inter ((measurableSet_lt measurable_const
      (measurable_coe_real_ereal.comp
        ((measurable_integral_reward c hξm (min t T) T).comp measurable_snd))).isMeasurableAnalytic)
  have hA' := isMeasurableAnalytic_of_saturated (𝓕.le t) (h𝓕 t) hA fun ω ω' z h hz ↦
    ⟨(M.mem_choices_congr c h).1 hz.1, hz.2⟩
  have hpre : M.condValue T ξ t ⁻¹' Ioi a = {ω | ∃ z, (ω, z) ∈
      {p : Ω × (ProbabilityMeasure Ω × (ℕ → ℕ)) | p ∈ M.choices c T ξ t ∧
      a < ((∫ ω', ξ (c.clamp (min t T) T p.2.2 ω') ω' ∂(p.2.1 : Measure Ω) : ℝ) : EReal)}} := by
    ext ω
    exact M.lt_condValue_iff c
  rw [hpre]
  exact @IsMeasurableAnalytic.measurableSet_universalCompletion Ω (𝓕 t) _
    (@IsMeasurableAnalytic.setOf_exists Ω _ (𝓕 t) _ _ _ hA')

/-! ### Dynamic programming -/

variable {P : Measure Ω} (hP : P ∈ M.laws)

include hP

omit h𝓕 in
/-- No stopping time after `t` does better than the conditional value. -/
theorem condExp_le_condValue {t : ℝ≥0} {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ (min t T) T) :
    ∀ᵐ ω ∂P, ((P[fun ω' ↦ ξ (τ ω') ω' | 𝓕 t] ω : ℝ) : EReal) ≤ M.condValue T ξ t ω := by
  have := M.isProbabilityMeasure hP
  have hint := hξ.integrable P hP τ (stoppingTimes_mono zero_le hτ)
  filter_upwards [condExp_ae_eq_integral_condExpKernel (𝓕.le t) hint, M.condExpKernel_mem t hP,
    hint.condExpKernel_ae (m := 𝓕 t)] with ω h1 h2 h3
  rw [h1]
  exact le_iSup₂_of_le _ h2 (le_iSup₂_of_le τ hτ (le_iSup_of_le h3 le_rfl))

/-- **Selection.** Every value below the conditional value is reached by one law and one stopping
time. -/
theorem exists_le_condExp_of_lt_condValue {t : ℝ≥0} {y : Ω → ℝ} (hy : Measurable[𝓕 t] y)
    (h : ∀ᵐ ω ∂P, (y ω : EReal) < M.condValue T ξ t ω) :
    ∃ P' ∈ M.laws, (∀ A, MeasurableSet[𝓕 t] A → P' A = P A) ∧
      ∃ τ ∈ stoppingTimes 𝓕₊ (min t T) T, ∀ᵐ ω ∂P, y ω ≤ P'[fun ω' ↦ ξ (τ ω') ω' | 𝓕 t] ω := by
  have := M.isProbabilityMeasure hP
  obtain ⟨c⟩ := exists_stoppingCode h𝓕
  have hξm := hξ.isOptional.measurable_uncurry
  have hrm := measurable_integral_reward c hξm (min t T) T
  have : Nonempty (ProbabilityMeasure Ω × (ℕ → ℕ)) := ⟨⟨P, this⟩, 0⟩
  have hA : IsMeasurableAnalytic {p : Ω × (ProbabilityMeasure Ω × (ℕ → ℕ)) |
      p ∈ M.choices c T ξ t ∧
      y p.1 < ∫ ω', ξ (c.clamp (min t T) T p.2.2 ω') ω' ∂(p.2.1 : Measure Ω)} :=
    (M.isMeasurableAnalytic_choices c hξm t).inter ((measurableSet_lt
      ((hy.mono (𝓕.le t) le_rfl).comp measurable_fst)
      (hrm.comp measurable_snd)).isMeasurableAnalytic)
  obtain ⟨φ, hφ, hφA⟩ := exists_measurable_selection (𝓕.le t) (h𝓕 t) hA
    (fun ω ω' z hω hz ↦ ⟨(M.mem_choices_congr c hω).1 hz.1, by
      rw [← eq_of_mem_measurableAtom (m := 𝓕 t) hy hω]
      exact hz.2⟩) P (h.mono fun ω hω ↦ by
        obtain ⟨z, hz, hz'⟩ := (M.lt_condValue_iff c).1 hω
        exact ⟨z, hz, EReal.coe_lt_coe_iff.1 hz'⟩)
  let κ : Ω → Measure Ω := fun ω ↦ ((φ ω).1 : Measure Ω)
  have hκ : Measurable[𝓕 t] κ := measurable_subtype_coe.comp (measurable_fst.comp hφ)
  have hκ1 : ∀ᵐ ω ∂P, ∀ A, MeasurableSet[𝓕 t] A → ω ∈ A → κ ω A = 1 :=
    hφA.mono fun ω hω A hA hωA ↦ M.apply_eq_one hω.1.1 hA hωA
  have hP' : P.bind κ ∈ M.laws := M.bind_mem t hP hκ (hφA.mono fun ω hω ↦ hω.1.1)
  have hagree (A : Set Ω) (hA : MeasurableSet[𝓕 t] A) : P.bind κ A = P A :=
    bind_apply_of_measurableSet (𝓕.le t) hκ hκ1 hA
  have hτ := c.clamp_mem_stoppingTimes (t := t) (T := T) le_rfl (min_le_right _ _)
    (measurable_snd.comp hφ)
  refine ⟨_, hP', hagree, _, hτ, ?_⟩
  have hint := hξ.integrable _ hP' _ (stoppingTimes_mono zero_le hτ)
  -- the inequality is an event of the past, so it is enough to have it under the mixture
  refine ae_of_forall_measurableSet hagree
    (@measurableSet_le _ _ _ _ _ (𝓕 t) _ _ _ _ _ hy stronglyMeasurable_condExp.measurable) ?_
  have h1 : ∀ᵐ ω ∂P.bind κ, ω ∈ {ω | y ω <
      ∫ ω', ξ (c.clamp (min t T) T (φ ω).2 ω') ω' ∂((φ ω).1 : Measure Ω)} :=
    ae_bind_mem_of_ae_mem (𝓕.le t) hκ hκ1
      (@measurableSet_lt _ _ _ _ _ (𝓕 t) _ _ _ _ _ hy (hrm.comp hφ)) (hφA.mono fun ω hω ↦ hω.2)
  filter_upwards [condExp_bind (𝓕.le t) hκ hκ1 hint, h1,
    ae_bind_mem_measurableAtom (𝓕.le t) hκ hκ1 (h𝓕 t)] with ω h1 h2 h3
  rw [h1]
  refine h2.le.trans_eq (integral_congr_ae (h3.mono fun ω' h' ↦ ?_))
  have : (φ ω).2 = (φ ω').2 :=
    eq_of_mem_measurableAtom (m := 𝓕 t) (measurable_snd.comp hφ) h'
  simp only [this, Function.comp_apply]

/-- The same with integrals over the events of the past. -/
theorem exists_setIntegral_le_of_lt_condValue {t : ℝ≥0} {y : Ω → ℝ} (hy : Measurable[𝓕 t] y)
    (hyi : Integrable y P) (h : ∀ᵐ ω ∂P, (y ω : EReal) < M.condValue T ξ t ω) :
    ∃ P' ∈ M.laws, (∀ A, MeasurableSet[𝓕 t] A → P' A = P A) ∧
      ∃ τ ∈ stoppingTimes 𝓕₊ (min t T) T, ∀ E, MeasurableSet[𝓕 t] E →
        ∫ ω in E, y ω ∂P ≤ ∫ ω in E, ξ (τ ω) ω ∂P' := by
  obtain ⟨P', hP', hagree, τ, hτ, hle⟩ := M.exists_le_condExp_of_lt_condValue h𝓕 hξ hP hy h
  have := M.isProbabilityMeasure hP'
  refine ⟨P', hP', hagree, τ, hτ, fun E hE ↦ ?_⟩
  have hint := hξ.integrable _ hP' _ (stoppingTimes_mono zero_le hτ)
  have hi := integrable_of_forall_measurableSet (𝓕.le t) hagree stronglyMeasurable_condExp
    (integrable_condExp (μ := P') (m := 𝓕 t) (f := fun ω ↦ ξ (τ ω) ω))
  calc ∫ ω in E, y ω ∂P ≤ ∫ ω in E, P'[fun ω' ↦ ξ (τ ω') ω' | 𝓕 t] ω ∂P :=
        setIntegral_mono_ae hyi.integrableOn hi.integrableOn hle
    _ = ∫ ω in E, P'[fun ω' ↦ ξ (τ ω') ω' | 𝓕 t] ω ∂P' :=
        (setIntegral_eq_of_forall_measurableSet (𝓕.le t) hagree stronglyMeasurable_condExp hE).symm
    _ = ∫ ω in E, ξ (τ ω) ω ∂P' := setIntegral_condExp (𝓕.le t) hint hE

/-- The conditional value has a version that is known at time `t`, for the restriction of `P` to
`𝓕 t`. -/
theorem exists_measurable_ae_eq_condValue (t : ℝ≥0) :
    ∃ g : Ω → EReal, Measurable[𝓕 t] g ∧ M.condValue T ξ t =ᵐ[P.trim (𝓕.le t)] g :=
  have := M.isProbabilityMeasure hP
  (@measurable_universalCompletion_iff Ω EReal (𝓕 t) _ _ _).1 (M.measurable_condValue h𝓕 hξ t)
    (P.trim (𝓕.le t)) (isProbabilityMeasure_trim (𝓕.le t) P)

/-- The conditional value is almost surely finite. -/
theorem ae_condValue_eq_coe (t : ℝ≥0) :
    ∀ᵐ ω ∂P, M.condValue T ξ t ω = (M.realValue T ξ t ω : EReal) := by
  have := M.isProbabilityMeasure hP
  obtain ⟨g, hg, hYg⟩ := M.exists_measurable_ae_eq_condValue h𝓕 hξ hP t
  have hYg' := ae_of_ae_trim (𝓕.le t) hYg
  have hle := M.condExp_le_condValue hξ hP (const_mem_stoppingTimes 𝓕₊ (min_le_right t T) le_rfl)
  set h : Ω → ℝ := P[fun ω' ↦ ξ T ω' | 𝓕 t] with hh
  have hhm : StronglyMeasurable[𝓕 t] h := stronglyMeasurable_condExp
  have hhi : Integrable h P := integrable_condExp
  let S : Set Ω := {ω | g ω = ⊤}
  have hS : MeasurableSet[𝓕 t] S := hg (measurableSet_singleton ⊤)
  have hS0 : P S = 0 := by
    by_contra hS0
    have hpos : 0 < P.real S := ENNReal.toReal_pos hS0 (measure_ne_top _ _)
    have key (n : ℕ) : n * P.real S + ∫ ω in Sᶜ, (h ω - 1) ∂P ≤ M.value T ξ := by
      classical
      let y : Ω → ℝ := S.piecewise (fun _ ↦ n) fun ω ↦ h ω - 1
      have hy : Measurable[𝓕 t] y := @Measurable.piecewise _ _ _ _ _ (𝓕 t) _ _ hS
        (@measurable_const _ _ _ (𝓕 t) _) (hhm.measurable.sub_const 1)
      have hyi : Integrable y P := Integrable.piecewise (𝓕.le t _ hS).nullMeasurableSet
        (integrable_const _).integrableOn (hhi.sub (integrable_const _)).integrableOn
      obtain ⟨P', hP', -, τ, hτ, hyle⟩ := M.exists_setIntegral_le_of_lt_condValue h𝓕 hξ hP hy hyi
        (by
          filter_upwards [hYg', hle] with ω h1 h2
          by_cases hω : ω ∈ S
          · rw [show y ω = n from piecewise_eq_of_mem _ _ _ hω, h1, show g ω = ⊤ from hω]
            exact EReal.coe_lt_top _
          · rw [show y ω = h ω - 1 from piecewise_eq_of_notMem _ _ _ hω]
            exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) h2)
      have h3 := hyle univ MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at h3
      have h4 : ∫ ω, y ω ∂P = n * P.real S + ∫ ω in Sᶜ, (h ω - 1) ∂P := by
        refine (integral_piecewise (𝓕.le t _ hS) (integrable_const _).integrableOn
          (hhi.sub (integrable_const _)).integrableOn).trans ?_
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        rfl
      rw [← h4]
      exact h3.trans (hξ.integral_le_value hP' (stoppingTimes_mono zero_le hτ))
    obtain ⟨n, hn⟩ := exists_nat_gt ((M.value T ξ - ∫ ω in Sᶜ, (h ω - 1) ∂P) / P.real S)
    rw [div_lt_iff₀ hpos] at hn
    linarith [key n]
  filter_upwards [hYg', hle, measure_eq_zero_iff_ae_notMem.1 hS0] with ω h1 h2 h3
  refine (EReal.coe_toReal ?_ ?_).symm
  · rw [h1]
    exact h3
  · exact ((EReal.bot_lt_coe _).trans_le h2).ne'

/-- The real conditional value has a real version that is known at time `t`. -/
theorem exists_stronglyMeasurable_ae_eq_realValue (t : ℝ≥0) :
    ∃ g : Ω → ℝ, StronglyMeasurable[𝓕 t] g ∧ M.realValue T ξ t =ᵐ[P.trim (𝓕.le t)] g := by
  obtain ⟨g, hg, h⟩ := M.exists_measurable_ae_eq_condValue h𝓕 hξ hP t
  exact ⟨fun ω ↦ (g ω).toReal, (measurable_ereal_toReal.comp hg).stronglyMeasurable,
    h.mono fun ω h ↦ congrArg EReal.toReal h⟩

/-- The conditional value is integrable. -/
theorem integrable_realValue (t : ℝ≥0) : Integrable (M.realValue T ξ t) P := by
  have := M.isProbabilityMeasure hP
  obtain ⟨g, hg, hYg⟩ := M.exists_stronglyMeasurable_ae_eq_realValue h𝓕 hξ hP t
  have hYg' := ae_of_ae_trim (𝓕.le t) hYg
  have hle := M.condExp_le_condValue hξ hP (const_mem_stoppingTimes 𝓕₊ (min_le_right t T) le_rfl)
  have hfin := M.ae_condValue_eq_coe h𝓕 hξ hP t
  set h : Ω → ℝ := P[fun ω' ↦ ξ T ω' | 𝓕 t] with hh
  have hhm : StronglyMeasurable[𝓕 t] h := stronglyMeasurable_condExp
  have hhi : Integrable h P := integrable_condExp
  have hhg : ∀ᵐ ω ∂P, h ω ≤ g ω := by
    filter_upwards [hYg', hle, hfin] with ω h1 h2 h3
    rw [h3, h1] at h2
    exact EReal.coe_le_coe_iff.1 h2
  have hdm : StronglyMeasurable[𝓕 t] fun ω ↦ g ω - h ω := hg.sub hhm
  have hmin (n : ℕ) : StronglyMeasurable[𝓕 t] fun ω ↦ min (g ω - h ω) n :=
    (continuous_id.min continuous_const).comp_stronglyMeasurable hdm
  have hmini (n : ℕ) : Integrable (fun ω ↦ min (g ω - h ω) n) P := by
    refine Integrable.of_bound ((hmin n).mono (𝓕.le t)).aestronglyMeasurable (n : ℝ) ?_
    filter_upwards [hhg] with ω hω
    rw [Real.norm_of_nonneg (le_min (sub_nonneg.2 hω) n.cast_nonneg)]
    exact min_le_right _ _
  have key (n : ℕ) : ∫ ω, min (g ω - h ω) n ∂P ≤ M.value T ξ + 1 - ∫ ω, h ω ∂P := by
    obtain ⟨P', hP', -, τ, hτ, hyle⟩ := M.exists_setIntegral_le_of_lt_condValue h𝓕 hξ hP
      (y := fun ω ↦ h ω + min (g ω - h ω) n - 1)
      ((hhm.add (hmin n)).measurable.sub_const 1) ((hhi.add (hmini n)).sub (integrable_const _)) (by
        filter_upwards [hYg', hfin] with ω h1 h2
        rw [h2, h1]
        exact EReal.coe_lt_coe_iff.2 (by linarith [min_le_left (g ω - h ω) n]))
    have h3 := hyle univ MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h3
    have h4 : ∫ ω, (h ω + min (g ω - h ω) n - 1) ∂P =
        ∫ ω, h ω ∂P + ∫ ω, min (g ω - h ω) n ∂P - 1 := by
      rw [integral_sub (f := fun ω ↦ h ω + min (g ω - h ω) n) (hhi.add (hmini n))
        (integrable_const _), integral_add hhi (hmini n)]
      simp
    have h5 := hξ.integral_le_value hP' (stoppingTimes_mono zero_le hτ)
    linarith
  have hd : Integrable (fun ω ↦ g ω - h ω) P := by
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ min (g ω - h ω) n) atTop (𝓝 (g ω - h ω)) := by
      refine ae_of_all _ fun ω ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (g ω - h ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      rw [min_eq_left (hn.trans (Nat.cast_le.2 hk))]
    refine ⟨(hdm.mono (𝓕.le t)).aestronglyMeasurable, ?_⟩
    have hfatou : ∫⁻ ω, ‖g ω - h ω‖ₑ ∂P ≤
        liminf (fun n : ℕ ↦ ∫⁻ ω, ‖min (g ω - h ω) n‖ₑ ∂P) atTop :=
      (lintegral_congr_ae (hlim.mono fun ω h ↦ h.eNorm.liminf_eq.symm)).trans_le
        (lintegral_liminf_le' fun n ↦ (hmini n).1.aemeasurable.eNorm)
    refine hfatou.trans_lt ?_
    refine (liminf_le_of_frequently_le' (x := ENNReal.ofReal (M.value T ξ + 1 - ∫ ω, h ω ∂P))
      (Frequently.of_forall fun n ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hmini n)]
    refine ENNReal.ofReal_le_ofReal ((integral_congr_ae ?_).trans_le (key n))
    filter_upwards [hhg] with ω hω
    exact Real.norm_of_nonneg (le_min (sub_nonneg.2 hω) n.cast_nonneg)
  refine ((hd.add hhi).congr ?_)
  filter_upwards [hYg'] with ω hω
  rw [hω]
  simp

/-- **Dynamic programming, upper half.** Whatever law in `𝒫` takes over at time `t`, no stopping
time after `t` earns more than the conditional value. -/
theorem setIntegral_le_setIntegral_realValue {t : ℝ≥0} {P' : Measure Ω} (hP' : P' ∈ M.laws)
    (h : ∀ A, MeasurableSet[𝓕 t] A → P' A = P A) {τ : Ω → ℝ≥0}
    (hτ : τ ∈ stoppingTimes 𝓕₊ (min t T) T) {E : Set Ω} (hE : MeasurableSet[𝓕 t] E) :
    ∫ ω in E, ξ (τ ω) ω ∂P' ≤ ∫ ω in E, M.realValue T ξ t ω ∂P := by
  have := M.isProbabilityMeasure hP'
  have hint := hξ.integrable _ hP' _ (stoppingTimes_mono zero_le hτ)
  obtain ⟨g, hg, hYg⟩ := M.exists_stronglyMeasurable_ae_eq_realValue h𝓕 hξ hP t
  have hYg' : M.realValue T ξ t =ᵐ[P'] g := by
    refine ae_of_ae_trim (𝓕.le t) ?_
    rw [trim_eq_of_forall_measurableSet (𝓕.le t) h]
    exact hYg
  calc ∫ ω in E, ξ (τ ω) ω ∂P'
      = ∫ ω in E, P'[fun ω' ↦ ξ (τ ω') ω' | 𝓕 t] ω ∂P' :=
        (setIntegral_condExp (𝓕.le t) hint hE).symm
    _ ≤ ∫ ω in E, M.realValue T ξ t ω ∂P' := by
        refine setIntegral_mono_ae integrable_condExp.integrableOn
          (M.integrable_realValue h𝓕 hξ hP' t).integrableOn ?_
        filter_upwards [M.condExp_le_condValue hξ hP' hτ, M.ae_condValue_eq_coe h𝓕 hξ hP' t]
          with ω h1 h2
        rw [h2] at h1
        exact EReal.coe_le_coe_iff.1 h1
    _ = ∫ ω in E, g ω ∂P' := integral_congr_ae (ae_restrict_of_ae hYg')
    _ = ∫ ω in E, g ω ∂P := setIntegral_eq_of_forall_measurableSet (𝓕.le t) h hg hE
    _ = ∫ ω in E, M.realValue T ξ t ω ∂P :=
        (integral_congr_ae (ae_restrict_of_ae (ae_of_ae_trim (𝓕.le t) hYg))).symm

/-- **Dynamic programming, lower half.** One law and one stopping time earn the conditional value up
to `ε`, on every event of the past. -/
theorem exists_setIntegral_realValue_le (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ P' ∈ M.laws, (∀ A, MeasurableSet[𝓕 t] A → P' A = P A) ∧
      ∃ τ ∈ stoppingTimes 𝓕₊ (min t T) T, ∀ E, MeasurableSet[𝓕 t] E →
        ∫ ω in E, M.realValue T ξ t ω ∂P ≤ ∫ ω in E, ξ (τ ω) ω ∂P' + ε := by
  have := M.isProbabilityMeasure hP
  obtain ⟨g, hg, hYg⟩ := M.exists_stronglyMeasurable_ae_eq_realValue h𝓕 hξ hP t
  have hYg' := ae_of_ae_trim (𝓕.le t) hYg
  have hgi : Integrable g P := (M.integrable_realValue h𝓕 hξ hP t).congr hYg'
  obtain ⟨P', hP', hagree, τ, hτ, hle⟩ := M.exists_setIntegral_le_of_lt_condValue h𝓕 hξ hP
    (y := fun ω ↦ g ω - ε) (hg.measurable.sub_const ε) (hgi.sub (integrable_const _)) (by
      filter_upwards [hYg', M.ae_condValue_eq_coe h𝓕 hξ hP t] with ω h1 h2
      rw [h2, h1]
      exact EReal.coe_lt_coe_iff.2 (by linarith))
  refine ⟨P', hP', hagree, τ, hτ, fun E hE ↦ ?_⟩
  have h1 := hle E hE
  rw [integral_sub hgi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul] at h1
  have h2 : P.real E * ε ≤ ε := mul_le_of_le_one_left hε.le measureReal_le_one
  rw [integral_congr_ae (ae_restrict_of_ae hYg')]
  linarith

/-! ### Pasting on an event -/

omit hξ in
/-- If two laws in `𝒫` agree on the events of `𝓕 t` inside `B ∈ 𝓕 t`, then the law that follows
the second on `B` and the first off `B` is in `𝒫`. -/
theorem restrict_add_restrict_mem {t : ℝ≥0} {P' : Measure Ω} (hP' : P' ∈ M.laws) {B : Set Ω}
    (hB : MeasurableSet[𝓕 t] B) (h : ∀ A, MeasurableSet[𝓕 t] A → A ⊆ B → P' A = P A) :
    P.restrict Bᶜ + P'.restrict B ∈ M.laws := by
  classical
  have := M.isProbabilityMeasure hP
  have := M.isProbabilityMeasure hP'
  let K : Ω → Measure Ω := condExpKernel P (𝓕 t)
  let K' : Ω → Measure Ω := condExpKernel P' (𝓕 t)
  have hK : Measurable[𝓕 t] K := (condExpKernel P (𝓕 t)).measurable
  have hK' : Measurable[𝓕 t] K' := (condExpKernel P' (𝓕 t)).measurable
  have hS : MeasurableSet[@universalCompletion Ω (𝓕 t)] {ω | K' ω ∈ M.condLaws t ω} := by
    have h1 := isMeasurableAnalytic_of_saturated (𝓕.le t) (h𝓕 t) (M.isMeasurableAnalytic t)
      fun ω ω' Q hω (hQ : Q ∈ M.condLaws t ω) ↦
        (show Q ∈ M.condLaws t ω' from M.condLaws_congr hω ▸ hQ)
    exact @IsMeasurableAnalytic.measurableSet_universalCompletion Ω (𝓕 t) _
      (@IsMeasurableAnalytic.preimage (Ω × Measure Ω) Ω ((𝓕 t).prod _) (𝓕 t) _ h1
        (fun ω ↦ (ω, K' ω)) (@Measurable.prodMk Ω (𝓕 t) Ω (Measure Ω) (𝓕 t) _ id K'
          (@measurable_id Ω (𝓕 t)) hK'))
  have hmem : ∀ᵐ ω ∂P, B.piecewise K' K ω ∈ M.condLaws t ω := by
    filter_upwards [M.condExpKernel_mem t hP, ae_imp_of_universalCompletion (𝓕.le t) hB h hS
      (M.condExpKernel_mem t hP')] with ω h1 h2
    by_cases hω : ω ∈ B
    · rw [piecewise_eq_of_mem _ _ _ hω]
      exact h2 hω
    · rw [piecewise_eq_of_notMem _ _ _ hω]
      exact h1
  convert M.bind_mem t hP (@Measurable.piecewise _ _ _ _ _ (𝓕 t) _ _ hB hK' hK) hmem using 1
  ext A hA
  have hBm := 𝓕.le t _ hB
  rw [Measure.bind_apply hA ((@Measurable.piecewise _ _ _ _ _ (𝓕 t) _ _ hB hK' hK).mono (𝓕.le t)
    le_rfl).aemeasurable, ← lintegral_add_compl _ hBm,
    setLIntegral_congr_fun hBm (g := fun ω ↦ K' ω A) fun ω hω ↦ by
      rw [piecewise_eq_of_mem _ _ _ hω],
    setLIntegral_congr_fun hBm.compl (g := fun ω ↦ K ω A) fun ω hω ↦ by
      rw [piecewise_eq_of_notMem _ _ _ hω],
    ← setLIntegral_eq_of_forall_subset (𝓕.le t) hB h (measurable_condExpKernel hA),
    setLIntegral_condExpKernel (𝓕.le t) P' hA hB,
    setLIntegral_condExpKernel (𝓕.le t) P hA hB.compl, add_apply,
    Measure.restrict_apply hA, Measure.restrict_apply hA, add_comm, inter_comm A, inter_comm A]

end ConditionalLaws

end MathFinLib
