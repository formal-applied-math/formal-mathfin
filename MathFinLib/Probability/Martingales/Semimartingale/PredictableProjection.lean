/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.PredictableSection
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracketIntegral
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-!
# The predictable projection

The predictable projection of a measurable process `X` is the predictable process `ᵖX` whose value
at each predictable time `τ` is the best forecast of `X_τ` from the strict past,
`ᵖX_τ 1_{τ < ∞} = E[X_τ 1_{τ < ∞} | 𝓕_{τ-}]`. The process `X` need not be adapted.

For processes with values in `[0, ∞]` the projection always exists. For real processes it is the
difference of the projections of the positive and of the negative part. A projection with finite
values exists if and only if the projection of `|X|` is finite. This covers the bounded processes
and the local martingales, whose values at a predictable time need not be integrable.

Existence is a monotone class argument: for the indicator of an event the projection is the left
limit of the càdlàg martingale of its conditional probabilities. That is optional sampling along a
sequence which announces the predictable time. Uniqueness is the predictable section theorem.

The measure is finite and the filtration satisfies the usual conditions.

## Main definitions

* `valueAt X τ`: the random variable `X_τ 1_{τ < ∞}`.
* `IsPredictableLProjection 𝓕 P X Y`: `Y` is the projection of the process `X` with values in
  `[0, ∞]`.
* `IsPredictableProjection 𝓕 P X Y`: `Y` is the projection of the real process `X`.

## Main results

* `exists_isPredictableLProjection`: existence for nonnegative measurable processes.
* `IsPredictableLProjection.ae_forall_eq`, `IsPredictableLProjection.ae_forall_le`: uniqueness up to
  indistinguishability, and monotonicity.
* `exists_isPredictableProjection_iff`, `exists_isPredictableProjection`: existence for real
  processes; bounded measurable processes have a projection.
* `isPredictableProjection_iff_condExp`, `isPredictableProjection_iff_integral`: the projection
  through conditional expectations given the strict past, and through means at predictable times.
* `IsPredictableProjection.mul_left`: predictable factors can be taken out, `ᵖ(H X) = H ᵖX`.
* `isPredictableProjection_of_indicator`: the projection is local on predictable sets.
* `MeasureTheory.Martingale.indicator_leftProcess_ae_eq_condExp`:
  `N_{τ-} 1_{τ ≤ K} = E[N_K 1_{τ ≤ K} | 𝓕_{τ-}]` for a càdlàg martingale and a predictable time.
* `ProbabilityTheory.IsLocalMartingale.isPredictableProjection`: `ᵖM = M₋` for a local martingale.
* `ProbabilityTheory.IsLocalMartingale.isPredictableProjection_jump`: `ᵖ(ΔM) = 0`.
* `IsPredictableLProjection.lintegral_lintegral_eq`, `IsPredictableProjection.integral_integral_eq`:
  `E ∫ ᵖX dA = E ∫ X dA` for a predictable increasing process `A`.
* `IsPredictableLProjection.lintegral_lintegral_eq_of_isCompensator`: `E ∫ ᵖX dA = E ∫ X dB` if `B`
  is the compensator of `A`.

## References

* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*][DellacherieMeyer1982],
  Chapter VI
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  Chapter I

## Tags

predictable projection, predictable time, strict past, local martingale, jump, compensator, dual
predictable projection, monotone class, MSC 60G07, MSC 60G40, MSC 60G44, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {τ : Ω → WithTop ℝ≥0} {G : Set Ω}

/-! ### The value of a process at a random time -/

section ValueAt

variable {β γ : Type*} [Zero β] [Zero γ] {X : ℝ≥0 → Ω → β}

/-- The value `X_τ 1_{τ < ∞}` of a process at a random time: it is `X_τ` where `τ` is finite and `0`
where `τ = ∞`. -/
noncomputable def valueAt (X : ℝ≥0 → Ω → β) (τ : Ω → WithTop ℝ≥0) : Ω → β :=
  {ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)

theorem valueAt_of_eq_coe {ω : Ω} {t : ℝ≥0} (h : τ ω = t) : valueAt X τ ω = X t ω := by
  have h1 : (t : WithTop ℝ≥0).untopA = t := WithTop.untopD_coe _ t
  rw [valueAt, indicator_of_mem (by rw [mem_ofPred_eq, h]; exact WithTop.coe_ne_top), stoppedValue,
    h, h1]

theorem valueAt_of_eq_top {ω : Ω} (h : τ ω = ⊤) : valueAt X τ ω = 0 :=
  indicator_of_notMem (fun h1 : τ ω ≠ ⊤ ↦ h1 h) _

/-- A function which maps `0` to `0` commutes with the value at a random time. -/
theorem valueAt_comp {f : β → γ} (hf : f 0 = 0) (X : ℝ≥0 → Ω → β) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    valueAt (fun t ω ↦ f (X t ω)) τ ω = f (valueAt X τ ω) := by
  cases h : τ ω with
  | top => rw [valueAt_of_eq_top h, valueAt_of_eq_top h, hf]
  | coe t => rw [valueAt_of_eq_coe h, valueAt_of_eq_coe h]

/-- The value at `τ` restricted to the event `G` is `X_τ 1_{τ < ∞}` on `G` and `0` outside. -/
theorem valueAt_piecewise_top [DecidablePred (· ∈ G)] (X : ℝ≥0 → Ω → β) (τ : Ω → WithTop ℝ≥0) :
    valueAt X (G.piecewise τ fun _ ↦ ⊤) = G.indicator (valueAt X τ) := by
  ext ω
  by_cases hω : ω ∈ G
  · rw [indicator_of_mem hω]
    cases h : τ ω with
    | top => rw [valueAt_of_eq_top h, valueAt_of_eq_top (by rwa [piecewise_eq_of_mem _ _ _ hω])]
    | coe t => rw [valueAt_of_eq_coe h, valueAt_of_eq_coe (by rwa [piecewise_eq_of_mem _ _ _ hω])]
  · rw [indicator_of_notMem hω, valueAt_of_eq_top (by rw [piecewise_eq_of_notMem _ _ _ hω])]

variable [MeasurableSpace β]

theorem measurable_valueAt (hX : Measurable (uncurry X)) (hτ : Measurable τ) :
    Measurable (valueAt X τ) :=
  (hX.comp (hτ.untopA.prodMk measurable_id)).indicator
    (hτ (measurableSet_singleton ⊤).compl)

/-- The value of a predictable process at `τ` is measurable for the strict past of `τ`. -/
theorem measurable_left_valueAt (hX : Measurable[𝓕.predictable] (uncurry X))
    (τ : Ω → WithTop ℝ≥0) : Measurable[leftMeasurableSpace 𝓕 τ] (valueAt X τ) := by
  intro s hs
  have h1 := measurableSet_left_of_predictable τ (hX hs)
  have h2 := measurableSet_left_ne_top (𝓕 := 𝓕) τ
  by_cases h0 : (0 : β) ∈ s
  · convert! h1.union h2.compl using 1
    ext ω
    cases h : τ ω with
    | top => simp [valueAt_of_eq_top h, h, h0]
    | coe t =>
      have h3 : (τ ω).untopA = t := by rw [h]; exact WithTop.untopD_coe _ t
      have h4 : τ ω ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
      simp [valueAt_of_eq_coe h, h3, h4]
  · convert! h1 using 1
    ext ω
    cases h : τ ω with
    | top => simp [valueAt_of_eq_top h, h, h0]
    | coe t =>
      have h3 : (τ ω).untopA = t := by rw [h]; exact WithTop.untopD_coe _ t
      have h4 : τ ω ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
      simp [valueAt_of_eq_coe h, h3, h4]

end ValueAt

/-! ### The projection of a nonnegative process -/

section LProjection

variable {X X' Y Y' H : ℝ≥0 → Ω → ℝ≥0∞}

/-- `Y` is the **predictable projection** of the process `X` with values in `[0, ∞]`: it is
predictable, and `Y_τ 1_{τ < ∞} = E[X_τ 1_{τ < ∞} | 𝓕_{τ-}]` almost surely, for every predictable
time `τ`. The definition is meant for a finite measure and a measurable `X`, as in the theorems
below. -/
structure IsPredictableLProjection (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ≥0∞) : Prop where
  measurable : Measurable[𝓕.predictable] (uncurry Y)
  ae_eq_condLExp : ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ →
    valueAt Y τ =ᵐ[P] P⁻[valueAt X τ | leftMeasurableSpace 𝓕 τ]

variable [IsFiniteMeasure P]

/-- A predictable process is the projection of `X` if and only if it has the same mean as `X` at
every predictable time. -/
theorem isPredictableLProjection_iff (hY : Measurable[𝓕.predictable] (uncurry Y)) :
    IsPredictableLProjection 𝓕 P X Y ↔ ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ →
      ∫⁻ ω, valueAt Y τ ω ∂P = ∫⁻ ω, valueAt X τ ω ∂P := by
  refine ⟨fun h τ hτ ↦ ?_, fun h ↦ ⟨hY, fun τ hτ ↦ ?_⟩⟩
  · rw [lintegral_congr_ae (h.ae_eq_condLExp τ hτ),
      lintegral_condLExp (leftMeasurableSpace_le hτ.isStoppingTime)]
  · classical
    have hle := leftMeasurableSpace_le hτ.isStoppingTime
    refine ae_eq_condLExp hle P _ (measurable_left_valueAt hY τ) fun s hs ↦ ?_
    have h1 := h _ (hτ.piecewise_top hs)
    rwa [valueAt_piecewise_top, valueAt_piecewise_top, lintegral_indicator (hle s hs),
      lintegral_indicator (hle s hs)] at h1

theorem IsPredictableLProjection.lintegral_valueAt_eq (h : IsPredictableLProjection 𝓕 P X Y)
    (hτ : IsPredictableTime 𝓕 τ) : ∫⁻ ω, valueAt Y τ ω ∂P = ∫⁻ ω, valueAt X τ ω ∂P :=
  (isPredictableLProjection_iff h.measurable).1 h τ hτ

/-- A predictable process is its own projection. -/
theorem isPredictableLProjection_self (hX : Measurable[𝓕.predictable] (uncurry X)) :
    IsPredictableLProjection 𝓕 P X X :=
  (isPredictableLProjection_iff hX).2 fun _ _ ↦ rfl

theorem IsPredictableLProjection.add (h : IsPredictableLProjection 𝓕 P X Y)
    (h' : IsPredictableLProjection 𝓕 P X' Y') (hX : Measurable (uncurry X)) :
    IsPredictableLProjection 𝓕 P (fun t ω ↦ X t ω + X' t ω) fun t ω ↦ Y t ω + Y' t ω := by
  have e (Z Z' : ℝ≥0 → Ω → ℝ≥0∞) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
      valueAt (fun t ω ↦ Z t ω + Z' t ω) τ ω = valueAt Z τ ω + valueAt Z' τ ω := by
    cases h : τ ω with
    | top => simp [valueAt_of_eq_top h]
    | coe t => simp [valueAt_of_eq_coe h]
  refine (isPredictableLProjection_iff (h.measurable.add h'.measurable)).2 fun τ hτ ↦ ?_
  have hm := hτ.isStoppingTime.measurable'
  simp only [e]
  rw [lintegral_add_left (measurable_valueAt hX hm), lintegral_add_left (measurable_valueAt
    (h.measurable.mono 𝓕.predictable_le_prod le_rfl) hm), h.lintegral_valueAt_eq hτ,
    h'.lintegral_valueAt_eq hτ]

/-- **Predictable factors can be taken out**: `ᵖ(H X) = H ᵖX` for a predictable `H ≥ 0`. -/
theorem IsPredictableLProjection.mul_left (h : IsPredictableLProjection 𝓕 P X Y)
    (hX : Measurable (uncurry X)) (hH : Measurable[𝓕.predictable] (uncurry H)) :
    IsPredictableLProjection 𝓕 P (fun t ω ↦ H t ω * X t ω) fun t ω ↦ H t ω * Y t ω := by
  classical
  have e (Z : ℝ≥0 → Ω → ℝ≥0∞) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
      valueAt (fun t ω ↦ H t ω * Z t ω) τ ω = valueAt Z τ ω * valueAt H τ ω := by
    cases h : τ ω with
    | top => simp [valueAt_of_eq_top h]
    | coe t => simp [valueAt_of_eq_coe h, mul_comm]
  refine (isPredictableLProjection_iff (hH.mul h.measurable)).2 fun τ hτ ↦ ?_
  have hm := hτ.isStoppingTime.measurable'
  have hle := leftMeasurableSpace_le hτ.isStoppingTime
  have hYm := measurable_valueAt (h.measurable.mono 𝓕.predictable_le_prod le_rfl) hm
  have hXm := measurable_valueAt hX hm
  have hHl := measurable_left_valueAt hH τ
  -- the measures with densities `Y_τ` and `X_τ` agree on the strict past
  have h1 : (P.withDensity (valueAt Y τ)).trim hle = (P.withDensity (valueAt X τ)).trim hle := by
    refine @Measure.ext _ (_) _ _ fun s hs ↦ ?_
    have h2 := h.lintegral_valueAt_eq (hτ.piecewise_top hs)
    rwa [valueAt_piecewise_top, valueAt_piecewise_top, lintegral_indicator (hle s hs),
      lintegral_indicator (hle s hs), ← withDensity_apply _ (hle s hs),
      ← withDensity_apply _ (hle s hs), ← trim_measurableSet_eq hle hs,
      ← trim_measurableSet_eq hle hs] at h2
  simp only [e]
  have h3 (f : Ω → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ ω, f ω * valueAt H τ ω ∂P = ∫⁻ ω, valueAt H τ ω ∂(P.withDensity f).trim hle := by
    rw [lintegral_trim hle hHl, lintegral_withDensity_eq_lintegral_mul _ hf (hHl.mono hle le_rfl)]
    rfl
  rw [h3 _ hYm, h3 _ hXm, h1]

theorem IsPredictableLProjection.indicator (h : IsPredictableLProjection 𝓕 P X Y)
    (hX : Measurable (uncurry X)) {E : Set (ℝ≥0 × Ω)} (hE : MeasurableSet[𝓕.predictable] E) :
    IsPredictableLProjection 𝓕 P (fun t ω ↦ E.indicator (uncurry X) (t, ω))
      fun t ω ↦ E.indicator (uncurry Y) (t, ω) := by
  classical
  have h1 := h.mul_left hX (H := fun t ω ↦ E.indicator (fun _ ↦ 1) (t, ω))
    (@Measurable.indicator _ _ (_) _ _ _ _ (@measurable_const _ _ _ (_) 1) hE)
  convert! h1 using 3 with t ω t ω
  all_goals by_cases hz : (t, ω) ∈ E <;> simp [hz]

section Usual

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- Predictable processes are compared through their means at predictable times. -/
theorem ae_forall_le_of_lintegral_valueAt_le (hY : Measurable[𝓕.predictable] (uncurry Y))
    (hY' : Measurable[𝓕.predictable] (uncurry Y'))
    (h : ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ →
      ∫⁻ ω, valueAt Y τ ω ∂P ≤ ∫⁻ ω, valueAt Y' τ ω ∂P) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ Y' t ω := by
  classical
  refine ae_forall_le_of_predictableTimes hY hY' fun τ hτ ↦ ?_
  have hle := leftMeasurableSpace_le hτ.isStoppingTime
  have h1 : valueAt Y τ ≤ᵐ[P.trim hle] valueAt Y' τ := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_left_valueAt hY τ)
      fun s hs _ ↦ ?_
    have h2 := h _ (hτ.piecewise_top hs)
    rwa [valueAt_piecewise_top, valueAt_piecewise_top, lintegral_indicator (hle s hs),
      lintegral_indicator (hle s hs), ← setLIntegral_trim hle (measurable_left_valueAt hY τ) hs,
      ← setLIntegral_trim hle (measurable_left_valueAt hY' τ) hs] at h2
  filter_upwards [ae_le_of_ae_le_trim h1] with ω h2 t ht
  rwa [valueAt_of_eq_coe ht, valueAt_of_eq_coe ht] at h2

/-- **The projection is monotone.** -/
theorem IsPredictableLProjection.ae_forall_le (h : IsPredictableLProjection 𝓕 P X Y)
    (h' : IsPredictableLProjection 𝓕 P X' Y') (hX : ∀ᵐ ω ∂P, ∀ t, X t ω ≤ X' t ω) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω ≤ Y' t ω := by
  refine ae_forall_le_of_lintegral_valueAt_le h.measurable h'.measurable fun τ hτ ↦ ?_
  rw [h.lintegral_valueAt_eq hτ, h'.lintegral_valueAt_eq hτ]
  refine lintegral_mono_ae (hX.mono fun ω h1 ↦ ?_)
  cases h2 : τ ω with
  | top => rw [valueAt_of_eq_top h2, valueAt_of_eq_top h2]
  | coe t =>
    rw [valueAt_of_eq_coe h2, valueAt_of_eq_coe h2]
    exact h1 t

/-- **The projection is unique** up to indistinguishability. -/
theorem IsPredictableLProjection.ae_forall_eq (h : IsPredictableLProjection 𝓕 P X Y)
    (h' : IsPredictableLProjection 𝓕 P X' Y') (hX : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Y' t ω := by
  filter_upwards [h.ae_forall_le h' (hX.mono fun ω h1 t ↦ (h1 t).le),
    h'.ae_forall_le h (hX.mono fun ω h1 t ↦ (h1 t).ge)] with ω h1 h2 t
  exact (h1 t).antisymm (h2 t)

/-- The projection commutes with the limit of an increasing sequence. -/
theorem isPredictableLProjection_iSup {X Y : ℕ → ℝ≥0 → Ω → ℝ≥0∞}
    (hX : ∀ n, Measurable (uncurry (X n))) (hm : ∀ t ω, Monotone fun n ↦ X n t ω)
    (h : ∀ n, IsPredictableLProjection 𝓕 P (X n) (Y n)) :
    IsPredictableLProjection 𝓕 P (fun t ω ↦ ⨆ n, X n t ω) fun t ω ↦ ⨆ n, Y n t ω := by
  have e (Z : ℕ → ℝ≥0 → Ω → ℝ≥0∞) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
      valueAt (fun t ω ↦ ⨆ n, Z n t ω) τ ω = ⨆ n, valueAt (Z n) τ ω := by
    cases h : τ ω with
    | top => simp [valueAt_of_eq_top h]
    | coe t => simp [valueAt_of_eq_coe h]
  refine (isPredictableLProjection_iff (@Measurable.iSup _ _ _ _ _ (_) _ _ _ _ _ _
    fun n ↦ (h n).measurable)).2 fun τ hτ ↦ ?_
  have hτm := hτ.isStoppingTime.measurable'
  have h1 (n : ℕ) := (h n).ae_forall_le (h (n + 1)) (.of_forall fun ω t ↦ hm t ω n.le_succ)
  simp only [e]
  rw [lintegral_iSup_ae (fun n ↦ measurable_valueAt
      ((h n).measurable.mono 𝓕.predictable_le_prod le_rfl) hτm) fun n ↦ (h1 n).mono fun ω h2 ↦ ?_,
    lintegral_iSup (fun n ↦ measurable_valueAt (hX n) hτm) fun n m hnm ω ↦ ?_]
  · exact iSup_congr fun n ↦ (h n).lintegral_valueAt_eq hτ
  · cases h : τ ω with
    | top => simp [valueAt_of_eq_top h]
    | coe t => simpa [valueAt_of_eq_coe h] using hm t ω hnm
  · cases h : τ ω with
    | top => simp [valueAt_of_eq_top h]
    | coe t => simpa [valueAt_of_eq_coe h] using h2 t

end Usual

/-- The projection of a series of nonnegative processes. -/
theorem isPredictableLProjection_tsum {X Y : ℕ → ℝ≥0 → Ω → ℝ≥0∞}
    (hX : ∀ n, Measurable (uncurry (X n)))
    (h : ∀ n, IsPredictableLProjection 𝓕 P (X n) (Y n)) :
    IsPredictableLProjection 𝓕 P (fun t ω ↦ ∑' n, X n t ω) fun t ω ↦ ∑' n, Y n t ω := by
  have e (Z : ℕ → ℝ≥0 → Ω → ℝ≥0∞) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
      valueAt (fun t ω ↦ ∑' n, Z n t ω) τ ω = ∑' n, valueAt (Z n) τ ω := by
    cases h : τ ω with
    | top => simp [valueAt_of_eq_top h]
    | coe t => simp [valueAt_of_eq_coe h]
  refine (isPredictableLProjection_iff (@Measurable.tsum _ _ _ (_) _ _ _ _ _ _ _ _ _ _ _ _
    fun n ↦ (h n).measurable)).2 fun τ hτ ↦ ?_
  have hτm := hτ.isStoppingTime.measurable'
  simp only [e]
  rw [lintegral_tsum fun n ↦ (measurable_valueAt
    ((h n).measurable.mono 𝓕.predictable_le_prod le_rfl) hτm).aemeasurable,
    lintegral_tsum fun n ↦ (measurable_valueAt (hX n) hτm).aemeasurable]
  exact tsum_congr fun n ↦ (h n).lintegral_valueAt_eq hτ

end LProjection

/-! ### Martingales at predictable times -/

section Martingale

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {N : ℝ≥0 → Ω → ℝ}

private lemma indicator_valueAt_piecewise_top [DecidablePred (· ∈ G)] (Z : ℝ≥0 → Ω → ℝ)
    (K : ℝ≥0) : {ω | G.piecewise τ (fun _ ↦ ⊤) ω ≤ K}.indicator
      (valueAt Z (G.piecewise τ fun _ ↦ ⊤))
        = G.indicator ({ω | τ ω ≤ K}.indicator (valueAt Z τ)) := by
  rw [valueAt_piecewise_top, setOf_piecewise_top_le, indicator_indicator, indicator_indicator,
    inter_right_comm, inter_self]

/-- The left limit of a martingale at a strictly positive predictable time has the mean of the
martingale. -/
private lemma integral_leftProcess_of_pos (hN : Martingale N 𝓕 P) (hc : ∀ ω, IsCadlag (N · ω))
    (hτ : IsPredictableTime 𝓕 τ) (h0 : ∀ ω, 0 < τ ω) (K : ℝ≥0) :
    Integrable ({ω | τ ω ≤ K}.indicator (valueAt (fun t ω ↦ leftProcess N (t, ω)) τ)) P ∧
      ∫ ω, {ω | τ ω ≤ K}.indicator (valueAt (fun t ω ↦ leftProcess N (t, ω)) τ) ω ∂P
        = ∫ ω, {ω | τ ω ≤ K}.indicator (N K) ω ∂P := by
  have hs := hτ.isStoppingTime
  obtain ⟨ρ, hρ, -, hρe⟩ := exists_announcing_of_measurableSet_graph (P := P) hs h0
    ((isPredictableTime_iff_measurableSet_graph hs).1 hτ)
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (K : WithTop ℝ≥0) (ρ n ω) with hσd
  have hσ (n : ℕ) : IsStoppingTime 𝓕 (σ n) := (isStoppingTime_const 𝓕 K).min (hρ n)
  have hA (n : ℕ) : MeasurableSet[(hσ n).measurableSpace] {ω | ρ n ω < K} := by
    convert! (hσ n).measurableSet_lt' K using 1
    ext ω
    exact ⟨fun h ↦ show min (K : WithTop ℝ≥0) (ρ n ω) < K from min_lt_of_right_lt h,
      fun h ↦ (min_lt_iff.1 (show min (K : WithTop ℝ≥0) (ρ n ω) < K from h)).resolve_left
      (lt_irrefl _)⟩
  have hA' (n : ℕ) : MeasurableSet {ω | ρ n ω < K} := (hσ n).measurableSpace_le _ (hA n)
  have hv (n : ℕ) : stoppedValue N (σ n) =ᵐ[P] P[N K | (hσ n).measurableSpace] :=
    hN.stoppedValue_ae_eq_condExp_of_le_const' (fun ω ↦ (hc ω).isRightContinuous) (hσ n)
      fun ω ↦ min_le_left _ _
  have hvi (n : ℕ) : Integrable (stoppedValue N (σ n)) P := integrable_condExp.congr (hv n).symm
  set f : ℕ → Ω → ℝ := fun n ↦ {ω | ρ n ω < K}.indicator (stoppedValue N (σ n)) with hf
  have hfi (n : ℕ) : Integrable (f n) P := (hvi n).indicator (hA' n)
  have hle (n : ℕ) : (‖f n ·‖ₑ) ≤ᵐ[P] (‖(P[N K | (hσ n).measurableSpace]) ·‖ₑ) := by
    filter_upwards [hv n] with ω hω
    rw [← hω]
    exact eNorm_indicator_le_eNorm_self _ _
  have hu := (hN.integrable K).uniformIntegrable_condExp fun n ↦ (hσ n).measurableSpace_le
  have hfu : UniformIntegrable f 1 P :=
    ⟨hu.unifIntegrable.ae_mono (fun n ↦ (hfi n).aestronglyMeasurable) hle,
      (iSup_mono fun n ↦ eLpNorm_mono_eNorm_ae (hfi n).aestronglyMeasurable (hle n)).trans_lt
        hu.iSup_eLpNorm_lt⟩
  -- the limits along the announcing sequence
  have hmem : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (ω ∈ {ω | ρ n ω < K} ↔ ω ∈ {ω | τ ω ≤ K}) := by
    filter_upwards [hρe] with ω ⟨h1, h2⟩
    rcases le_or_gt (τ ω) K with h | h
    · exact .of_forall fun n ↦ iff_of_true ((h1 n).trans_le h) h
    · filter_upwards [h2.eventually_const_lt h] with n hn
      exact iff_of_false hn.not_gt h.not_ge
  have hlim : ∀ᵐ ω ∂P, Tendsto (f · ω) atTop
      (𝓝 ({ω | τ ω ≤ K}.indicator (valueAt (fun t ω ↦ leftProcess N (t, ω)) τ) ω)) := by
    filter_upwards [hρe, hmem] with ω ⟨h1, h2⟩ h3
    cases h : τ ω with
    | top =>
      have h4 : ω ∉ {ω | τ ω ≤ K} := by
        rw [mem_ofPred_eq, h]
        exact (WithTop.coe_lt_top K).not_ge
      rw [indicator_of_notMem h4]
      refine tendsto_const_nhds.congr' (h3.mono fun n hn ↦ ?_)
      exact (indicator_of_notMem (fun h5 ↦ h4 (hn.1 h5)) _).symm
    | coe t =>
      by_cases h4 : ω ∈ {ω | τ ω ≤ K}
      · rw [indicator_of_mem h4, valueAt_of_eq_coe h]
        have h5 (n : ℕ) : ((ρ n ω).untopA : WithTop ℝ≥0) = ρ n ω :=
          WithTop.coe_untopA ((h1 n).trans_le le_top).ne
        have h6 (n : ℕ) : (ρ n ω).untopA < t := by
          rw [← WithTop.coe_lt_coe, h5, ← h]
          exact h1 n
        have h7 : Tendsto (fun n ↦ (ρ n ω).untopA) atTop (𝓝[<] t) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall h6⟩
          have h8 := (WithTop.tendsto_untopA (a := τ ω)
            (by rw [h]; exact WithTop.coe_ne_top)).comp h2
          rwa [show (τ ω).untopA = t by rw [h]; exact WithTop.untopD_coe _ t] at h8
        refine ((tendsto_leftProcess ((hc ω).tendsto_nhdsLT t)).comp h7).congr' ?_
        filter_upwards [h3] with n hn
        have h9 : ρ n ω < K := hn.2 h4
        rw [hf]
        simp only
        rw [indicator_of_mem h9, stoppedValue, hσd]
        simp only
        rw [min_eq_right h9.le, comp_apply]
      · rw [indicator_of_notMem h4]
        refine tendsto_const_nhds.congr' (h3.mono fun n hn ↦ ?_)
        exact (indicator_of_notMem (fun h5 ↦ h4 (hn.1 h5)) _).symm
  have hgi := hfu.integrable_of_ae_tendsto hlim
  refine ⟨hgi, tendsto_nhds_unique (tendsto_integral_of_L1' _ (.of_forall hfi)
    (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ (hfi n).aestronglyMeasurable) (memLp_one_iff_integrable.2 hgi) hfu.unifIntegrable
      hlim)) ?_⟩
  have h1 (n : ℕ) : ∫ ω, {ω | ρ n ω < K}.indicator (N K) ω ∂P = ∫ ω, f n ω ∂P := by
    rw [integral_indicator (hA' n), hf, integral_indicator (hA' n),
      ← setIntegral_condExp (hσ n).measurableSpace_le (hN.integrable K) (hA n)]
    exact setIntegral_congr_ae (hA' n) ((hv n).mono fun ω h _ ↦ h.symm)
  refine Tendsto.congr h1 (tendsto_integral_of_dominated_convergence (‖N K ·‖)
    (fun n ↦ ((hN.integrable K).indicator (hA' n)).aestronglyMeasurable) (hN.integrable K).norm
    (fun n ↦ .of_forall fun ω ↦ norm_indicator_le_norm_self _ _) ?_)
  filter_upwards [hmem] with ω h2
  refine tendsto_const_nhds.congr' (h2.mono fun n hn ↦ ?_)
  beta_reduce
  by_cases h3 : ω ∈ {ω | τ ω ≤ K}
  · rw [indicator_of_mem h3, indicator_of_mem (hn.2 h3)]
  · rw [indicator_of_notMem h3, indicator_of_notMem fun h4 ↦ h3 (hn.1 h4)]

/-- The left limit of a martingale at a predictable time has the mean of the martingale. -/
private lemma integral_leftProcess (hN : Martingale N 𝓕 P) (hc : ∀ ω, IsCadlag (N · ω))
    (hτ : IsPredictableTime 𝓕 τ) (K : ℝ≥0) :
    Integrable ({ω | τ ω ≤ K}.indicator (valueAt (fun t ω ↦ leftProcess N (t, ω)) τ)) P ∧
      ∫ ω, {ω | τ ω ≤ K}.indicator (valueAt (fun t ω ↦ leftProcess N (t, ω)) τ) ω ∂P
        = ∫ ω, {ω | τ ω ≤ K}.indicator (N K) ω ∂P := by
  classical
  have h0 : MeasurableSet[𝓕 0] {ω | τ ω ≤ (0 : ℝ≥0)} := hτ.isStoppingTime 0
  have h0' := 𝓕.le 0 _ h0
  set G : Set Ω := {ω | τ ω ≤ (0 : ℝ≥0)}ᶜ with hG
  have hGl : MeasurableSet[leftMeasurableSpace 𝓕 τ] G := (measurableSet_left_le_coe τ 0).compl
  obtain ⟨h1, h2⟩ := integral_leftProcess_of_pos hN hc (hτ.piecewise_top hGl) (fun ω ↦ by
    by_cases h : ω ∈ G
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact not_le.1 h
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact WithTop.coe_lt_top 0) K
  have e (Z Z' : Ω → ℝ) (hZ : ∀ ω ∈ {ω | τ ω ≤ (0 : ℝ≥0)}, Z ω = Z' ω) :
      {ω | τ ω ≤ K}.indicator Z = G.indicator ({ω | τ ω ≤ K}.indicator Z)
        + {ω | τ ω ≤ (0 : ℝ≥0)}.indicator Z' := by
    ext ω
    rw [Pi.add_apply]
    by_cases h : ω ∈ {ω | τ ω ≤ (0 : ℝ≥0)}
    · have h4 : ω ∈ {ω | τ ω ≤ K} :=
        le_trans (show τ ω ≤ (0 : ℝ≥0) from h) (WithTop.coe_le_coe.2 zero_le)
      rw [indicator_of_mem h, indicator_of_mem h4, indicator_of_notMem (notMem_compl_iff.2 h),
        hZ ω h, zero_add]
    · rw [indicator_of_notMem h, add_zero, indicator_of_mem (s := G) h]
  have e1 := e (valueAt (fun t ω ↦ leftProcess N (t, ω)) τ) (N 0) fun ω h ↦ by
    have h3 : τ ω = (0 : ℝ≥0) := le_antisymm h (bot_le (a := τ ω))
    rw [valueAt_of_eq_coe h3, leftProcess_zero]
  have e2 := e (N K) (N K) fun ω _ ↦ rfl
  rw [indicator_valueAt_piecewise_top] at h1 h2
  rw [setOf_piecewise_top_le, ← indicator_indicator] at h2
  have h3 := (hN.integrable 0).indicator h0'
  refine ⟨e1 ▸ h1.add h3, ?_⟩
  rw [e1, e2, integral_add' h1 h3, integral_add' ?_ ((hN.integrable K).indicator h0'), h2,
    integral_indicator h0', integral_indicator h0', hN.setIntegral_eq zero_le h0]
  exact ((hN.integrable K).indicator (𝓕.le K _ (hτ.isStoppingTime K))).indicator h0'.compl

/-- **The left limit of a martingale at a predictable time is its conditional expectation given the
strict past**: `N_{τ-} 1_{τ ≤ K} = E[N_K 1_{τ ≤ K} | 𝓕_{τ-}]` for a martingale `N` with càdlàg
paths, a predictable time `τ` and every number `K`. -/
theorem _root_.MeasureTheory.Martingale.indicator_leftProcess_ae_eq_condExp
    (hN : Martingale N 𝓕 P) (hc : ∀ ω, IsCadlag (N · ω))
    (hτ : IsPredictableTime 𝓕 τ) (K : ℝ≥0) :
    {ω | τ ω ≤ K}.indicator (valueAt (fun t ω ↦ leftProcess N (t, ω)) τ)
      =ᵐ[P] P[{ω | τ ω ≤ K}.indicator (N K) | leftMeasurableSpace 𝓕 τ] := by
  classical
  have hle := leftMeasurableSpace_le hτ.isStoppingTime
  have hK := measurableSet_left_le_coe (𝓕 := 𝓕) τ K
  refine ae_eq_condExp_of_forall_setIntegral_eq hle
    ((hN.integrable K).indicator (hle _ hK)) (fun s hs _ ↦
      (integral_leftProcess hN hc hτ K).1.integrableOn) (fun s hs _ ↦ ?_)
    ((measurable_left_valueAt (X := fun t ω ↦ leftProcess N (t, ω))
      (stronglyMeasurable_leftProcess hN.stronglyAdapted hc).measurable
      τ).indicator hK).stronglyMeasurable.aestronglyMeasurable
  have h1 := (integral_leftProcess hN hc (hτ.piecewise_top hs) K).2
  rwa [indicator_valueAt_piecewise_top, setOf_piecewise_top_le, ← indicator_indicator,
    integral_indicator (hle s hs),
    integral_indicator (hle s hs)] at h1

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
private lemma valueAt_indicator_Iic {β : Type*} [Zero β] (Z : ℝ≥0 → Ω → β) (K : ℝ≥0) :
    valueAt (fun t ω ↦ (Iic K ×ˢ univ).indicator (uncurry Z) (t, ω)) τ
      = {ω | τ ω ≤ K}.indicator (valueAt Z τ) := by
  ext ω
  cases h : τ ω with
  | top => rw [valueAt_of_eq_top h, indicator_apply_eq_zero.2 fun _ ↦ valueAt_of_eq_top h]
  | coe t =>
    have h1 : ω ∈ {ω | τ ω ≤ K} ↔ (t, ω) ∈ Iic K ×ˢ (univ : Set Ω) := by
      rw [mem_ofPred_eq, h, WithTop.coe_le_coe]
      simp
    rw [valueAt_of_eq_coe h]
    by_cases h2 : ω ∈ {ω | τ ω ≤ K}
    · rw [indicator_of_mem h2, indicator_of_mem (h1.1 h2), valueAt_of_eq_coe h, uncurry]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 ↦ h2 (h1.2 h3)]

/-- The projection of the indicator of an event `B`, as a process constant in time up to `K`, is the
left limit of the càdlàg martingale of the conditional probabilities of `B`. -/
private lemma isPredictableLProjection_Iic (hN : Martingale N 𝓕 P) (hc : ∀ ω, IsCadlag (N · ω))
    {B : Set Ω} (hB : MeasurableSet B) (K : ℝ≥0)
    (hNK : N K =ᵐ[P] P[B.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 K]) :
    IsPredictableLProjection 𝓕 P
      (fun t ω ↦ (Iic K ×ˢ univ).indicator (uncurry fun _ ω ↦ B.indicator 1 ω) (t, ω))
      fun t ω ↦ (Iic K ×ˢ univ).indicator
        (uncurry fun t ω ↦ ENNReal.ofReal (leftProcess N (t, ω))) (t, ω) := by
  have hm : Measurable[𝓕.predictable] ((Iic K ×ˢ univ).indicator
      (uncurry fun t ω ↦ ENNReal.ofReal (leftProcess N (t, ω)))) :=
    @Measurable.indicator _ _ (_) _ _ _ _
      (stronglyMeasurable_leftProcess hN.stronglyAdapted hc).measurable.ennreal_ofReal
      (measurableSet_predictable_Iic_prod .univ)
  refine (isPredictableLProjection_iff (Y := fun t ω ↦ (Iic K ×ˢ univ).indicator
    (uncurry fun t ω ↦ ENNReal.ofReal (leftProcess N (t, ω))) (t, ω)) hm).2 fun τ hτ ↦ ?_
  have hKm := hτ.isStoppingTime K
  have hle := leftMeasurableSpace_le hτ.isStoppingTime
  have h01 (ω : Ω) : 0 ≤ B.indicator (fun _ ↦ (1 : ℝ)) ω :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have h0 : 0 ≤ᵐ[P] N K := by
    filter_upwards [hNK, condExp_nonneg (m := 𝓕 K) (μ := P) (.of_forall h01)] with ω h1 h2
    rwa [h1]
  have hi := (hN.integrable K).indicator (𝓕.le K _ hKm)
  have h1 := condLExp_ofReal (leftMeasurableSpace 𝓕 τ) hi (h0.mono fun ω h ↦
    indicator_apply_nonneg fun _ ↦ h)
  have h2 := condLExp_ofReal (𝓕 K) ((integrable_const (μ := P) (1 : ℝ)).indicator hB)
    (.of_forall h01)
  have h3 : (fun ω ↦ ENNReal.ofReal (B.indicator (fun _ ↦ (1 : ℝ)) ω)) = B.indicator 1 := by
    ext ω
    by_cases h : ω ∈ B <;> simp [h]
  rw [h3] at h2
  rw [valueAt_indicator_Iic, valueAt_indicator_Iic, lintegral_indicator (𝓕.le K _ hKm),
    lintegral_indicator (𝓕.le K _ hKm)]
  calc ∫⁻ ω in {ω | τ ω ≤ K}, valueAt (fun t ω ↦ ENNReal.ofReal (leftProcess N (t, ω))) τ ω ∂P
      = ∫⁻ ω, P⁻[fun ω ↦ ENNReal.ofReal ({ω | τ ω ≤ K}.indicator (N K) ω)
          | leftMeasurableSpace 𝓕 τ] ω ∂P := by
        rw [← lintegral_indicator (𝓕.le K _ hKm)]
        refine lintegral_congr_ae ?_
        filter_upwards [h1, hN.indicator_leftProcess_ae_eq_condExp hc hτ K] with ω h4 h5
        rw [h4, ← h5]
        by_cases h : ω ∈ {ω | τ ω ≤ K}
        · rw [indicator_of_mem h, indicator_of_mem h, valueAt_comp ENNReal.ofReal_zero]
        · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
    _ = ∫⁻ ω in {ω | τ ω ≤ K}, ENNReal.ofReal (N K ω) ∂P := by
        rw [lintegral_condLExp hle, ← lintegral_indicator (𝓕.le K _ hKm)]
        refine lintegral_congr fun ω ↦ ?_
        by_cases h : ω ∈ {ω | τ ω ≤ K}
        · rw [indicator_of_mem h, indicator_of_mem h]
        · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
    _ = ∫⁻ ω in {ω | τ ω ≤ K}, B.indicator 1 ω ∂P := by
        rw [← setLIntegral_condLExp (𝓕.le K) P (B.indicator 1) hKm]
        refine setLIntegral_congr_fun_ae (𝓕.le K _ hKm) ?_
        filter_upwards [h2, hNK] with ω h4 h5 _
        rw [h4, h5]
    _ = ∫⁻ ω in {ω | τ ω ≤ K}, valueAt (fun _ ω ↦ B.indicator 1 ω) τ ω ∂P := by
        refine setLIntegral_congr_fun (𝓕.le K _ hKm) fun ω h ↦ ?_
        cases h4 : τ ω with
        | top =>
          rw [mem_ofPred_eq, h4] at h
          exact absurd h (WithTop.coe_lt_top K).not_ge
        | coe t => rw [valueAt_of_eq_coe h4]

/-- The projection of a measurable rectangle. -/
private lemma exists_isPredictableLProjection_prod {C : Set ℝ≥0} (hC : MeasurableSet C)
    {B : Set Ω} (hB : MeasurableSet B) :
    ∃ Y, IsPredictableLProjection 𝓕 P (fun t ω ↦ (C ×ˢ B).indicator 1 (t, ω)) Y := by
  set ξ : Ω → ℝ := B.indicator fun _ ↦ 1
  have hN₀ : Martingale (fun t ↦ P[ξ | 𝓕 t]) 𝓕 P := martingale_condExp ξ 𝓕 P
  set U := cadlagModifReal fun t ↦ P[ξ | 𝓕 t] with hU
  have hUe (t : ℝ≥0) : U t =ᵐ[P] P[ξ | 𝓕 t] := hN₀.cadlagModifReal_ae_eq t
  have hUm : Martingale U 𝓕 P := ⟨stronglyAdapted_cadlagModifReal hN₀.isRealQuasimartingale,
    fun s t hst ↦ (condExp_congr_ae (hUe t)).trans ((hN₀.2 s t hst).trans (hUe s).symm)⟩
  have hBm : Measurable (uncurry fun (_ : ℝ≥0) ω ↦ B.indicator (1 : Ω → ℝ≥0∞) ω) :=
    (measurable_one.indicator hB).comp measurable_snd
  have h1 := isPredictableLProjection_iSup (𝓕 := 𝓕) (P := P)
    (X := fun n t ω ↦ (Iic (n : ℝ≥0) ×ˢ univ).indicator
      (uncurry fun _ ω ↦ B.indicator (1 : Ω → ℝ≥0∞) ω) (t, ω)) (fun n ↦
        hBm.indicator (measurableSet_Iic.prod .univ)) (fun t ω n m hnm ↦
          indicator_le_indicator_of_subset (prod_mono_left (Iic_subset_Iic.2 (Nat.cast_le.2 hnm)))
            (fun _ ↦ zero_le) _)
    fun n ↦ isPredictableLProjection_Iic hUm (fun ω ↦ isCadlag_cadlagModifReal ω) hB n (hUe n)
  have h2 : (fun t ω ↦ ⨆ n : ℕ, (Iic (n : ℝ≥0) ×ˢ univ).indicator
      (uncurry fun _ ω ↦ B.indicator (1 : Ω → ℝ≥0∞) ω) (t, ω)) = fun _ ω ↦ B.indicator 1 ω := by
    ext t ω
    refine le_antisymm (iSup_le fun n ↦ indicator_le_self' (fun _ _ ↦ zero_le) _) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine le_iSup_of_le n ?_
    rw [indicator_of_mem (show (t, ω) ∈ Iic (n : ℝ≥0) ×ˢ univ from ⟨hn, mem_univ _⟩)]
    rfl
  rw [h2] at h1
  have h3 : (fun t ω ↦ (C ×ˢ B).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω)) = fun t ω ↦
      (C ×ˢ univ).indicator (uncurry fun _ ω ↦ B.indicator 1 ω) (t, ω) := by
    ext t ω
    by_cases h3 : t ∈ C <;> by_cases h4 : ω ∈ B <;> simp [h3, h4, indicator]
  rw [h3]
  exact ⟨_, h1.indicator hBm (measurableSet_predictable_prod_univ hC)⟩

/-- **Every nonnegative measurable process has a predictable projection.** -/
theorem exists_isPredictableLProjection {X : ℝ≥0 → Ω → ℝ≥0∞} (hX : Measurable (uncurry X)) :
    ∃ Y, IsPredictableLProjection 𝓕 P X Y := by
  -- the indicators of measurable sets
  have h1 (E : Set (ℝ≥0 × Ω)) (hE : MeasurableSet E) :
      ∃ Y, IsPredictableLProjection 𝓕 P (fun t ω ↦ E.indicator 1 (t, ω)) Y := by
    induction E, hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
    | empty =>
      simp only [indicator_empty]
      exact ⟨_, isPredictableLProjection_self (@measurable_const _ _ _ (_) 0)⟩
    | basic E hE =>
      obtain ⟨C, hC, B, hB, rfl⟩ := hE
      exact exists_isPredictableLProjection_prod hC hB
    | compl E hE ih =>
      obtain ⟨Y, hY⟩ := ih
      have h2 := hY.ae_forall_le (isPredictableLProjection_self (𝓕 := 𝓕) (P := P)
        (X := fun _ _ ↦ 1) (@measurable_const _ _ _ (_) 1)) (.of_forall fun ω t ↦
          indicator_le_self' (fun _ _ ↦ zero_le) _)
      refine ⟨fun t ω ↦ 1 - Y t ω, (isPredictableLProjection_iff
        (@Measurable.const_sub _ _ _ _ _ (_) _ hY.measurable 1)).2 fun τ hτ ↦ ?_⟩
      have hτm := hτ.isStoppingTime.measurable'
      have hEm : Measurable (uncurry fun t ω ↦ E.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω)) :=
        measurable_one.indicator hE
      have hYm := hY.measurable.mono 𝓕.predictable_le_prod le_rfl
      have e (Z : ℝ≥0 → Ω → ℝ≥0∞) (ω : Ω) : valueAt (fun t ω ↦ 1 - Z t ω) τ ω
          = valueAt (fun _ _ ↦ 1) τ ω - valueAt Z τ ω := by
        cases h : τ ω with
        | top => simp [valueAt_of_eq_top h]
        | coe t => simp [valueAt_of_eq_coe h]
      have e1 : (fun t ω ↦ Eᶜ.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω))
          = fun t ω ↦ 1 - E.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω) := by
        ext t ω
        by_cases h : (t, ω) ∈ E <;> simp [h]
      have h3 (Z : ℝ≥0 → Ω → ℝ≥0∞) (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω ≤ 1) :
          valueAt Z τ ≤ᵐ[P] valueAt (fun _ _ ↦ 1) τ := by
        filter_upwards [hZ] with ω h
        cases h1 : τ ω with
        | top => simp [valueAt_of_eq_top h1]
        | coe t => simpa [valueAt_of_eq_coe h1] using h t
      have h4 : ∫⁻ ω, valueAt (fun t ω ↦ E.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω)) τ ω ∂P ≠ ∞ := by
        refine ne_top_of_le_ne_top (measure_ne_top P univ) ?_
        rw [← lintegral_one]
        refine lintegral_mono fun ω ↦ ?_
        cases h1 : τ ω with
        | top => simp [valueAt_of_eq_top h1]
        | coe t =>
          rw [valueAt_of_eq_coe h1]
          exact indicator_le_self' (fun _ _ ↦ zero_le) _
      rw [e1]
      simp only [e]
      rw [lintegral_sub (measurable_valueAt hYm hτm) (by rwa [hY.lintegral_valueAt_eq hτ])
        (h3 Y h2), lintegral_sub (measurable_valueAt hEm hτm) h4 (h3 _ (.of_forall fun ω t ↦
          indicator_le_self' (fun _ _ ↦ zero_le) _)), hY.lintegral_valueAt_eq hτ]
    | iUnion E hd hE ih =>
      choose Y hY using ih
      have e : (fun t ω ↦ (⋃ n, E n).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω)) = fun t ω ↦
          ∑' n, (E n).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω) := ?_
      · rw [e]
        exact ⟨_, isPredictableLProjection_tsum (fun n ↦ measurable_one.indicator (hE n)) hY⟩
      ext t ω
      by_cases h : (t, ω) ∈ ⋃ n, E n
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h
        rw [indicator_of_mem h, tsum_eq_single n fun m hm ↦ ?_, indicator_of_mem hn]
        exact indicator_of_notMem (fun h1 ↦ disjoint_left.1 (hd hm) h1 hn) _
      · rw [indicator_of_notMem h]
        refine (tsum_eq_zero_iff.2 fun n ↦ ?_).symm
        exact indicator_of_notMem (fun h1 ↦ h (mem_iUnion.2 ⟨n, h1⟩)) _
  suffices ∀ f : ℝ≥0 × Ω → ℝ≥0∞, Measurable f →
      ∃ Y, IsPredictableLProjection 𝓕 P (fun t ω ↦ f (t, ω)) Y from this _ hX
  intro f hf
  refine Measurable.ennreal_induction (motive := fun f ↦
    ∃ Y, IsPredictableLProjection 𝓕 P (fun t ω ↦ f (t, ω)) Y) ?_ ?_ ?_ hf
  · intro c E hE
    obtain ⟨Y, hY⟩ := h1 E hE
    have e : (fun t ω ↦ E.indicator (fun _ ↦ c) (t, ω)) = fun t ω ↦
        c * E.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (t, ω) := by
      ext t ω
      by_cases h : (t, ω) ∈ E <;> simp [h]
    rw [e]
    exact ⟨_, hY.mul_left (measurable_one.indicator hE) (H := fun _ _ ↦ c)
      (@measurable_const _ _ _ (_) c)⟩
  · rintro f g - hf hg ⟨Y, hY⟩ ⟨Z, hZ⟩
    exact ⟨_, hY.add hZ hf⟩
  · intro f hf hm ih
    choose Y hY using ih
    exact ⟨_, isPredictableLProjection_iSup hf (fun t ω n m hnm ↦ hm hnm (t, ω)) hY⟩

end Martingale

/-! ### The projection of a real process -/

section Real

variable {X X' Y Y' H : ℝ≥0 → Ω → ℝ}

/-- `Y` is the **predictable projection** `ᵖX` of the real process `X`: the projections of the
positive and of the negative part of `X` are finite, and the predictable process `Y` is their
difference. For a process with integrable values at the predictable times this says that
`Y_τ 1_{τ < ∞} = E[X_τ 1_{τ < ∞} | 𝓕_{τ-}]` for every predictable time `τ`
(`isPredictableProjection_iff_condExp`).

This is the projection with finite values. Jacod and Shiryaev (I.2.28) also project processes for
which one of the two parts is infinite, with values in `(-∞, ∞]`; that case is
`IsPredictableLProjection` for each part. -/
structure IsPredictableProjection (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) : Prop where
  isStronglyPredictable : IsStronglyPredictable 𝓕 Y
  exists_eq_sub : ∃ A B : ℝ≥0 → Ω → ℝ≥0∞,
    IsPredictableLProjection 𝓕 P (fun t ω ↦ ENNReal.ofReal (X t ω)) A ∧
    IsPredictableLProjection 𝓕 P (fun t ω ↦ ENNReal.ofReal (-X t ω)) B ∧
    ∀ᵐ ω ∂P, ∀ t, A t ω ≠ ∞ ∧ B t ω ≠ ∞ ∧ Y t ω = (A t ω).toReal - (B t ω).toReal

/-- A predictable process is its own projection. -/
theorem isPredictableProjection_self [IsFiniteMeasure P] (hX : IsStronglyPredictable 𝓕 X) :
    IsPredictableProjection 𝓕 P X X :=
  ⟨hX, _, _, isPredictableLProjection_self hX.measurable.ennreal_ofReal,
    isPredictableLProjection_self hX.measurable.neg.ennreal_ofReal, .of_forall fun ω t ↦
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, by
        rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]⟩⟩

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **The projection is unique** up to indistinguishability. -/
theorem IsPredictableProjection.ae_forall_eq (h : IsPredictableProjection 𝓕 P X Y)
    (h' : IsPredictableProjection 𝓕 P X' Y') (hX : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Y' t ω := by
  obtain ⟨A, B, hA, hB, hY⟩ := h.exists_eq_sub
  obtain ⟨A', B', hA', hB', hY'⟩ := h'.exists_eq_sub
  filter_upwards [hY, hY', hA.ae_forall_eq hA' (hX.mono fun ω h t ↦ by rw [h t]),
    hB.ae_forall_eq hB' (hX.mono fun ω h t ↦ by rw [h t])] with ω h1 h2 h3 h4 t
  rw [(h1 t).2.2, (h2 t).2.2, h3 t, h4 t]

/-- The projection of a difference `U - V` of nonnegative processes is the difference of the
projections `C` and `D`, if these are finite. The relation `X = U - V` is written as
`X⁺ + V = X⁻ + U`. -/
theorem isPredictableProjection_of_add_eq {U V C D : ℝ≥0 → Ω → ℝ≥0∞}
    (hX : Measurable (uncurry X)) (hY : IsStronglyPredictable 𝓕 Y)
    (hU : IsPredictableLProjection 𝓕 P U C) (hV : IsPredictableLProjection 𝓕 P V D)
    (h : ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (X t ω) + V t ω = ENNReal.ofReal (-X t ω) + U t ω)
    (hYe : ∀ᵐ ω ∂P, ∀ t, C t ω ≠ ∞ ∧ D t ω ≠ ∞ ∧ Y t ω = (C t ω).toReal - (D t ω).toReal) :
    IsPredictableProjection 𝓕 P X Y := by
  obtain ⟨A, hA⟩ := exists_isPredictableLProjection (𝓕 := 𝓕) (P := P)
    (X := fun t ω ↦ ENNReal.ofReal (X t ω)) hX.ennreal_ofReal
  obtain ⟨B, hB⟩ := exists_isPredictableLProjection (𝓕 := 𝓕) (P := P)
    (X := fun t ω ↦ ENNReal.ofReal (-X t ω)) hX.neg.ennreal_ofReal
  have h1 := (hA.add hV hX.ennreal_ofReal).ae_forall_eq (hB.add hU hX.neg.ennreal_ofReal) h
  have h2 := hA.ae_forall_le hU (h.mono fun ω h1 t ↦ by
    rcases le_total 0 (X t ω) with h2 | h2
    · have h3 := h1 t
      rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h2), zero_add] at h3
      exact h3 ▸ le_self_add
    · rw [ENNReal.ofReal_of_nonpos h2]
      exact zero_le)
  have h3 := hB.ae_forall_le hV (h.mono fun ω h1 t ↦ by
    rcases le_total 0 (X t ω) with h2 | h2
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h2)]
      exact zero_le
    · have h3 := h1 t
      rw [ENNReal.ofReal_of_nonpos h2, zero_add] at h3
      exact h3 ▸ le_self_add)
  refine ⟨hY, A, B, hA, hB, ?_⟩
  filter_upwards [h1, h2, h3, hYe] with ω h1 h2 h3 h4 t
  obtain ⟨h5, h6, h7⟩ := h4 t
  have h8 := ne_top_of_le_ne_top h5 (h2 t)
  have h9 := ne_top_of_le_ne_top h6 (h3 t)
  refine ⟨h8, h9, ?_⟩
  have h10 := congrArg ENNReal.toReal (h1 t)
  rw [ENNReal.toReal_add h8 h6, ENNReal.toReal_add h9 h5] at h10
  linarith

/-- **A real process has a predictable projection with finite values if and only if the projection
of its absolute value is finite.** -/
theorem exists_isPredictableProjection_iff (hX : Measurable (uncurry X)) :
    (∃ Y, IsPredictableProjection 𝓕 P X Y) ↔
      ∃ A, IsPredictableLProjection 𝓕 P (fun t ω ↦ ‖X t ω‖ₑ) A ∧ ∀ᵐ ω ∂P, ∀ t, A t ω ≠ ∞ := by
  have e : (fun t ω ↦ ‖X t ω‖ₑ) = fun t ω ↦ ENNReal.ofReal (X t ω) + ENNReal.ofReal (-X t ω) := by
    ext t ω
    rcases le_total 0 (X t ω) with h | h
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero, Real.eNorm_eq_ofReal h]
    · rw [ENNReal.ofReal_of_nonpos h, zero_add, ← eNorm_neg, Real.eNorm_eq_ofReal (neg_nonneg.2 h)]
  refine ⟨fun ⟨Y, hY⟩ ↦ ?_, fun ⟨C, hC, hCf⟩ ↦ ?_⟩
  · obtain ⟨A, B, hA, hB, hf⟩ := hY.exists_eq_sub
    exact ⟨_, e ▸ hA.add hB hX.ennreal_ofReal, hf.mono fun ω h t ↦
      ENNReal.add_ne_top.2 ⟨(h t).1, (h t).2.1⟩⟩
  · obtain ⟨A, hA⟩ := exists_isPredictableLProjection (𝓕 := 𝓕) (P := P)
      (X := fun t ω ↦ ENNReal.ofReal (X t ω)) hX.ennreal_ofReal
    obtain ⟨B, hB⟩ := exists_isPredictableLProjection (𝓕 := 𝓕) (P := P)
      (X := fun t ω ↦ ENNReal.ofReal (-X t ω)) hX.neg.ennreal_ofReal
    have h1 := hA.ae_forall_le hC (.of_forall fun ω t ↦ Real.ofReal_le_eNorm _)
    have h2 := hB.ae_forall_le hC (.of_forall fun ω t ↦
      (Real.ofReal_le_eNorm _).trans_eq (eNorm_neg _))
    refine ⟨fun t ω ↦ (A t ω).toReal - (B t ω).toReal,
      (hA.measurable.ennreal_toReal.sub hB.measurable.ennreal_toReal).stronglyMeasurable,
      A, B, hA, hB, ?_⟩
    filter_upwards [h1, h2, hCf] with ω h1 h2 h3 t
    exact ⟨ne_top_of_le_ne_top (h3 t) (h1 t), ne_top_of_le_ne_top (h3 t) (h2 t), rfl⟩

/-- **Every bounded measurable process has a predictable projection.** -/
theorem exists_isPredictableProjection {c : ℝ} (hX : Measurable (uncurry X))
    (hc : ∀ᵐ ω ∂P, ∀ t, |X t ω| ≤ c) : ∃ Y, IsPredictableProjection 𝓕 P X Y := by
  obtain ⟨A, hA⟩ := exists_isPredictableLProjection (𝓕 := 𝓕) (P := P)
    (X := fun t ω ↦ ‖X t ω‖ₑ) hX.eNorm
  refine (exists_isPredictableProjection_iff hX).2 ⟨A, hA, ?_⟩
  have h1 := hA.ae_forall_le (isPredictableLProjection_self (𝓕 := 𝓕) (P := P)
    (X := fun _ _ ↦ ENNReal.ofReal c) (@measurable_const _ _ _ (_) _)) (hc.mono fun ω h t ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (h t))
  exact h1.mono fun ω h t ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h t)

/-- **The projection is additive.** -/
theorem IsPredictableProjection.add (h : IsPredictableProjection 𝓕 P X Y)
    (h' : IsPredictableProjection 𝓕 P X' Y') (hX : Measurable (uncurry X))
    (hX' : Measurable (uncurry X')) :
    IsPredictableProjection 𝓕 P (fun t ω ↦ X t ω + X' t ω) fun t ω ↦ Y t ω + Y' t ω := by
  obtain ⟨A, B, hA, hB, hY⟩ := h.exists_eq_sub
  obtain ⟨A', B', hA', hB', hY'⟩ := h'.exists_eq_sub
  refine isPredictableProjection_of_add_eq (hX.add hX')
    (h.isStronglyPredictable.add h'.isStronglyPredictable) (hA.add hA' hX.ennreal_ofReal)
    (hB.add hB' hX.neg.ennreal_ofReal) (.of_forall fun ω t ↦ ?_) ?_
  · rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_add, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true,
      ENNReal.add_eq_top, or_self, ENNReal.toReal_ofReal']
    have e (x : ℝ) : max x 0 - max (-x) 0 = x := max_zero_sub_max_neg_zero_eq_self x
    linarith [e (X t ω), e (X' t ω), e (X t ω + X' t ω)]
  · filter_upwards [hY, hY'] with ω h1 h2 t
    obtain ⟨h3, h4, h5⟩ := h1 t
    obtain ⟨h6, h7, h8⟩ := h2 t
    refine ⟨by finiteness, by finiteness, ?_⟩
    rw [ENNReal.toReal_add h3 h6, ENNReal.toReal_add h4 h7, h5, h8]
    ring

/-- **Predictable factors can be taken out**: `ᵖ(H X) = H ᵖX` for a predictable process `H`. -/
theorem IsPredictableProjection.mul_left (h : IsPredictableProjection 𝓕 P X Y)
    (hX : Measurable (uncurry X)) (hH : IsStronglyPredictable 𝓕 H) :
    IsPredictableProjection 𝓕 P (fun t ω ↦ H t ω * X t ω) fun t ω ↦ H t ω * Y t ω := by
  obtain ⟨A, B, hA, hB, hY⟩ := h.exists_eq_sub
  have hHm : Measurable[𝓕.predictable] (uncurry fun t ω ↦ ENNReal.ofReal (H t ω)) :=
    hH.measurable.ennreal_ofReal
  have hHn : Measurable[𝓕.predictable] (uncurry fun t ω ↦ ENNReal.ofReal (-H t ω)) :=
    hH.measurable.neg.ennreal_ofReal
  have hle := 𝓕.predictable_le_prod
  have hXp : Measurable (uncurry fun t ω ↦ ENNReal.ofReal (X t ω)) := hX.ennreal_ofReal
  have hXn : Measurable (uncurry fun t ω ↦ ENNReal.ofReal (-X t ω)) := hX.neg.ennreal_ofReal
  have e (x : ℝ) : max x 0 - max (-x) 0 = x := max_zero_sub_max_neg_zero_eq_self x
  refine isPredictableProjection_of_add_eq ((hH.measurable.mono hle le_rfl).mul hX)
    (hH.mul h.isStronglyPredictable)
    ((hA.mul_left hXp hHm).add (hB.mul_left hXn hHn) ((hHm.mono hle le_rfl).mul hXp))
    ((hB.mul_left hXn hHm).add (hA.mul_left hXp hHn) ((hHm.mono hle le_rfl).mul hXn))
    (.of_forall fun ω t ↦ ?_) ?_
  · rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_add, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true,
      ENNReal.add_eq_top, or_self, ENNReal.toReal_mul, ENNReal.mul_eq_top, and_false, false_and,
      ENNReal.toReal_ofReal']
    have h1 : H t ω * X t ω
        = (max (H t ω) 0 - max (-H t ω) 0) * (max (X t ω) 0 - max (-X t ω) 0) := by rw [e, e]
    linarith [e (H t ω * X t ω)]
  · filter_upwards [hY] with ω h1 t
    obtain ⟨h3, h4, h5⟩ := h1 t
    refine ⟨by finiteness, by finiteness, ?_⟩
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, h5, ENNReal.toReal_ofReal',
      ENNReal.toReal_ofReal']
    linear_combination (-((A t ω).toReal - (B t ω).toReal)) * e (H t ω)

theorem IsPredictableProjection.sub (h : IsPredictableProjection 𝓕 P X Y)
    (h' : IsPredictableProjection 𝓕 P X' Y') (hX : Measurable (uncurry X))
    (hX' : Measurable (uncurry X')) :
    IsPredictableProjection 𝓕 P (fun t ω ↦ X t ω - X' t ω) fun t ω ↦ Y t ω - Y' t ω := by
  have h1 := h'.mul_left hX' (H := fun _ _ ↦ -1)
    (show StronglyMeasurable[𝓕.predictable] fun _ : ℝ≥0 × Ω ↦ (-1 : ℝ) from
      @stronglyMeasurable_const _ _ (_) _ _)
  have h2 := h.add h1 hX (hX'.const_mul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h2

omit [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- **The projection at a predictable time is a conditional expectation given the strict past**, if
the value of the process there is integrable. -/
theorem IsPredictableProjection.valueAt_ae_eq (h : IsPredictableProjection 𝓕 P X Y)
    (hτ : IsPredictableTime 𝓕 τ) (hi : Integrable (valueAt X τ) P) :
    valueAt Y τ =ᵐ[P] P[valueAt X τ | leftMeasurableSpace 𝓕 τ] := by
  obtain ⟨A, B, hA, hB, hY⟩ := h.exists_eq_sub
  have hn : Integrable (fun ω ↦ -valueAt X τ ω) P := hi.neg
  have h1 (f : Ω → ℝ) (hf : Integrable f P) :
      (fun ω ↦ (P⁻[fun ω ↦ ENNReal.ofReal (f ω) | leftMeasurableSpace 𝓕 τ] ω).toReal)
        =ᵐ[P] P[fun ω ↦ max (f ω) 0 | leftMeasurableSpace 𝓕 τ] := by
    simpa only [ENNReal.toReal_ofReal'] using
      toReal_condLExp (leftMeasurableSpace 𝓕 τ) hf.aemeasurable.ennreal_ofReal
        hf.lintegral_lt_top.ne
  have e1 : valueAt (fun t ω ↦ ENNReal.ofReal (X t ω)) τ
      = fun ω ↦ ENNReal.ofReal (valueAt X τ ω) :=
    funext fun ω ↦ valueAt_comp (f := ENNReal.ofReal) ENNReal.ofReal_zero X τ ω
  have e2 : valueAt (fun t ω ↦ ENNReal.ofReal (-X t ω)) τ
      = fun ω ↦ ENNReal.ofReal (-valueAt X τ ω) :=
    funext fun ω ↦ valueAt_comp (f := fun x ↦ ENNReal.ofReal (-x)) (by simp) X τ ω
  have h2 := hA.ae_eq_condLExp τ hτ
  have h3 := hB.ae_eq_condLExp τ hτ
  rw [e1] at h2
  rw [e2] at h3
  have h4 : P[valueAt X τ | leftMeasurableSpace 𝓕 τ]
      =ᵐ[P] P[fun ω ↦ max (valueAt X τ ω) 0 | leftMeasurableSpace 𝓕 τ]
        - P[fun ω ↦ max (-valueAt X τ ω) 0 | leftMeasurableSpace 𝓕 τ] := by
    refine (condExp_congr_ae (.of_forall fun ω ↦ ?_)).trans
      (condExp_sub hi.pos_part hn.pos_part _)
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  filter_upwards [hY, h1 _ hi, h1 _ hn, h2, h3, h4] with ω h5 h6 h7 h8 h9 h10
  rw [h10, Pi.sub_apply, ← h6, ← h7, ← h8, ← h9]
  cases h : τ ω with
  | top => simp [valueAt_of_eq_top h]
  | coe t => rw [valueAt_of_eq_coe h, valueAt_of_eq_coe h, valueAt_of_eq_coe h, (h5 t).2.2]

/-- **The projection through conditional expectations.** Let the values of `X` at the predictable
times be integrable. Then the predictable process `Y` is the projection of `X` if and only if
`Y_τ 1_{τ < ∞} = E[X_τ 1_{τ < ∞} | 𝓕_{τ-}]` for every predictable time `τ`. -/
theorem isPredictableProjection_iff_condExp (hX : Measurable (uncurry X))
    (hY : IsStronglyPredictable 𝓕 Y)
    (hi : ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ → Integrable (valueAt X τ) P) :
    IsPredictableProjection 𝓕 P X Y ↔ ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ →
      valueAt Y τ =ᵐ[P] P[valueAt X τ | leftMeasurableSpace 𝓕 τ] := by
  refine ⟨fun h τ hτ ↦ h.valueAt_ae_eq hτ (hi τ hτ), fun h ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_isPredictableLProjection (𝓕 := 𝓕) (P := P)
    (X := fun t ω ↦ ‖X t ω‖ₑ) hX.eNorm
  -- the projection of `|X|` is finite, since it is finite at every predictable time
  have h1 : ∀ᵐ ω ∂P, ∀ t, A t ω ≠ ∞ := by
    have hE : MeasurableSet[𝓕.predictable] (uncurry A ⁻¹' {∞}) :=
      hA.measurable (measurableSet_singleton _)
    have h2 := (measure_snd_image_eq_zero_iff (P := P) hE).2 fun τ hτ ↦ ?_
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with ω h3 t h4
      exact h3 ⟨(t, ω), h4, rfl⟩
    · have h3 : ∫⁻ ω, valueAt (fun t ω ↦ ‖X t ω‖ₑ) τ ω ∂P ≠ ∞ := by
        simp only [valueAt_comp (f := fun x : ℝ ↦ ‖x‖ₑ) eNorm_zero]
        exact (hi τ hτ).2.ne
      filter_upwards [hA.ae_eq_condLExp τ hτ, condLExp_ne_top h3] with ω h4 h5 t ht h6
      rw [← h4, valueAt_of_eq_coe ht] at h5
      exact h5 h6
  obtain ⟨Z, hZ⟩ := (exists_isPredictableProjection_iff hX).2 ⟨A, hA, h1⟩
  have h2 := ae_forall_eq_of_predictableTimes (P := P) hZ.isStronglyPredictable.measurable
    hY.measurable fun τ hτ ↦ by
      filter_upwards [hZ.valueAt_ae_eq hτ (hi τ hτ), h τ hτ] with ω h3 h4 t ht
      rw [← valueAt_of_eq_coe (X := Z) ht, ← valueAt_of_eq_coe (X := Y) ht, h3, h4]
  obtain ⟨B, C, hB, hC, h3⟩ := hZ.exists_eq_sub
  refine ⟨hY, B, C, hB, hC, ?_⟩
  filter_upwards [h2, h3] with ω h4 h5 t
  exact ⟨(h5 t).1, (h5 t).2.1, h4 t ▸ (h5 t).2.2⟩

/-- **The projection through means.** Let the values of `X` and of the predictable process `Y` at
the predictable times be integrable. Then `Y` is the projection of `X` if and only if
`E[Y_τ 1_{τ < ∞}] = E[X_τ 1_{τ < ∞}]` for every predictable time `τ`. -/
theorem isPredictableProjection_iff_integral (hX : Measurable (uncurry X))
    (hY : IsStronglyPredictable 𝓕 Y)
    (hi : ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ → Integrable (valueAt X τ) P)
    (hYi : ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ → Integrable (valueAt Y τ) P) :
    IsPredictableProjection 𝓕 P X Y ↔ ∀ τ : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 τ →
      ∫ ω, valueAt Y τ ω ∂P = ∫ ω, valueAt X τ ω ∂P := by
  classical
  rw [isPredictableProjection_iff_condExp hX hY hi]
  refine ⟨fun h τ hτ ↦ ?_, fun h τ hτ ↦ ?_⟩
  · rw [integral_congr_ae (h τ hτ), integral_condExp (leftMeasurableSpace_le hτ.isStoppingTime)]
  · have hle := leftMeasurableSpace_le hτ.isStoppingTime
    refine ae_eq_condExp_of_forall_setIntegral_eq hle (hi τ hτ)
      (fun s _ _ ↦ (hYi τ hτ).integrableOn) (fun s hs _ ↦ ?_)
      (measurable_left_valueAt hY.measurable τ).stronglyMeasurable.aestronglyMeasurable
    have h1 := h _ (hτ.piecewise_top hs)
    rwa [valueAt_piecewise_top, valueAt_piecewise_top, integral_indicator (hle s hs),
      integral_indicator (hle s hs)] at h1

/-- **The projection is local**: if predictable sets `Eₙ` cover all times and `1_{Eₙ} Y` is the
projection of `1_{Eₙ} X` for each `n`, then `Y` is the projection of `X`. -/
theorem isPredictableProjection_of_indicator {E : ℕ → Set (ℝ≥0 × Ω)}
    (hX : Measurable (uncurry X)) (hY : IsStronglyPredictable 𝓕 Y)
    (hE : ∀ n, MeasurableSet[𝓕.predictable] (E n)) (hc : ∀ᵐ ω ∂P, ∀ t, ∃ n, (t, ω) ∈ E n)
    (h : ∀ n, IsPredictableProjection 𝓕 P (fun t ω ↦ (E n).indicator (uncurry X) (t, ω))
      fun t ω ↦ (E n).indicator (uncurry Y) (t, ω)) :
    IsPredictableProjection 𝓕 P X Y := by
  choose A B hA hB hf using fun n ↦ (h n).exists_eq_sub
  have hXp : Measurable (uncurry fun t ω ↦ ENNReal.ofReal (X t ω)) := hX.ennreal_ofReal
  have hXn : Measurable (uncurry fun t ω ↦ ENNReal.ofReal (-X t ω)) := hX.neg.ennreal_ofReal
  obtain ⟨C, hC⟩ := exists_isPredictableLProjection (𝓕 := 𝓕) (P := P) hXp
  obtain ⟨D, hD⟩ := exists_isPredictableLProjection (𝓕 := 𝓕) (P := P) hXn
  have h1 (n : ℕ) := (hA n).ae_forall_eq (hC.indicator hXp (hE n)) (.of_forall fun ω t ↦ by
    by_cases h : (t, ω) ∈ E n <;> simp [h])
  have h2 (n : ℕ) := (hB n).ae_forall_eq (hD.indicator hXn (hE n)) (.of_forall fun ω t ↦ by
    by_cases h : (t, ω) ∈ E n <;> simp [h])
  refine ⟨hY, C, D, hC, hD, ?_⟩
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, ae_all_iff.2 hf, hc] with ω h1 h2 h3 h4 t
  obtain ⟨n, hn⟩ := h4 t
  have h5 := h3 n t
  rwa [h1, h2, indicator_of_mem hn, indicator_of_mem hn, indicator_of_mem hn] at h5

end Real

/-! ### The projection of a local martingale -/

section LocalMartingale

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] {M N : ℝ≥0 → Ω → ℝ}

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] in
/-- Optional sampling for the value at a stopping time bounded by `K`. -/
private lemma integral_indicator_valueAt (hN : Martingale N 𝓕 P) (hc : ∀ ω, IsCadlag (N · ω))
    (hτ : IsStoppingTime 𝓕 τ) (K : ℝ≥0) :
    Integrable ({ω | τ ω ≤ K}.indicator (valueAt N τ)) P ∧
      ∫ ω, {ω | τ ω ≤ K}.indicator (valueAt N τ) ω ∂P
        = ∫ ω, {ω | τ ω ≤ K}.indicator (N K) ω ∂P := by
  have hK := 𝓕.le K _ (hτ K)
  have h1 := hN.stoppedValue_ae_eq_condExp_of_le_const' (fun ω ↦ (hc ω).isRightContinuous)
    (hτ.min_const K) fun ω ↦ min_le_right _ _
  have e : {ω | τ ω ≤ K}.indicator (valueAt N τ)
      = {ω | τ ω ≤ K}.indicator (stoppedValue N fun ω ↦ min (τ ω) K) := by
    refine indicator_congr fun ω (h : τ ω ≤ K) ↦ ?_
    rw [valueAt, indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from
      (h.trans_lt (WithTop.coe_lt_top K)).ne), stoppedValue, stoppedValue, min_eq_left h]
  rw [e]
  refine ⟨(integrable_condExp.congr h1.symm).indicator hK, ?_⟩
  rw [integral_indicator hK, integral_indicator hK,
    ← setIntegral_condExp (hτ.min_const K).measurableSpace_le (hN.integrable K)
      ((hτ.measurableSet_min_const_iff _).2 ⟨hτ.measurableSet_le' K, hτ K⟩)]
  exact setIntegral_congr_ae hK (h1.mono fun ω h _ ↦ h)

/-- The projection of a martingale on a bounded time interval is its left limit. -/
private lemma isPredictableProjection_Iic (hN : Martingale N 𝓕 P) (hc : ∀ ω, IsCadlag (N · ω))
    (K : ℝ≥0) : IsPredictableProjection 𝓕 P
      (fun t ω ↦ (Iic K ×ˢ univ).indicator (uncurry N) (t, ω))
      fun t ω ↦ (Iic K ×ˢ univ).indicator (uncurry fun t ω ↦ leftProcess N (t, ω)) (t, ω) := by
  have h1 : Measurable (uncurry fun t ω ↦ (Iic K ×ˢ univ).indicator (uncurry N) (t, ω)) :=
    (isOptionalProcess_of_isCadlag (fun t ↦ (hN.stronglyAdapted t).measurable)
      hc).measurable_uncurry.indicator (measurableSet_Iic.prod .univ)
  have h2 : IsStronglyPredictable 𝓕 fun t ω ↦
      (Iic K ×ˢ univ).indicator (uncurry fun t ω ↦ leftProcess N (t, ω)) (t, ω) :=
    (stronglyMeasurable_leftProcess hN.stronglyAdapted hc).indicator
      (measurableSet_predictable_Iic_prod .univ)
  refine (isPredictableProjection_iff_integral h1 h2 (fun τ hτ ↦ ?_) fun τ hτ ↦ ?_).2 fun τ hτ ↦ ?_
  · rw [valueAt_indicator_Iic]
    exact (integral_indicator_valueAt hN hc hτ.isStoppingTime K).1
  · rw [valueAt_indicator_Iic]
    exact (integral_leftProcess hN hc hτ K).1
  · rw [valueAt_indicator_Iic, valueAt_indicator_Iic, (integral_leftProcess hN hc hτ K).2,
      (integral_indicator_valueAt hN hc hτ.isStoppingTime K).2]

/-- **The projection of a local martingale is its left limit**: `ᵖM = M₋`. -/
theorem _root_.ProbabilityTheory.IsLocalMartingale.isPredictableProjection
    (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) :
    IsPredictableProjection 𝓕 P M fun t ω ↦ leftProcess M (t, ω) := by
  obtain ⟨σ, hσ, hN⟩ := id hM
  set N : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦
    stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (M i)) (σ n) with hNd
  set E : ℕ → Set (ℝ≥0 × Ω) := fun n ↦
    {z | σ n z.2 < z.1}ᶜ ∩ univ ×ˢ {ω | ⊥ < σ n ω} with hEd
  have hE (n : ℕ) : MeasurableSet[𝓕.predictable] (E n) :=
    @MeasurableSet.inter _ (_) _ _ (@MeasurableSet.compl _ _ (_)
      (measurableSet_predictable_lt (hσ.isStoppingTime n)))
      (measurableSet_predictable_univ_prod ((hσ.isStoppingTime n).measurableSet_gt 0))
  have hEK (n : ℕ) : MeasurableSet[𝓕.predictable] (E n ∩ Iic (n : ℝ≥0) ×ˢ univ) :=
    @MeasurableSet.inter _ (_) _ _ (hE n) (measurableSet_predictable_Iic_prod .univ)
  have hNM {n : ℕ} {t : ℝ≥0} {ω : Ω} (h : (t, ω) ∈ E n) : N n t ω = M t ω :=
    (stoppedProcess_eq_of_le (not_lt.1 h.1)).trans (indicator_of_mem h.2.2 _)
  have hl {n : ℕ} {t : ℝ≥0} {ω : Ω} (h : (t, ω) ∈ E n) :
      leftProcess (N n) (t, ω) = leftProcess M (t, ω) := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [leftProcess_zero, leftProcess_zero, hNM h]
    · have := neBot_nhdsLT_of_pos (pos_iff_ne_zero.2 ht)
      refine tendsto_nhds_unique (tendsto_leftProcess (((hN n).2 ω).tendsto_nhdsLT t))
        ((tendsto_leftProcess ((hc ω).tendsto_nhdsLT t)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h0 : ¬ σ n ω < t := h.1
      have h2 : (s : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 (mem_Iio.1 hs).le
      have h1 : ¬ σ n ω < s := not_lt.2 (h2.trans (not_lt.1 h0))
      exact (hNM ⟨h1, mem_univ _, h.2.2⟩).symm
  refine isPredictableProjection_of_indicator (E := fun n ↦ E n ∩ Iic (n : ℝ≥0) ×ˢ univ)
    (isOptionalProcess_of_isCadlag (fun t ↦ (ha t).measurable) hc).measurable_uncurry
    (stronglyMeasurable_leftProcess ha hc) hEK ?_ fun n ↦ ?_
  · filter_upwards [hσ.tendsto_top] with ω h t
    obtain ⟨n, hn, hn'⟩ := (((WithTop.tendsto_nhds_top_iff _).1 h t).and
      (eventually_ge_atTop ⌈t⌉₊)).exists
    exact ⟨n, ⟨not_lt.2 hn.le, mem_univ _, bot_le.trans_lt hn⟩, Nat.ceil_le.1 hn', mem_univ _⟩
  · have hone : StronglyMeasurable[𝓕.predictable] fun _ : ℝ≥0 × Ω ↦ (1 : ℝ) :=
      stronglyMeasurable_const
    have hNm : Martingale (N n) 𝓕 P := (hN n).1
    have hNc : ∀ ω, IsCadlag (N n · ω) := (hN n).2
    have h1 := (isPredictableProjection_Iic hNm hNc n).mul_left
      ((isOptionalProcess_of_isCadlag (fun t ↦ (hNm.stronglyAdapted t).measurable)
        hNc).measurable_uncurry.indicator (measurableSet_Iic.prod .univ))
      (H := fun t ω ↦ (E n).indicator (uncurry fun _ _ ↦ 1) (t, ω))
      (hone.indicator (hE n))
    convert! h1 using 3 with t ω t ω
    · by_cases h2 : (t, ω) ∈ E n
      · by_cases h3 : t ≤ n <;> simp [h2, h3, hNM h2]
      · simp [h2]
    · by_cases h2 : (t, ω) ∈ E n
      · by_cases h3 : t ≤ n <;> simp [h2, h3, hl h2]
      · simp [h2]

/-- **The projection of the jumps of a local martingale is zero**: `ᵖ(ΔM) = 0`. -/
theorem _root_.ProbabilityTheory.IsLocalMartingale.isPredictableProjection_jump
    (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) :
    IsPredictableProjection 𝓕 P (fun t ω ↦ M t ω - leftProcess M (t, ω)) fun _ _ ↦ 0 := by
  have hl := stronglyMeasurable_leftProcess ha hc
  have h := (hM.isPredictableProjection ha hc).sub (isPredictableProjection_self
    (X := fun t ω ↦ leftProcess M (t, ω)) hl)
    (isOptionalProcess_of_isCadlag (fun t ↦ (ha t).measurable) hc).measurable_uncurry
    (hl.measurable.mono 𝓕.predictable_le_prod le_rfl)
  simpa only [sub_self] using h

end LocalMartingale

/-! ### Duality with the measure of a predictable increasing process -/

section Duality

variable {A B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- The first time at which the increasing process `A` reaches the level `u`. -/
private noncomputable def reachTime (A : ℝ≥0 → Ω → ℝ) (u : ℝ) : Ω → WithTop ℝ≥0 :=
  debut {z | u ≤ A z.1 z.2} 0

section Reach

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

variable (P) in
include P in
private lemma isPredictableTime_reachTime (hA : IsCadlagIncreasing 𝓕 A)
    (hAp : IsStronglyPredictable 𝓕 A) (u : ℝ) : IsPredictableTime 𝓕 (reachTime A u) ∧
      ∀ ω (t : ℝ≥0), reachTime A u ω ≤ t ↔ u ≤ A t ω := by
  have h1 := isPredictableTime_debut (P := P) (𝓕 := 𝓕) (E := {z | u ≤ A z.1 z.2})
    (hAp.measurable measurableSet_Ici) fun ω a ha ↦ by
      have h2 : Tendsto (A · ω) (𝓝[>] a) (𝓝 (A a ω)) := hA.rightContinuous ω a
      exact ge_of_tendsto_of_frequently h2 ha
  refine ⟨h1.1, fun ω t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · cases h2 : reachTime A u ω with
    | top =>
      rw [h2] at h
      exact absurd h (WithTop.coe_lt_top t).not_ge
    | coe s =>
      rw [h2, WithTop.coe_le_coe] at h
      exact (show u ≤ A s ω from h1.2 ω s h2).trans (hA.mono ω h)
  · exact hittingAfter_le_of_mem zero_le h

end Reach

/-- **The change of time.** The integral against an increasing process is an integral over the
levels which the process reaches. -/
private lemma lintegral_pathMeasure_eq (hA : IsCadlagIncreasing 𝓕 A)
    (hr : ∀ u ω (t : ℝ≥0), reachTime A u ω ≤ t ↔ u ≤ A t ω) {f : ℝ≥0 → Ω → ℝ≥0∞}
    (hf : Measurable (uncurry f)) (T : ℝ≥0) (ω : Ω) :
    ∫⁻ s, f s ω ∂hA.pathMeasure T ω = ∫⁻ u in Ioi (0 : ℝ),
      valueAt (fun t ω ↦ (Iic T ×ˢ univ).indicator (uncurry f) (t, ω)) (reachTime A u) ω := by
  have hm : Monotone fun u ↦ reachTime A u ω := fun u v huv ↦ by
    beta_reduce
    cases h : reachTime A v ω with
    | top => exact le_top
    | coe t =>
      rw [hr]
      exact huv.trans ((hr v ω t).1 h.le)
  have hg : Measurable fun u ↦ (reachTime A u ω).untopA := hm.measurable.untopA
  have e : hA.pathMeasure T ω = (volume.restrict (Ioc 0 (A T ω))).map
      fun u ↦ (reachTime A u ω).untopA := by
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [hA.pathMeasure_Iic, Measure.map_apply hg measurableSet_Iic,
      Measure.restrict_apply (hg measurableSet_Iic)]
    have h1 : (fun u ↦ (reachTime A u ω).untopA) ⁻¹' Iic x ∩ Ioc 0 (A T ω)
        = Ioc 0 (A (min x T) ω) := by
      ext u
      have h2 (h : u ≤ A T ω) : ((reachTime A u ω).untopA : WithTop ℝ≥0) = reachTime A u ω :=
        WithTop.coe_untopA (((hr u ω T).2 h).trans_lt (WithTop.coe_lt_top T)).ne
      refine ⟨fun ⟨h3, h4, h5⟩ ↦ ⟨h4, (hr _ _ _).1 ?_⟩, fun ⟨h3, h4⟩ ↦ ?_⟩
      · rw [← h2 h5, WithTop.coe_le_coe]
        refine le_min h3 ?_
        rw [← WithTop.coe_le_coe, h2 h5]
        exact (hr _ _ _).2 h5
      · have h5 : u ≤ A T ω := h4.trans (hA.mono ω (min_le_right _ _))
        refine ⟨?_, h3, h5⟩
        rw [mem_preimage, mem_Iic, ← WithTop.coe_le_coe, h2 h5]
        exact (hr _ _ _).2 (h4.trans (hA.mono ω (min_le_left _ _)))
    rw [h1, Real.volume_Ioc, sub_zero]
  have hfω : Measurable (f · ω) := hf.comp measurable_prodMk_right
  rw [e, lintegral_map hfω hg, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun u ↦ ?_
  by_cases h0 : u ∈ Ioi 0
  swap
  · rw [indicator_of_notMem h0, indicator_of_notMem fun h : u ∈ Ioc 0 (A T ω) ↦ h0 h.1]
  rw [indicator_of_mem h0]
  cases h : reachTime A u ω with
  | top =>
    rw [valueAt_of_eq_top h, indicator_of_notMem fun h1 : u ∈ Ioc 0 (A T ω) ↦ ?_]
    have h2 := (hr u ω T).2 h1.2
    rw [h] at h2
    exact absurd h2 (WithTop.coe_lt_top T).not_ge
  | coe t =>
    rw [valueAt_of_eq_coe h]
    have h1 : t ≤ T ↔ u ≤ A T ω := by rw [← hr, h, WithTop.coe_le_coe]
    have h2 : (t : WithTop ℝ≥0).untopA = t := WithTop.untopD_coe _ t
    by_cases h3 : t ≤ T
    · rw [indicator_of_mem (show u ∈ Ioc 0 (A T ω) from ⟨h0, h1.1 h3⟩), h, h2,
        indicator_of_mem (show (t, ω) ∈ Iic T ×ˢ univ from ⟨h3, mem_univ _⟩)]
      rfl
    · rw [indicator_of_notMem fun h4 : u ∈ Ioc 0 (A T ω) ↦ h3 (h1.2 h4.2),
        indicator_of_notMem fun h4 : (t, ω) ∈ Iic T ×ˢ univ ↦ h3 h4.1]

variable [IsFiniteMeasure P]

private lemma lintegral_lintegral_pathMeasure (hA : IsCadlagIncreasing 𝓕 A)
    (hr : ∀ u ω (t : ℝ≥0), reachTime A u ω ≤ t ↔ u ≤ A t ω) {f : ℝ≥0 → Ω → ℝ≥0∞}
    (hf : Measurable (uncurry f)) (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s, f s ω ∂hA.pathMeasure T ω ∂P = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ ω,
      valueAt (fun t ω ↦ (Iic T ×ˢ univ).indicator (uncurry f) (t, ω)) (reachTime A u) ω ∂P := by
  simp only [lintegral_pathMeasure_eq hA hr hf]
  have h1 : Measurable fun p : Ω × ℝ ↦ reachTime A p.2 p.1 := by
    refine measurable_of_Iic fun a ↦ ?_
    cases a with
    | top =>
      rw [Iic_top]
      exact .univ
    | coe t =>
      convert! measurableSet_le measurable_snd ((hA.measurable t).comp measurable_fst) using 1
      ext p
      exact hr _ _ _
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact measurable_valueAt (X := fun t (p : Ω × ℝ) ↦
    (Iic T ×ˢ univ).indicator (uncurry f) (t, p.1))
    ((hf.indicator (measurableSet_Iic.prod .univ)).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) h1

variable [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Duality**: a nonnegative process and its predictable projection have the same integral against
a predictable increasing process, `E ∫₀ᵀ ᵖX dA = E ∫₀ᵀ X dA`. -/
theorem IsPredictableLProjection.lintegral_lintegral_eq {X Y : ℝ≥0 → Ω → ℝ≥0∞}
    (h : IsPredictableLProjection 𝓕 P X Y) (hX : Measurable (uncurry X))
    (hA : IsCadlagIncreasing 𝓕 A) (hAp : IsStronglyPredictable 𝓕 A) (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s, Y s ω ∂hA.pathMeasure T ω ∂P = ∫⁻ ω, ∫⁻ s, X s ω ∂hA.pathMeasure T ω ∂P := by
  have hr (u : ℝ) := isPredictableTime_reachTime P hA hAp u
  rw [lintegral_lintegral_pathMeasure hA (fun u ↦ (hr u).2)
    (h.measurable.mono 𝓕.predictable_le_prod le_rfl) T,
    lintegral_lintegral_pathMeasure hA (fun u ↦ (hr u).2) hX T]
  exact lintegral_congr fun u ↦ (h.indicator hX (measurableSet_predictable_Iic_prod
    .univ)).lintegral_valueAt_eq (hr u).1

/-- **The projection and the compensator are dual**: if `B` is the compensator of the increasing
process `A`, then `E ∫₀ᵀ ᵖX dA = E ∫₀ᵀ X dB`. -/
theorem IsPredictableLProjection.lintegral_lintegral_eq_of_isCompensator {X Y : ℝ≥0 → Ω → ℝ≥0∞}
    (h : IsPredictableLProjection 𝓕 P X Y) (hX : Measurable (uncurry X))
    (hA : IsCadlagIncreasing 𝓕 A) (hB : IsCadlagIncreasing 𝓕 B) (hAB : IsCompensator 𝓕 P A B)
    (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s, Y s ω ∂hA.pathMeasure T ω ∂P = ∫⁻ ω, ∫⁻ s, X s ω ∂hB.pathMeasure T ω ∂P :=
  (hAB.lintegral_lintegral_eq hA hB h.measurable T).trans
    (h.lintegral_lintegral_eq hX hB hAB.predictable T)

omit [𝓕.IsRightContinuous] [𝓕.IsComplete P] [IsFiniteMeasure P] in
/-- The mean of the integral of a difference of nonnegative processes. -/
private lemma integral_integral_toReal_sub (hA : IsCadlagIncreasing 𝓕 A) {U V : ℝ≥0 → Ω → ℝ≥0∞}
    (hU : Measurable (uncurry U)) (hV : Measurable (uncurry V))
    (hUi : ∫⁻ ω, ∫⁻ s, U s ω ∂hA.pathMeasure T ω ∂P ≠ ∞)
    (hVi : ∫⁻ ω, ∫⁻ s, V s ω ∂hA.pathMeasure T ω ∂P ≠ ∞) :
    ∫ ω, ∫ s, (U s ω).toReal - (V s ω).toReal ∂hA.pathMeasure T ω ∂P
      = (∫⁻ ω, ∫⁻ s, U s ω ∂hA.pathMeasure T ω ∂P).toReal
        - (∫⁻ ω, ∫⁻ s, V s ω ∂hA.pathMeasure T ω ∂P).toReal := by
  have hUm : Measurable fun ω ↦ ∫⁻ s, U s ω ∂hA.pathMeasure T ω :=
    hA.measurable_lintegral_pathMeasure T hU
  have hVm : Measurable fun ω ↦ ∫⁻ s, V s ω ∂hA.pathMeasure T ω :=
    hA.measurable_lintegral_pathMeasure T hV
  have hs {W : ℝ≥0 → Ω → ℝ≥0∞} (hW : Measurable (uncurry W)) (ω : Ω) : Measurable (W · ω) :=
    hW.comp measurable_prodMk_right
  have h1 : ∀ᵐ ω ∂P, ∫ s, (U s ω).toReal - (V s ω).toReal ∂hA.pathMeasure T ω
      = (∫⁻ s, U s ω ∂hA.pathMeasure T ω).toReal - (∫⁻ s, V s ω ∂hA.pathMeasure T ω).toReal := by
    filter_upwards [ae_lt_top hUm hUi, ae_lt_top hVm hVi] with ω h2 h3
    rw [integral_sub (integrable_toReal_of_lintegral_ne_top (hs hU ω).aemeasurable h2.ne)
      (integrable_toReal_of_lintegral_ne_top (hs hV ω).aemeasurable h3.ne),
      integral_toReal (hs hU ω).aemeasurable (ae_lt_top (hs hU ω) h2.ne),
      integral_toReal (hs hV ω).aemeasurable (ae_lt_top (hs hV ω) h3.ne)]
  rw [integral_congr_ae h1, integral_sub
    (integrable_toReal_of_lintegral_ne_top hUm.aemeasurable hUi)
    (integrable_toReal_of_lintegral_ne_top hVm.aemeasurable hVi),
    integral_toReal hUm.aemeasurable (ae_lt_top hUm hUi),
    integral_toReal hVm.aemeasurable (ae_lt_top hVm hVi)]

/-- **Duality for real processes**: `E ∫₀ᵀ ᵖX dA = E ∫₀ᵀ X dA` for a predictable increasing process
`A`, if `E ∫₀ᵀ |X| dA < ∞`. -/
theorem IsPredictableProjection.integral_integral_eq {X Y : ℝ≥0 → Ω → ℝ}
    (h : IsPredictableProjection 𝓕 P X Y) (hX : Measurable (uncurry X))
    (hA : IsCadlagIncreasing 𝓕 A) (hAp : IsStronglyPredictable 𝓕 A)
    (hi : ∫⁻ ω, ∫⁻ s, ‖X s ω‖ₑ ∂hA.pathMeasure T ω ∂P ≠ ∞) :
    ∫ ω, ∫ s, Y s ω ∂hA.pathMeasure T ω ∂P = ∫ ω, ∫ s, X s ω ∂hA.pathMeasure T ω ∂P := by
  obtain ⟨C, D, hC, hD, hY⟩ := h.exists_eq_sub
  have hXp : Measurable (uncurry fun t ω ↦ ENNReal.ofReal (X t ω)) := hX.ennreal_ofReal
  have hXn : Measurable (uncurry fun t ω ↦ ENNReal.ofReal (-X t ω)) := hX.neg.ennreal_ofReal
  have h1 := ne_top_of_le_ne_top hi (lintegral_mono fun ω ↦ lintegral_mono fun s ↦
    Real.ofReal_le_eNorm (X s ω))
  have h2 := ne_top_of_le_ne_top hi (lintegral_mono fun ω ↦ lintegral_mono fun s ↦
    (Real.ofReal_le_eNorm (-X s ω)).trans_eq (eNorm_neg _))
  have hC' := hC.lintegral_lintegral_eq hXp hA hAp T
  have hD' := hD.lintegral_lintegral_eq hXn hA hAp T
  have h3 : ∀ᵐ ω ∂P, ∫ s, Y s ω ∂hA.pathMeasure T ω
      = ∫ s, (C s ω).toReal - (D s ω).toReal ∂hA.pathMeasure T ω :=
    hY.mono fun ω h4 ↦ integral_congr_ae (.of_forall fun s ↦ (h4 s).2.2)
  have h4 (s : ℝ≥0) (ω : Ω) :
      X s ω = (ENNReal.ofReal (X s ω)).toReal - (ENNReal.ofReal (-X s ω)).toReal := by
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]
  rw [integral_congr_ae h3, integral_integral_toReal_sub hA
    (hC.measurable.mono 𝓕.predictable_le_prod le_rfl)
    (hD.measurable.mono 𝓕.predictable_le_prod le_rfl) (hC' ▸ h1) (hD' ▸ h2), hC', hD',
    ← integral_integral_toReal_sub hA hXp hXn h1 h2]
  simp only [← h4]

end Duality

end MathFinLib
