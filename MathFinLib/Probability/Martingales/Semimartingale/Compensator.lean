/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.PredictableProcess
public import BrownianMotion.StochasticIntegral.ClassD
-- Not public: the module declares `predictablePart` in the root namespace, which would make
-- `MeasureTheory.predictablePart` ambiguous downstream.
import BrownianMotion.StochasticIntegral.DoobMeyerClassDL

/-!
# Predictable compensators

A **compensator** of a process `A` is a predictable càdlàg process `B` of finite variation from `0`
such that `A - B` is a local martingale (`IsCompensator`). For a finite measure and a complete
filtration it is unique up to indistinguishability. In the rest of this overview the measure is
finite and the filtration satisfies the usual conditions.

An adapted càdlàg process `A` of finite variation from `0` has a compensator exactly if it is
**locally dominated**: along a localising sequence the supremum over each bounded time interval has
an integrable bound. This holds for an adapted càdlàg process if and only if it holds for its jumps.

For adapted increasing processes from `0` the compensator is the **dual predictable projection**: a
predictable increasing process `B` is the compensator of `A` if and only if `E ∫ H dA = E ∫ H dB`
for all predictable `H ≥ 0`, that is, if both have the same Doléans measures
(`IsCadlagIncreasing.doleans`).

With compensators one can compute the integral of a predictable, locally bounded `H` which differs
from `0` at countably many times only. Against a semimartingale `X` it is the sum of its jumps
`H ΔX`, if this sum converges absolutely to a process of finite variation. Yœurp's lemma
`[M, B] = ∫ ΔB dM`, for a local martingale `M` and a predictable process `B` of finite variation, is
a special case.

## Main definitions

* `IsLocallyDominated`: the supremum on bounded time intervals has a locally integrable bound.
* `IsCompensator`: predictable compensators.

## Main results

* `isLocallyDominated_iff_hasLocallyIntegrableSup`: for adapted càdlàg processes this is
  BrownianMotion's `HasLocallyIntegrableSup`.
* `isLocallyDominated_iff_jump`: a càdlàg process is locally dominated if and only if its jumps are.
* `IsCompensator.ae_eq`, `IsCompensator.ae_eq_of_le`: uniqueness, also up to a stopping time.
* `exists_isCompensator_glue`: compensators can be glued along a localising sequence.
* `IsCadlagIncreasing.exists_isCompensator`, `IsCadlagFiniteVariation.exists_isCompensator_iff`:
  existence of the compensator.
* `IsCompensator.integral`: the compensator of `∫ H dA` is `∫ H dB`.
* `IsCompensator.lintegral_eq`: an increasing process and its compensator have the same means.
* `isCompensator_iff_doleans_eq`, `IsCompensator.lintegral_lintegral_eq`: the compensator as dual
  predictable projection.
* `IsIntegralOperator.ae_eq_of_hasSum_jump`: the integral of a thin integrand is the sum of its
  jumps.
* `covariation_ae_eq_integral_jump`: Yœurp's lemma.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I
* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*][DellacherieMeyer1982]

## Tags

predictable compensator, dual predictable projection, Doob–Meyer decomposition, finite variation,
predictable process, local martingale, Yœurp's lemma, MSC 60G07, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A A' B C M V X Y : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
  {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-! ### Processes with a locally integrable supremum -/

/-- `X` is **locally dominated**: there is a localising sequence `τₙ` such that on each time
interval `[0, T]` the process `X` stopped at `τₙ`, and set to `0` where `τₙ = 0`, has an integrable
bound. BrownianMotion's `HasLocallyIntegrableSup` asks in addition that the running supremum is
measurable. For an adapted càdlàg process the two agree
(`isLocallyDominated_iff_hasLocallyIntegrableSup`). The value at the time `0` need not be
integrable, as for `IsLocalMartingale`; Jacod and Shiryaev (I.1.33) ask for that. -/
def IsLocallyDominated (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  Locally (fun Y ↦ ∀ T : ℝ≥0, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ ω, ∀ t ≤ T, |Y t ω| ≤ B ω) 𝓕 X P

/-- A local martingale is locally dominated. -/
theorem isLocallyDominated_of_isLocalMartingale [IsFiniteMeasure P]
    (hM : IsLocalMartingale M 𝓕 P) : IsLocallyDominated 𝓕 P M :=
  hM.locally_abs_le

/-- Local domination, written with the values of `X` up to the times `τₙ > 0`. -/
theorem isLocallyDominated_iff : IsLocallyDominated 𝓕 P X ↔
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n, ∀ T : ℝ≥0, ∃ B : Ω → ℝ,
      Integrable B P ∧ ∀ ω, 0 < τ n ω → ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ n ω → |X t ω| ≤ B ω := by
  refine exists_congr fun τ ↦ and_congr_right fun hτ ↦ forall_congr' fun n ↦ forall_congr' fun T ↦
    ⟨fun ⟨B, hB, h⟩ ↦ ⟨B, hB, fun ω h0 t ht hτ ↦ ?_⟩, fun ⟨B, hB, h⟩ ↦
      ⟨fun ω ↦ |B ω|, hB.abs, fun ω t ht ↦ ?_⟩⟩
  · have h1 := h ω t ht
    rwa [stoppedProcess_eq_of_le hτ, indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h0)] at h1
  · by_cases h0 : ⊥ < τ n ω
    · have h1 := coe_untopA_min t (τ n ω)
      rw [stoppedProcess, indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h0)]
      refine (h ω h0 _ ((WithTop.coe_le_coe.1 ?_).trans ht) ?_).trans (le_abs_self _)
      · exact h1.trans_le (min_le_left _ _)
      · exact h1.trans_le (min_le_right _ _)
    · rw [stoppedProcess, indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from h0), abs_zero]
      exact abs_nonneg _

/-- **For an adapted càdlàg process, local domination is BrownianMotion's
`HasLocallyIntegrableSup`**: the running supremum is then measurable, and finite in every state. -/
theorem isLocallyDominated_iff_hasLocallyIntegrableSup (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) :
    IsLocallyDominated 𝓕 P X ↔ HasLocallyIntegrableSup X 𝓕 P := by
  refine exists_congr fun τ ↦ and_congr_right fun hτ ↦ forall_congr' fun n ↦ ?_
  have hYa := ha.stoppedProcess_indicator (fun ω ↦ (hc ω).isRightContinuous) (hτ.isStoppingTime n)
  have hYc := isStable_isCadlag X hc _ (hτ.isStoppingTime n)
  set Y := stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator (X t)) (τ n)
  have hm := measurable_uncurry_supUpTo (fun t ↦ ((hYa t).mono (𝓕.le t)).measurable) fun ω ↦
    (hYc ω).isRightContinuous
  have e (t : ℝ≥0) (ω : Ω) : ⨆ s ≤ t, ‖Y s ω‖ₑ = supUpTo t Y ω := by
    rw [supUpTo, iSup_subtype]
    rfl
  simp only [HasIntegrableSup, HasStronglyMeasurableSupProcess, e]
  refine ⟨fun h ↦ ⟨hm.stronglyMeasurable, fun T ↦ ?_⟩, fun h T ↦ ⟨fun ω ↦ (supUpTo T Y ω).toReal,
    integrable_toReal_of_lintegral_ne_top (h.2 T).1.aemeasurable (h.2 T).2.ne, fun ω t ht ↦ ?_⟩⟩
  · obtain ⟨B, hB, h⟩ := h T
    refine ⟨(hm.comp measurable_prodMk_left).aestronglyMeasurable, (lintegral_mono fun ω ↦
      supUpTo_le_iff.2 fun t ht ↦ ?_).trans_lt hB.2⟩
    simpa only [Real.eNorm_eq_ofReal_abs] using
      ENNReal.ofReal_le_ofReal ((h ω t ht).trans (le_abs_self _))
  · have h1 := ENNReal.toReal_mono (supUpTo_lt_top (hYc ω) T).ne (enorm_le_supUpTo Y ht ω)
    rwa [toReal_eNorm] at h1

/-- The sum of two locally dominated processes is locally dominated. -/
theorem IsLocallyDominated.add (hX : IsLocallyDominated 𝓕 P X) (hY : IsLocallyDominated 𝓕 P Y) :
    IsLocallyDominated 𝓕 P (X + Y) := by
  obtain ⟨τ, hτ, h1⟩ := isLocallyDominated_iff.1 hX
  obtain ⟨σ, hσ, h2⟩ := isLocallyDominated_iff.1 hY
  refine isLocallyDominated_iff.2 ⟨τ ⊓ σ, hτ.min hσ, fun n T ↦ ?_⟩
  obtain ⟨B, hB, h1⟩ := h1 n T
  obtain ⟨C, hC, h2⟩ := h2 n T
  refine ⟨B + C, hB.add hC, fun ω h0 t ht hle ↦ (abs_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · exact h1 ω (h0.trans_le inf_le_left) t ht (hle.trans inf_le_left)
  · exact h2 ω (h0.trans_le inf_le_right) t ht (hle.trans inf_le_right)

/-- A process which is dominated by a locally dominated one is locally dominated. -/
theorem IsLocallyDominated.mono (hX : IsLocallyDominated 𝓕 P X)
    (h : ∀ t ω, |Y t ω| ≤ |X t ω|) : IsLocallyDominated 𝓕 P Y := by
  obtain ⟨τ, hτ, h1⟩ := isLocallyDominated_iff.1 hX
  refine isLocallyDominated_iff.2 ⟨τ, hτ, fun n T ↦ (h1 n T).imp fun B hB ↦
    ⟨hB.1, fun ω h0 t ht hle ↦ (h t ω).trans (hB.2 ω h0 t ht hle)⟩⟩

/-- For a complete filtration an exceptional event of probability `0` does no harm. -/
theorem IsLocallyDominated.mono_ae [𝓕.IsComplete P] (hX : IsLocallyDominated 𝓕 P X)
    (h : ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ |X t ω|) : IsLocallyDominated 𝓕 P Y := by
  classical
  obtain ⟨τ, hτ, h1⟩ := isLocallyDominated_iff.1 hX
  set S : Set Ω := {ω | ∀ t, |Y t ω| ≤ |X t ω|}ᶜ
  have hS : MeasurableSet[𝓕 0] S := Filtration.IsComplete.measurableSet_of_null (ae_iff.1 h) 0
  refine isLocallyDominated_iff.2
    ⟨fun n ↦ S.piecewise (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) (τ n),
    ⟨⟨fun n ↦ (isStoppingTime_const 𝓕 0).piecewise_of_le (i := 0) (hτ.isStoppingTime n)
      (fun _ ↦ le_rfl) (fun _ ↦ zero_le) hS, ?_⟩, ?_⟩, fun n T ↦ (h1 n T).imp fun B hB ↦
        ⟨hB.1, fun ω h0 t ht hle ↦ ?_⟩⟩
  · filter_upwards [hτ.tendsto_top, h] with ω h1 h2
    simpa only [piecewise_eq_of_notMem S _ _ (not_not.2 h2)] using h1
  · filter_upwards [hτ.mono, h] with ω h1 h2
    simpa only [piecewise_eq_of_notMem S _ _ (not_not.2 h2)] using h1
  · dsimp only at h0 hle
    by_cases hω : ω ∈ S
    · rw [piecewise_eq_of_mem S _ _ hω] at h0
      exact absurd h0 (lt_irrefl _)
    · rw [piecewise_eq_of_notMem S _ _ hω] at h0 hle
      exact (not_not.1 hω t).trans (hB.2 ω h0 t ht hle)

/-- **An adapted càdlàg process is locally dominated if and only if its jumps are**, for a finite
measure. -/
theorem isLocallyDominated_iff_jump [IsFiniteMeasure P] (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) : IsLocallyDominated 𝓕 P X ↔
      IsLocallyDominated 𝓕 P fun t ω ↦ X t ω - leftLim (X · ω) t := by
  simp only [isLocallyDominated_iff]
  constructor
  · rintro ⟨τ, hτ, h⟩
    refine ⟨τ, hτ, fun n T ↦ ?_⟩
    obtain ⟨B, hB, h⟩ := h n T
    refine ⟨fun ω ↦ B ω + B ω, hB.add hB, fun ω h0 t ht hle ↦ (abs_sub _ _).trans
      (add_le_add (h ω h0 t ht hle) ?_)⟩
    rcases eq_or_ne t 0 with rfl | h1
    · rw [leftLim_eq_of_isBot fun _ ↦ zero_le]
      exact h ω h0 0 ht hle
    · exact abs_leftLim_le_of_forall_lt (hc ω) (pos_iff_ne_zero.2 h1) fun s hs ↦
        h ω h0 s (hs.le.trans ht) ((WithTop.coe_le_coe.2 hs.le).trans hle)
  · rintro ⟨τ, hτ, h⟩
    refine ⟨τ ⊓ fun n ↦ supReachTime X n, hτ.min (isLocalizingSequence_supReachTime ha hc),
      fun n T ↦ ?_⟩
    obtain ⟨B, hB, h⟩ := h n T
    refine ⟨fun ω ↦ B ω + n, hB.add (integrable_const _), fun ω h0 t ht hle ↦ ?_⟩
    have h1 := h ω (h0.trans_le inf_le_left) t ht (hle.trans inf_le_left)
    have h2 (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < supReachTime X n ω) : |X s ω| ≤ n :=
      abs_le_of_lt_supReachTime (hc ω).isRightContinuous hs
    rcases eq_or_ne t 0 with rfl | h3
    · exact (h2 0 (h0.trans_le inf_le_right)).trans
        (le_add_of_nonneg_left ((abs_nonneg _).trans h1))
    · have h4 := abs_leftLim_le_of_forall_lt (hc ω) (pos_iff_ne_zero.2 h3) fun s hs ↦
        h2 s ((WithTop.coe_lt_coe.2 hs).trans_le (hle.trans inf_le_right))
      calc |X t ω| = |X t ω - leftLim (X · ω) t + leftLim (X · ω) t| := by rw [sub_add_cancel]
        _ ≤ B ω + n := (abs_add_le _ _).trans (add_le_add h1 h4)

/-- A càdlàg process which is locally bounded is locally dominated. -/
theorem IsLocallyBounded.isLocallyDominated [IsFiniteMeasure P] (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) (hb : IsLocallyBounded 𝓕 P (uncurry X)) :
    IsLocallyDominated 𝓕 P X := by
  obtain ⟨τ, c, hτ, h⟩ := hb
  refine (isLocallyDominated_iff_jump ha hc).2 (isLocallyDominated_iff.2
    ⟨τ ⊓ fun n ↦ supReachTime X n, hτ.min (isLocalizingSequence_supReachTime ha hc), fun n T ↦
      ⟨fun ω ↦ |c n| + n, integrable_const _, fun ω h0 t ht hle ↦ ?_⟩⟩)
  rcases eq_or_ne t 0 with rfl | h3
  · rw [leftLim_eq_of_isBot fun _ ↦ zero_le, sub_self, abs_zero]
    positivity
  · refine (abs_sub _ _).trans (add_le_add ((h n ω t (pos_iff_ne_zero.2 h3)
      (hle.trans inf_le_left)).trans (le_abs_self _)) ?_)
    exact abs_leftLim_le_of_forall_lt (hc ω) (pos_iff_ne_zero.2 h3) fun s hs ↦
      abs_le_of_lt_supReachTime (hc ω).isRightContinuous
        ((WithTop.coe_lt_coe.2 hs).trans_le (hle.trans inf_le_right))

/-- For a process of finite variation the total variation is locally dominated if and only if the
jumps are. -/
theorem IsCadlagFiniteVariation.isLocallyDominated_variationProcess_iff [IsFiniteMeasure P]
    (hA : IsCadlagFiniteVariation 𝓕 A) : IsLocallyDominated 𝓕 P (variationProcess A 0) ↔
      IsLocallyDominated 𝓕 P fun t ω ↦ A t ω - leftLim (A · ω) t := by
  rw [isLocallyDominated_iff_jump hA.variation.adapted hA.variation.cadlag]
  simp only [hA.variationProcess_sub_leftLim]
  exact ⟨fun h ↦ h.mono fun t ω ↦ (abs_abs _).ge, fun h ↦ h.mono fun t ω ↦ (abs_abs _).le⟩

/-! ### Gluing along a localising sequence -/

/-- A process which agrees up to each `τₙ` with a local martingale is a local martingale. -/
theorem isLocalMartingale_of_forall_ae_eq [IsFiniteMeasure P] [𝓕.IsRightContinuous]
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) {N : ℕ → ℝ≥0 → Ω → ℝ}
    (hN : ∀ n, IsLocalMartingale (N n) 𝓕 P) (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω))
    (h : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → X t ω = N n t ω) :
    IsLocalMartingale X 𝓕 P := by
  refine (isStable_martingale (𝓕 := 𝓕) (P := P)).locally_locally_iff'.1 ⟨τ, hτ, fun n ↦ ?_⟩
  refine isLocalMartingale_congr_ae
    ((isStable_martingale (𝓕 := 𝓕) (P := P)).locally _ (hN n) _ (hτ.isStoppingTime n))
    (ha.stoppedProcess_indicator (fun ω ↦ (hc ω).isRightContinuous) (hτ.isStoppingTime n))
    (isStable_isCadlag X hc _ (hτ.isStoppingTime n)) ?_
  filter_upwards [h n] with ω h1 t
  by_cases h0 : ⊥ < τ n ω
  · simp only [stoppedProcess, indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h0)]
    exact (h1 _ ((coe_untopA_min t (τ n ω)).trans_le (min_le_right _ _))).symm
  · simp only [stoppedProcess, indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from h0)]

/-- **Gluing of predictable processes.** Let `τₙ` be a localising sequence and let the predictable
processes `Bₙ` and `Bₙ₊₁` agree up to `τₙ`, almost surely. Then there is a predictable process `B`
which agrees with each `Bₙ` up to `τₙ`, almost surely. Each path of `B` is `0` or, on every
`[0, T]`, a path of one of the `Bₙ`. -/
theorem exists_isStronglyPredictable_glue [𝓕.IsComplete P] {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P) {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ n, IsStronglyPredictable 𝓕 (B n))
    (h : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → B (n + 1) t ω = B n t ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 Y ∧
      (∀ ω, (∀ t, Y t ω = 0) ∨ ∀ T, ∃ n, ∀ t ≤ T, Y t ω = B n t ω) ∧
      ∀ᵐ ω ∂P, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ n ω → Y t ω = B n t ω := by
  set G : Set Ω := {ω | (∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ n ω → B (n + 1) t ω = B n t ω) ∧
    Monotone (τ · ω) ∧ Tendsto (τ · ω) atTop (𝓝 ⊤)} with hG
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [ae_all_iff.2 h, hτ.mono, hτ.tendsto_top] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hG0 : MeasurableSet[𝓕 ⊥] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hGae) ⊥).of_compl
  -- up to `τ n` all the later processes agree with `B n`
  have hstab {ω : Ω} (hω : ω ∈ G) {n m : ℕ} (hnm : n ≤ m) {t : ℝ≥0} (ht : ↑t ≤ τ n ω) :
      B m t ω = B n t ω := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => rw [← ih, hω.1 m t (ht.trans (hω.2.1 hnm))]
  have hlarge {ω : Ω} (hω : ω ∈ G) (T : ℝ≥0) : ∃ n : ℕ, (T : WithTop ℝ≥0) ≤ τ n ω := by
    obtain ⟨n, hn⟩ := (hω.2.2.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
    exact ⟨n, hn.le⟩
  set Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop fun n ↦ G.indicator (B n t) ω with hY
  have hYlim {ω : Ω} (hω : ω ∈ G) {n : ℕ} {t : ℝ≥0} (ht : ↑t ≤ τ n ω) :
      Tendsto (fun n ↦ G.indicator (B n t) ω) atTop (𝓝 (B n t ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [indicator_of_mem hω, hstab hω hm ht]
  have hYon {ω : Ω} (hω : ω ∈ G) {n : ℕ} {t : ℝ≥0} (ht : ↑t ≤ τ n ω) : Y t ω = B n t ω :=
    (hYlim hω ht).limUnder_eq
  have hoff {ω : Ω} (hω : ω ∉ G) (t : ℝ≥0) :
      Tendsto (fun n ↦ G.indicator (B n t) ω) atTop (𝓝 0) := by
    simpa only [indicator_of_notMem hω] using tendsto_const_nhds
  refine ⟨Y, stronglyMeasurable_of_tendsto atTop (fun n ↦ (hB n).indicator_of_bot hG0)
    (tendsto_pi_nhds.2 fun ⟨t, ω⟩ ↦ ?_), fun ω ↦ ?_, hGae.mono fun ω hω n t ht ↦ hYon hω ht⟩
  · by_cases hω : ω ∈ G
    · obtain ⟨n, hn⟩ := hlarge hω t
      exact (hYlim hω hn).trans_eq (congrArg 𝓝 (hYon hω hn).symm)
    · exact (hoff hω t).trans_eq (congrArg 𝓝 (hoff hω t).limUnder_eq.symm)
  · by_cases hω : ω ∈ G
    · refine .inr fun T ↦ ?_
      obtain ⟨n, hn⟩ := hlarge hω T
      exact ⟨n, fun t ht ↦ hYon hω ((WithTop.coe_le_coe.2 ht).trans hn)⟩
    · exact .inl fun t ↦ (hoff hω t).limUnder_eq

/-! ### Compensators -/

/-- `B` is a **predictable compensator** of `A`: a predictable càdlàg process of finite variation
from `0` such that `A - B` is a local martingale. Nothing is asked of `A`. The textbooks define the
compensator for `A` of locally integrable variation. Here every local martingale has the compensator
`0`, and the predictable part of a special semimartingale `X` is the compensator of `X - X 0`
(`IsCanonicalDecomposition.isCompensator`). The value `A 0` is free. -/
structure IsCompensator (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (A B : ℝ≥0 → Ω → ℝ) : Prop where
  finiteVariation : IsCadlagFiniteVariation 𝓕 B
  predictable : IsStronglyPredictable 𝓕 B
  isLocalMartingale : IsLocalMartingale (A - B) 𝓕 P

/-- **The compensators of two processes agree as long as the processes do.** -/
theorem IsCompensator.ae_eq_of_le [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hB : IsCompensator 𝓕 P A B) (hC : IsCompensator 𝓕 P A' C) (hτ : IsStoppingTime 𝓕 τ)
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → A t ω = A' t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → B t ω = C t ω := by
  have hD := hC.finiteVariation.sub hB.finiteVariation
  have hDp := hC.predictable.sub hB.predictable
  have hDs := hD.stoppedProcess hτ
  have h1 : IsLocalMartingale (stoppedProcess (C - B) τ) 𝓕 P := by
    refine isLocalMartingale_congr_ae ((isStable_martingale (𝓕 := 𝓕) (P := P)).locally _
      (isLocalMartingale_sub hB.isLocalMartingale hC.isLocalMartingale) _ hτ) hDs.adapted
      hDs.cadlag ?_
    rw [← stoppedProcess_indicator_of_zero hD.zero]
    filter_upwards [h] with ω h1 t
    by_cases h0 : ⊥ < τ ω
    · simp only [stoppedProcess, indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from h0), Pi.sub_apply]
      rw [h1 _ ((coe_untopA_min t (τ ω)).trans_le (min_le_right _ _))]
      ring
    · simp only [stoppedProcess, indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from h0)]
  filter_upwards [ae_eq_zero_of_isLocalMartingale_of_isStronglyPredictable h1
    (hDp.stoppedProcess hτ) hDs] with ω h2 t ht
  have h3 := h2 t
  rw [stoppedProcess_eq_of_le ht] at h3
  exact (sub_eq_zero.1 h3).symm

/-- **The compensator is unique** up to indistinguishability. -/
theorem IsCompensator.ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P] (hB : IsCompensator 𝓕 P A B)
    (hC : IsCompensator 𝓕 P A C) : ∀ᵐ ω ∂P, ∀ t, B t ω = C t ω :=
  (hB.ae_eq_of_le hC (τ := fun _ ↦ ⊤) (by simp [IsStoppingTime]) (.of_forall fun _ _ _ ↦ rfl)).mono
    fun _ h t ↦ h t le_top

/-- The compensator of a difference is the difference of the compensators. -/
theorem IsCompensator.sub [IsFiniteMeasure P] (hB : IsCompensator 𝓕 P A B)
    (hC : IsCompensator 𝓕 P A' C) : IsCompensator 𝓕 P (A - A') (B - C) where
  finiteVariation := hB.finiteVariation.sub hC.finiteVariation
  predictable := hB.predictable.sub hC.predictable
  isLocalMartingale := by
    rw [sub_sub_sub_comm]
    exact isLocalMartingale_sub hB.isLocalMartingale hC.isLocalMartingale

/-- Compensators are linear. -/
theorem IsCompensator.add_smul [IsFiniteMeasure P] (hB : IsCompensator 𝓕 P A B)
    (hC : IsCompensator 𝓕 P A' C) (a : ℝ) :
    IsCompensator 𝓕 P (A + a • A') (B + a • C) where
  finiteVariation := hB.finiteVariation.add (hC.finiteVariation.const_smul a)
  predictable := hB.predictable.add (hC.predictable.const_smul a)
  isLocalMartingale := by
    have h := isLocalMartingale_add hB.isLocalMartingale
      (hC.isLocalMartingale.mul_of_measurable_bot (g := fun _ ↦ a) measurable_const)
    convert h using 1
    ext t ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Indistinguishable adapted càdlàg processes have the same compensators. More generally the
processes may differ by a local martingale. -/
theorem IsCompensator.of_isLocalMartingale_sub [IsFiniteMeasure P] (hB : IsCompensator 𝓕 P A B)
    (h : IsLocalMartingale (A' - A) 𝓕 P) : IsCompensator 𝓕 P A' B where
  finiteVariation := hB.finiteVariation
  predictable := hB.predictable
  isLocalMartingale := by
    convert isLocalMartingale_add h hB.isLocalMartingale using 1
    ext t ω
    simp only [Pi.sub_apply]
    ring

/-- **Compensators can be glued**: if the càdlàg process `A` agrees up to each `τₙ` with a process
which has the compensator `Bₙ`, it has a compensator `B`. Each path of `B` is `0` or, on every
`[0, T]`, a path of one of the `Bₙ`. -/
theorem exists_isCompensator_glue [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P) (ha : StronglyAdapted 𝓕 A)
    (hc : ∀ ω, IsCadlag (A · ω)) {A' B' : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : ∀ n, IsCompensator 𝓕 P (A' n) (B' n))
    (h : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω → A t ω = A' n t ω) :
    ∃ B, IsCompensator 𝓕 P A B ∧
      ∀ ω, (∀ t, B t ω = 0) ∨ ∀ T, ∃ n, ∀ t ≤ T, B t ω = B' n t ω := by
  obtain ⟨B, hBp, hBω, hBτ⟩ := exists_isStronglyPredictable_glue hτ (fun n ↦ (hB n).predictable)
    fun n ↦ (hB (n + 1)).ae_eq_of_le (hB n) (hτ.isStoppingTime n) (by
      filter_upwards [h n, h (n + 1), hτ.mono] with ω h1 h2 h3 t ht
      rw [← h1 t ht, h2 t (ht.trans (h3 n.le_succ))])
  -- up to each time a path of `B` is `0` or a path of one of the `Bₙ`
  have hBg (ω : Ω) (T : ℝ≥0) : ∃ g : ℝ≥0 → ℝ, IsCadlag g ∧ LocallyBoundedVariationOn g univ ∧
      g 0 = 0 ∧ ∀ t ≤ T, B t ω = g t := by
    rcases hBω ω with h1 | h1
    · exact ⟨fun _ ↦ 0, .const, (monotone_const.monotoneOn _).locallyBoundedVariationOn, rfl,
        fun t _ ↦ h1 t⟩
    · obtain ⟨n, hn⟩ := h1 T
      have h2 := (hB n).finiteVariation
      exact ⟨_, h2.cadlag ω, h2.boundedVariation ω, h2.zero ω, hn⟩
  have hBv : IsCadlagFiniteVariation 𝓕 B := ⟨hBp.stronglyAdapted,
    fun ω ↦ isCadlag_of_forall_eqOn fun T ↦ (hBg ω T).imp fun _ h ↦ ⟨h.1, h.2.2.2⟩,
    fun ω ↦ let ⟨_, _, _, h0, h⟩ := hBg ω 0; (h 0 le_rfl).trans h0,
    fun ω ↦ locallyBoundedVariationOn_of_forall_eqOn fun T ↦
      (hBg ω T).imp fun _ h ↦ ⟨h.2.1, h.2.2.2⟩⟩
  refine ⟨B, ⟨hBv, hBp, isLocalMartingale_of_forall_ae_eq hτ (fun n ↦ (hB n).isLocalMartingale)
    (ha.sub hBv.adapted) (fun ω ↦ (hc ω).sub (hBv.cadlag ω)) fun n ↦ ?_⟩, hBω⟩
  filter_upwards [h n, hBτ] with ω h1 h2 t ht
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h1 t ht, h2 n t ht]

/-! ### Integrals against a process and its compensator -/

/-- **The integral of a predictable process against a predictable process of finite variation is
predictable**, for a complete filtration and a locally bounded integrand. -/
theorem IsCadlagFiniteVariation.isStronglyPredictable_stieltjesOperator [𝓕.IsComplete P]
    (hA : IsCadlagFiniteVariation 𝓕 A) (hp : IsStronglyPredictable 𝓕 A)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    IsStronglyPredictable 𝓕 (hA.stieltjesOperator H) := by
  have hB := hA.isCadlagFiniteVariation_stieltjesOperator (P := P) hH hb
  set B := hA.stieltjesOperator H with hBdef
  have hS : MeasurableSet[𝓕 0] {ω | IsPathBounded H ω} :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hb.ae_isPathBounded)
      0).of_compl
  have h1 : StronglyMeasurable[𝓕.predictable] (uncurry A - leftProcess A) :=
    StronglyMeasurable.sub hp (stronglyMeasurable_leftProcess hA.adapted hA.cadlag)
  -- the jumps of the integral
  have h2 : IsStronglyPredictable 𝓕 (fun t ↦ {ω | IsPathBounded H ω}.indicator fun ω ↦
      (H * (uncurry A - leftProcess A)) (t, ω)) :=
    IsStronglyPredictable.indicator_of_bot (X := fun t ω ↦
      (H * (uncurry A - leftProcess A)) (t, ω)) (hH.mul h1) hS
  have h3 : uncurry B = leftProcess B + uncurry fun t ↦ {ω | IsPathBounded H ω}.indicator
      fun ω ↦ (H * (uncurry A - leftProcess A)) (t, ω) := by
    ext ⟨t, ω⟩
    by_cases hω : IsPathBounded H ω
    · have h4 := hA.integral_sub_leftLim hH hω t
      simp only [← hA.stieltjesOperator_of_isPathBounded hω, ← hBdef] at h4
      simp only [Pi.add_apply, uncurry_apply_pair, indicator_of_mem (show ω ∈
        {ω | IsPathBounded H ω} from hω), Pi.mul_apply, Pi.sub_apply, leftProcess]
      linarith
    · have h4 (t : ℝ≥0) : B t ω = 0 := hA.stieltjesOperator_of_not_isPathBounded hω t
      simp only [Pi.add_apply, uncurry_apply_pair, indicator_of_notMem (show ω ∉
        {ω | IsPathBounded H ω} from hω), add_zero, leftProcess, h4]
      exact continuous_const.continuousWithinAt.leftLim_eq.symm
  rw [IsStronglyPredictable, h3]
  exact (stronglyMeasurable_leftProcess hB.adapted hB.cadlag).add h2

/-- **The compensator of an integral**: for a predictable, locally bounded `H` the compensator of
`∫ H dA` is `∫ H dB`, if `B` is the compensator of `A`. -/
theorem IsCompensator.integral [IsFiniteMeasure P] [𝓕.IsComplete P] (h : IsCompensator 𝓕 P A B)
    (hA : IsCadlagFiniteVariation 𝓕 A) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    IsCompensator 𝓕 P (hA.stieltjesOperator H) (h.finiteVariation.stieltjesOperator H) where
  finiteVariation := h.finiteVariation.isCadlagFiniteVariation_stieltjesOperator hH hb
  predictable :=
    h.finiteVariation.isStronglyPredictable_stieltjesOperator (P := P) h.predictable hH hb
  isLocalMartingale := by
    have h1 := (hA.isIntegralOperator (P := P)).add (h.finiteVariation.isIntegralOperator.const_smul
      (-1))
    have h2 := h1.isLocalMartingale (by
      rw [neg_one_smul, ← sub_eq_add_neg]
      exact h.isLocalMartingale) hH hb
    rwa [neg_one_smul, ← sub_eq_add_neg] at h2

section Usual

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- An integrable increasing process has an increasing compensator. -/
private lemma IsCadlagIncreasing.exists_isCompensator_of_integrable (hA : IsCadlagIncreasing 𝓕 A)
    (hi : ∀ t, Integrable (A t) P) : ∃ B, IsCadlagIncreasing 𝓕 B ∧ IsCompensator 𝓕 P A B := by
  have h0 (t : ℝ≥0) (ω : Ω) : 0 ≤ A t ω := (hA.zero ω).symm.trans_le (hA.mono ω zero_le)
  have hs : Submartingale A 𝓕 P := submartingale_of_setIntegral_le hA.adapted hi fun s t hst S _ ↦
    setIntegral_mono (hi s).integrableOn (hi t).integrableOn fun ω ↦ hA.mono ω hst
  have hd : ClassDL A 𝓕 P := by
    have hp := hA.adapted.isStronglyProgressive_of_rightContinuous hA.rightContinuous
    refine ⟨hp, fun t ↦ uniformIntegrable_of_dominated_singleton (Y := A t) le_rfl
      ENNReal.one_ne_top (memLp_one_iff_integrable.2 (hi t)) (fun T ↦
        ((stronglyMeasurable_stoppedValue_of_le hp T.2.1 T.2.2).mono
          (𝓕.le' t)).aestronglyMeasurable) fun T ↦ .of_forall fun ω ↦ ?_⟩
    rw [stoppedValue, Real.norm_of_nonneg (h0 _ _)]
    exact hA.mono ω (WithTop.untopA_le (T.2.2 ω))
  obtain ⟨M, B, h1, h2, h3, h4, h5, h6, h7⟩ := hd.doob_meyer hs hA.cadlag
  have hB : IsCadlagIncreasing 𝓕 B :=
    ⟨h4.stronglyAdapted, fun ω ↦ (h5 ω).isRightContinuous, fun ω ↦ congrFun h7 ω, h6⟩
  refine ⟨B, hB, hB.isCadlagFiniteVariation, h4, ?_⟩
  rw [h1, add_sub_cancel_right]
  exact .of_prop ⟨h2, h3⟩

/-- **The compensator of an increasing process**: under the usual conditions an adapted càdlàg
increasing process which is locally dominated has an increasing compensator. -/
theorem IsCadlagIncreasing.exists_isCompensator (hA : IsCadlagIncreasing 𝓕 A)
    (h : IsLocallyDominated 𝓕 P A) : ∃ B, IsCadlagIncreasing 𝓕 B ∧ IsCompensator 𝓕 P A B := by
  obtain ⟨τ, hτ, h⟩ := h
  have hAn (n : ℕ) : IsCadlagIncreasing 𝓕 (stoppedProcess A (τ n)) := by
    have h1 := hA.isCadlagFiniteVariation.stoppedProcess (hτ.isStoppingTime n)
    exact ⟨h1.adapted, fun ω ↦ (h1.cadlag ω).isRightContinuous, h1.zero,
      fun ω ↦ (hA.mono ω).comp (monotone_untopA_min _)⟩
  choose B' hB'm hB' using fun n ↦ (hAn n).exists_isCompensator_of_integrable (P := P) fun t ↦ by
    obtain ⟨C, hC, h1⟩ := h n t
    rw [stoppedProcess_indicator_of_zero hA.zero] at h1
    exact hC.mono' (((hAn n).adapted t).mono (𝓕.le t)).aestronglyMeasurable
      (.of_forall fun ω ↦ h1 ω t le_rfl)
  obtain ⟨B, hB, h1⟩ := exists_isCompensator_glue hτ hA.adapted hA.cadlag hB'
    fun n ↦ .of_forall fun ω t ht ↦ (stoppedProcess_eq_of_le ht).symm
  refine ⟨B, ⟨hB.finiteVariation.adapted, fun ω ↦ (hB.finiteVariation.cadlag ω).isRightContinuous,
    hB.finiteVariation.zero, fun ω s t hst ↦ ?_⟩, hB⟩
  rcases h1 ω with h2 | h2
  · exact ((h2 s).trans (h2 t).symm).le
  · obtain ⟨n, hn⟩ := h2 t
    simp only [hn s hst, hn t le_rfl]
    exact (hB'm n).mono ω hst

/-- **Existence of the compensator**: under the usual conditions an adapted càdlàg process of finite
variation has a compensator exactly if it is locally dominated. -/
theorem IsCadlagFiniteVariation.exists_isCompensator_iff (hA : IsCadlagFiniteVariation 𝓕 A) :
    (∃ B, IsCompensator 𝓕 P A B) ↔ IsLocallyDominated 𝓕 P A := by
  constructor
  · rintro ⟨B, hB⟩
    have h1 := (isLocallyDominated_of_isLocalMartingale hB.isLocalMartingale).add
      (IsLocallyBounded.isLocallyDominated hB.finiteVariation.adapted hB.finiteVariation.cadlag
        (isLocallyBounded_of_isStronglyPredictable hB.predictable hB.finiteVariation.cadlag))
    rwa [sub_add_cancel] at h1
  · intro h
    have hV := hA.isLocallyDominated_variationProcess_iff.2
      ((isLocallyDominated_iff_jump hA.adapted hA.cadlag).1 h)
    obtain ⟨B, -, hB⟩ := hA.variationAdd.exists_isCompensator (hV.add h)
    obtain ⟨C, -, hC⟩ := hA.variation.exists_isCompensator hV
    have h1 := hB.sub hC
    rw [add_sub_cancel_left] at h1
    exact ⟨_, h1⟩

/-! ### Increasing processes: equal means -/

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- A process from `0`, stopped at a time up to which it is bounded, is integrable. -/
private lemma integrable_stoppedProcess_of_bound (hB : IsCadlagFiniteVariation 𝓕 B)
    (hτ : IsStoppingTime 𝓕 τ) {c : ℝ}
    (hc : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → |B t ω| ≤ c) (t : ℝ≥0) :
    Integrable (stoppedProcess B τ t) P := by
  refine .of_bound (((hB.stoppedProcess hτ).adapted t).mono (𝓕.le t)).aestronglyMeasurable |c|
    (.of_forall fun ω ↦ ?_)
  have h2 := coe_untopA_min t (τ ω)
  rw [stoppedProcess, Real.norm_eq_abs]
  rcases eq_or_ne (min (t : WithTop ℝ≥0) (τ ω)).untopA 0 with h3 | h3
  · rw [h3, hB.zero, abs_zero]
    exact abs_nonneg _
  · exact (hc ω _ (pos_iff_ne_zero.2 h3) (h2.trans_le (min_le_right _ _))).trans (le_abs_self _)

/-- The paths of the compensator of an increasing process are increasing, almost surely, for a
finite measure and under the usual conditions. -/
theorem IsCompensator.ae_monotone (h : IsCompensator 𝓕 P A B) (hA : IsCadlagIncreasing 𝓕 A) :
    ∀ᵐ ω ∂P, Monotone (B · ω) := by
  obtain ⟨C, hC, h1⟩ := hA.exists_isCompensator
    (hA.isCadlagFiniteVariation.exists_isCompensator_iff.1 ⟨B, h⟩)
  filter_upwards [h.ae_eq h1] with ω h2
  rw [funext h2]
  exact hC.mono ω

/-- **An increasing process and its compensator have the same mean** at each time, finite or not,
for a finite measure and under the usual conditions. -/
theorem IsCompensator.lintegral_eq (h : IsCompensator 𝓕 P A B) (hA : IsCadlagIncreasing 𝓕 A)
    (t : ℝ≥0) : ∫⁻ ω, ENNReal.ofReal (A t ω) ∂P = ∫⁻ ω, ENNReal.ofReal (B t ω) ∂P := by
  have hBv := h.finiteVariation
  obtain ⟨τ, hτ, hN⟩ := h.isLocalMartingale
  obtain ⟨ρ, c, hρ, hc⟩ := isLocallyBounded_of_isStronglyPredictable (P := P) h.predictable
    hBv.cadlag
  have hσ := hτ.min hρ
  set σ := τ ⊓ ρ with hσdef
  have hA0 (s : ℝ≥0) (ω : Ω) : 0 ≤ A s ω := (hA.zero ω).symm.trans_le (hA.mono ω zero_le)
  have hBm := h.ae_monotone hA
  have hB0 : ∀ᵐ ω ∂P, ∀ s, 0 ≤ B s ω := hBm.mono fun ω h1 s ↦
    (hBv.zero ω).symm.trans_le (h1 zero_le)
  -- the two means agree along the localising sequence
  have key (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (σ n) t ω) ∂P
      = ∫⁻ ω, ENNReal.ofReal (stoppedProcess B (σ n) t ω) ∂P := by
    have h1 := (stable_stoppedProcess_inf (isStable_martingale (𝓕 := 𝓕) (P := P)) hρ n (hN n)).1
    rw [stoppedProcess_indicator_of_zero fun ω ↦ by simp [hA.zero, hBv.zero]] at h1
    have hBi : Integrable (stoppedProcess B (σ n) t) P :=
      integrable_stoppedProcess_of_bound hBv (hσ.isStoppingTime n)
        (fun ω s h0 hs ↦ hc n ω s h0 (hs.trans inf_le_right)) t
    have hAe : stoppedProcess A (σ n) t
        = stoppedProcess (A - B) (σ n) t + stoppedProcess B (σ n) t := by
      ext ω
      simp only [stoppedProcess, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
    have hAi : Integrable (stoppedProcess A (σ n) t) P := by
      rw [hAe]
      exact (h1.integrable t).add hBi
    rw [← ofReal_integral_eq_lintegral_ofReal hAi (.of_forall fun ω ↦ hA0 _ ω),
      ← ofReal_integral_eq_lintegral_ofReal hBi (hB0.mono fun ω h ↦ h _), hAe,
      integral_add' (h1.integrable t) hBi]
    have h4 := h1.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    simp only [setIntegral_univ] at h4
    rw [← h4, integral_congr_ae (.of_forall fun ω ↦ show stoppedProcess (A - B) (σ n) 0 ω = 0 by
      simp only [stoppedProcess, untopA_min_zero, Pi.sub_apply, hA.zero, hBv.zero, sub_self]),
      integral_zero, zero_add]
  -- monotone convergence
  have hlim {D : ℝ≥0 → Ω → ℝ} (hD : IsCadlagFiniteVariation 𝓕 D)
      (hDm : ∀ᵐ ω ∂P, Monotone (D · ω)) :
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (stoppedProcess D (σ n) t ω) ∂P) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (D t ω) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ((((hD.stoppedProcess
      (hσ.isStoppingTime n)).adapted t).mono (𝓕.le t)).measurable.ennreal_ofReal).aemeasurable)
      ?_ ?_
    · filter_upwards [hDm, hσ.mono] with ω h1 h2 n m hnm
      exact ENNReal.ofReal_le_ofReal (h1 (WithTop.untopA_mono
        (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)) (min_le_min_left _ (h2 hnm))))
    · filter_upwards [hσ.tendsto_top] with ω h1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
      rw [stoppedProcess_eq_of_le (le_of_lt hn)]
  exact tendsto_nhds_unique (hlim hA.isCadlagFiniteVariation (.of_forall hA.mono))
    ((hlim hBv hBm).congr fun n ↦ (key n).symm)

/-- **The dual predictable projection.** Let the measure be finite and the filtration satisfy the
usual conditions. Let `A` be an increasing process and `B` a predictable increasing process, both
adapted, right-continuous and from `0`. Then `B` is the compensator of `A` if and only if
`E ∫_{(0, T]} H dA = E ∫_{(0, T]} H dB` for all `T` and all predictable `H ≥ 0`, that is, if the
two processes have the same Doléans measures on the predictable σ-algebra. -/
theorem isCompensator_iff_doleans_eq (hA : IsCadlagIncreasing 𝓕 A) (hB : IsCadlagIncreasing 𝓕 B)
    (hp : IsStronglyPredictable 𝓕 B) :
    IsCompensator 𝓕 P A B ↔ ∀ T, hA.doleans T P = hB.doleans T P := by
  constructor
  · intro h T
    refine @Measure.ext _ 𝓕.predictable _ _ fun S hS ↦ ?_
    set H : ℝ≥0 × Ω → ℝ := S.indicator 1 with hHdef
    have hH : StronglyMeasurable[𝓕.predictable] H := stronglyMeasurable_one.indicator hS
    have h0 (z : ℝ≥0 × Ω) : 0 ≤ H z := indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hb : IsLocallyBounded 𝓕 P H := isLocallyBounded_of_bounded (c := 1) fun z ↦ by
      by_cases hz : z ∈ S <;> simp [hHdef, hz]
    have hpb (ω : Ω) : IsPathBounded H ω := fun t ↦ ⟨1, fun s _ ↦ by
      by_cases hz : (s, ω) ∈ S <;> simp [hHdef, hz]⟩
    have h1 := h.integral hA.isCadlagFiniteVariation hH hb
    have e {D : ℝ≥0 → Ω → ℝ} (hD : IsCadlagIncreasing 𝓕 D) :
        hD.isCadlagFiniteVariation.stieltjesOperator H = hD.pathIntegral H := by
      ext t ω
      rw [hD.isCadlagFiniteVariation.stieltjesOperator_of_isPathBounded (hpb ω),
        hD.integral_eq_pathIntegral]
    rw [e hA, e hB] at h1
    have h2 := h1.lintegral_eq ⟨fun t ↦ hA.stronglyAdapted_pathIntegral hH t, fun ω ↦
      (hA.isCadlag_pathIntegral hH (hpb ω)).isRightContinuous, hA.pathIntegral_zero H,
      fun ω ↦ hA.monotone_pathIntegral hH (hpb ω) h0⟩ T
    have e' {D : ℝ≥0 → Ω → ℝ} (hD : IsCadlagIncreasing 𝓕 D) :
        hD.doleans T P S = ∫⁻ ω, ENNReal.ofReal (hD.pathIntegral H T ω) ∂P := by
      rw [hD.doleans_apply T hS]
      refine lintegral_congr fun ω ↦ ?_
      have hSω : MeasurableSet ((fun t ↦ (t, ω)) ⁻¹' S) :=
        measurable_prodMk_right (𝓕.predictable_le_prod S hS)
      have h3 := integral_indicator_one (μ := hD.pathMeasure T ω) hSω
      rw [IsCadlagIncreasing.pathIntegral, show (fun s ↦ H (s, ω)) =
        ((fun t ↦ (t, ω)) ⁻¹' S).indicator 1 from rfl, h3, ofReal_measureReal]
    rw [e' hA, e' hB, h2]
  · intro h
    obtain ⟨ρ, c, hρ, hc⟩ := isLocallyBounded_of_isStronglyPredictable (P := P) hp hB.cadlag
    refine ⟨hB.isCadlagFiniteVariation, hp, ρ, hρ, fun n ↦ ?_⟩
    rw [stoppedProcess_indicator_of_zero fun ω ↦ by simp [hA.zero, hB.zero]]
    have hAs := hA.isCadlagFiniteVariation.stoppedProcess (hρ.isStoppingTime n)
    have hBs := hB.isCadlagFiniteVariation.stoppedProcess (hρ.isStoppingTime n)
    -- the predictable rectangles `(s, t] × F`, cut off at `ρ n`
    have hR (s t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) : MeasurableSet[𝓕.predictable]
        (Ioc s t ×ˢ F ∩ cutIoc (ρ n) 1 ⁻¹' {1}) :=
      (measurableSet_predictable_Ioc_prod s t hF).inter ((stronglyMeasurable_cutIoc
        (hρ.isStoppingTime n) stronglyMeasurable_one).measurable (measurableSet_singleton 1))
    have e {D : ℝ≥0 → Ω → ℝ} (hD : IsCadlagIncreasing 𝓕 D) (s t : ℝ≥0) {F : Set Ω}
        (hF : MeasurableSet[𝓕 s] F) (hst : s ≤ t) :
        hD.doleans t P (Ioc s t ×ˢ F ∩ cutIoc (ρ n) 1 ⁻¹' {1}) = ∫⁻ ω in F,
          ENNReal.ofReal (stoppedProcess D (ρ n) t ω - stoppedProcess D (ρ n) s ω) ∂P := by
      rw [hD.doleans_apply t (hR s t hF), ← lintegral_indicator (𝓕.le s F hF)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ F
      swap
      · rw [indicator_of_notMem hω, show (fun r ↦ (r, ω)) ⁻¹' (Ioc s t ×ˢ F ∩
          cutIoc (ρ n) 1 ⁻¹' {1}) = ∅ from eq_empty_of_forall_notMem fun r hr ↦ hω hr.1.2,
          measure_empty]
      have hu := coe_untopA_min t (ρ n ω)
      have hv := coe_untopA_min s (ρ n ω)
      rw [indicator_of_mem hω]
      simp only [stoppedProcess]
      set u := (min (t : WithTop ℝ≥0) (ρ n ω)).untopA
      set v := (min (s : WithTop ℝ≥0) (ρ n ω)).untopA
      have hut : u ≤ t := WithTop.coe_le_coe.1 (hu.trans_le (min_le_left _ _))
      have h1 : (fun r ↦ (r, ω)) ⁻¹' (Ioc s t ×ˢ F ∩ cutIoc (ρ n) 1 ⁻¹' {1}) = Ioc s u := by
        ext r
        constructor
        · rintro ⟨⟨h2, -⟩, h3⟩
          refine ⟨h2.1, WithTop.coe_le_coe.1 (hu ▸ le_min (WithTop.coe_le_coe.2 h2.2) ?_)⟩
          by_contra h4
          have h5 : cutIoc (ρ n) 1 (r, ω) = 0 :=
            indicator_of_notMem (fun h6 : (r, ω) ∈ {p : ℝ≥0 × Ω | 0 < p.1 ∧ ↑p.1 ≤ ρ n p.2} ↦
              h4 h6.2) _
          exact zero_ne_one (h5.symm.trans h3)
        · intro h2
          have h3 : (r : WithTop ℝ≥0) ≤ min (t : WithTop ℝ≥0) (ρ n ω) :=
            (WithTop.coe_le_coe.2 h2.2).trans_eq hu
          exact ⟨⟨⟨h2.1, h2.2.trans hut⟩, hω⟩,
            cutIoc_of_le (zero_le.trans_lt h2.1) (h3.trans (min_le_right _ _))⟩
      rw [h1, hD.pathMeasure_Ioc, min_eq_left hut, min_eq_left hst]
      rcases le_or_gt (s : WithTop ℝ≥0) (ρ n ω) with h2 | h2
      · rw [min_eq_left h2] at hv
        rw [WithTop.coe_injective hv]
      · have h3 : u = v := WithTop.coe_injective (by
          rw [hu, hv, min_eq_right h2.le, min_eq_right (h2.le.trans (WithTop.coe_le_coe.2 hst))])
        have h4 : u ≤ s := h3 ▸ WithTop.coe_le_coe.1 (hv.trans_le (min_le_left _ _))
        rw [← h3, sub_self, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
        exact sub_nonpos.2 (hD.mono ω h4)
    have hm {D : ℝ≥0 → Ω → ℝ} (hD : IsCadlagIncreasing 𝓕 D) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
        0 ≤ stoppedProcess D (ρ n) t ω - stoppedProcess D (ρ n) s ω :=
      sub_nonneg.2 (hD.mono ω (monotone_untopA_min _ hst))
    have hBi : ∀ t, Integrable (stoppedProcess B (ρ n) t) P :=
      integrable_stoppedProcess_of_bound hB.isCadlagFiniteVariation (hρ.isStoppingTime n) (hc n)
    have hAi (t : ℝ≥0) : Integrable (stoppedProcess A (ρ n) t) P := by
      have h1 := e hA 0 t MeasurableSet.univ zero_le
      rw [h t, e hB 0 t MeasurableSet.univ zero_le] at h1
      simp only [Measure.restrict_univ, hAs.zero, hBs.zero, sub_zero] at h1
      have h0 (ω : Ω) : 0 ≤ stoppedProcess A (ρ n) t ω := by
        simpa only [hAs.zero, sub_zero] using hm hA (zero_le (a := t)) ω
      rw [← lintegral_ofReal_ne_top_iff_integrable
        ((hAs.adapted t).mono (𝓕.le t)).aestronglyMeasurable (.of_forall h0), ← h1]
      exact (hBi t).lintegral_lt_top.ne
    refine ⟨martingale_iff_setIntegral_eq.2 ⟨(hAs.sub hBs).adapted, fun t ↦ (hAi t).sub (hBi t),
      fun s t hst F hF ↦ ?_⟩, (hAs.sub hBs).cadlag⟩
    have h1 := e hA s t hF hst
    rw [h t, e hB s t hF hst] at h1
    have h2 {D : ℝ≥0 → Ω → ℝ} (hD : IsCadlagIncreasing 𝓕 D)
        (hi : ∀ t, Integrable (stoppedProcess D (ρ n) t) P) :
        ENNReal.toReal (∫⁻ ω in F, ENNReal.ofReal
          (stoppedProcess D (ρ n) t ω - stoppedProcess D (ρ n) s ω) ∂P) =
        ∫ ω in F, stoppedProcess D (ρ n) t ω ∂P - ∫ ω in F, stoppedProcess D (ρ n) s ω ∂P := by
      rw [← integral_sub (hi t).integrableOn (hi s).integrableOn, integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun ω ↦ hm hD hst ω) ((hi t).sub (hi s)).aestronglyMeasurable.restrict]
    have h3 := congrArg ENNReal.toReal h1
    rw [h2 hB hBi, h2 hA hAi] at h3
    have h4 (r : ℝ≥0) : ∫ ω in F, stoppedProcess (A - B) (ρ n) r ω ∂P =
        ∫ ω in F, stoppedProcess A (ρ n) r ω ∂P - ∫ ω in F, stoppedProcess B (ρ n) r ω ∂P :=
      integral_sub (hAi r).integrableOn (hBi r).integrableOn
    rw [h4, h4]
    linarith

/-- **An increasing process and its compensator give the same mean to every path integral**
`∫_(0,T] f dA` of a predictable `f ≥ 0`, finite or not, under the usual conditions. -/
theorem IsCompensator.lintegral_lintegral_eq {f : ℝ≥0 × Ω → ℝ≥0∞} (h : IsCompensator 𝓕 P A B)
    (hA : IsCadlagIncreasing 𝓕 A) (hB : IsCadlagIncreasing 𝓕 B) (hf : Measurable[𝓕.predictable] f)
    (T : ℝ≥0) : ∫⁻ ω, ∫⁻ s, f (s, ω) ∂hA.pathMeasure T ω ∂P
      = ∫⁻ ω, ∫⁻ s, f (s, ω) ∂hB.pathMeasure T ω ∂P := by
  rw [← hA.lintegral_doleans T hf, ← hB.lintegral_doleans T hf,
    (isCompensator_iff_doleans_eq hA hB h.predictable).1 h T]

/-! ### Thin integrands -/

omit [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
private lemma jump_add_smul (hX : ∀ ω, IsCadlag (X · ω)) (hY : ∀ ω, IsCadlag (Y · ω)) (a : ℝ)
    (t : ℝ≥0) (ω : Ω) : (X + a • Y) t ω - leftProcess (X + a • Y) (t, ω) =
      X t ω - leftProcess X (t, ω) + a * (Y t ω - leftProcess Y (t, ω)) := by
  have h : leftProcess (X + a • Y) (t, ω) = leftProcess X (t, ω) + a * leftProcess Y (t, ω) :=
    leftLim_add_mul (hX ω) (hY ω) a t
  rw [h, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If the sum `V` of the jumps `H ΔM` has finite variation, `∫ H dM` has finite variation. -/
private lemma exists_ae_eq_isCadlagFiniteVariation (hI : IsIntegralOperator 𝓕 P M I)
    (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H)
    (hs : ∀ᵐ ω ∂P, {s | H (s, ω) ≠ 0}.Countable) (hV : IsCadlagFiniteVariation 𝓕 V)
    (h : ∀ᵐ ω ∂P, ∀ t,
      V t ω - leftProcess V (t, ω) = H (t, ω) * (M t ω - leftProcess M (t, ω))) :
    ∃ F, IsCadlagFiniteVariation 𝓕 F ∧ ∀ᵐ ω ∂P, ∀ t, I H t ω = F t ω := by
  have hN := hI.isLocalMartingale hM hH hb
  have hNa := hI.adapted H hH hb
  have hNc := hI.cadlag H hH hb
  have hj := hI.jump_ae_eq hH hb
  -- the compensator of `V`
  obtain ⟨C, hC⟩ := hV.exists_isCompensator_iff.2 <| (isLocallyDominated_iff_jump (P := P)
    hV.adapted hV.cadlag).2 <| ((isLocallyDominated_iff_jump hNa hNc).1
      (isLocallyDominated_of_isLocalMartingale hN)).mono_ae (by
        filter_upwards [h, hj] with ω h1 h2 t
        exact (congrArg abs ((h1 t).trans (h2 t).symm)).le)
  have hCv := hC.finiteVariation
  have hF : IsCadlagFiniteVariation 𝓕 (V + (-1 : ℝ) • C) := by
    rw [neg_one_smul, ← sub_eq_add_neg]
    exact hV.sub hCv
  set F := V + (-1 : ℝ) • C with hFdef
  set W : ℝ≥0 → Ω → ℝ := I H + (-1 : ℝ) • F with hW
  have hWm : IsLocalMartingale W 𝓕 P := by
    rw [hW, hFdef, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact isLocalMartingale_sub hN hC.isLocalMartingale
  have hWa : StronglyAdapted 𝓕 W := hNa.add fun t ↦ (hF.adapted t).const_smul (-1 : ℝ)
  have hWc (ω : Ω) : IsCadlag (W · ω) := (hNc ω).add ((hF.cadlag ω).const_smul (-1 : ℝ))
  -- the jumps of `W` are those of `C`, so there are none
  have hWj : ∀ᵐ ω ∂P, ∀ t, W t ω - leftProcess W (t, ω) = C t ω - leftProcess C (t, ω) := by
    filter_upwards [h, hj] with ω h1 h2 t
    have h3 : I H t ω - leftProcess (I H) (t, ω) = _ := h2 t
    rw [hW, jump_add_smul hNc hF.cadlag, hFdef, jump_add_smul hV.cadlag hCv.cadlag, h1 t, h3]
    simp only [leftProcess]
    ring
  have hWcont : ∀ᵐ ω ∂P, Continuous (W · ω) := by
    have h1 := ae_mul_jump_mul_jump_eq_zero_of_nonneg (H := fun _ ↦ 1) hWm hWa hWc hCv
      hC.predictable stronglyMeasurable_const
      (isLocallyBounded_of_bounded (c := 1) fun _ ↦ abs_one.le) (by
        filter_upwards [hWj] with ω h1 s
        rw [h1, one_mul]
        exact mul_self_nonneg _)
    filter_upwards [h1, hWj] with ω h1 h2
    refine (continuous_iff_sub_leftLim_eq_zero (hWc ω)).2 fun t ↦ ?_
    have h3 := h1 t
    rw [← h2, one_mul] at h3
    exact mul_self_eq_zero.1 h3
  -- the quadratic variation of `W` is `0`
  obtain ⟨J, hJ⟩ := (hF.isIntegrator (P := P)).exists_isIntegralOperator
  have hNI := hI.assoc hH hb
  have hWI := hNI.add (hJ.const_smul (-1))
  obtain ⟨L, hL⟩ := exists_isIntegralOperator_covariation hI hWI ha hc hWa hWc
  obtain ⟨U, hU, hUe⟩ := exists_isCadlagFiniteVariation_covariation hI hWI ha hc hWa hWc
  have hLU : IsIntegralOperator 𝓕 P U L := hL.iff_of_sub_zero.2 (hUe.mono fun ω h t ↦ by
    rw [h, h])
  have hWW : ∀ᵐ ω ∂P, ∀ t, covariation (fun K ↦ I (K * H) + (-1 : ℝ) • J K)
      (fun K ↦ I (K * H) + (-1 : ℝ) • J K) W W t ω = 0 := by
    filter_upwards [covariation_add_smul_ae_eq hWI hNI hJ hWI hNa hNc hF.adapted hF.cadlag hWa hWc,
      covariation_ae_eq_zero hJ hWI hF.adapted hF.cadlag (.of_forall hF.boundedVariation) hWa hWc
        (hWcont.mono fun ω h t ↦ .inr h.continuousAt),
      covariation_integral_left_ae_eq hI hWI hL ha hc hWa hWc hH hb,
      hLU.ae_hasSum_of_countable hU hH hb hs, hUe, hWcont,
      jump_covariation_ae_eq hI hWI ha hc hWa hWc] with ω e1 e2 e3 e4 e5 e6 e7 t
    rw [e1, e2, e3, mul_zero, add_zero]
    refine (e4 t).unique (hasSum_zero.congr_fun fun s ↦ ?_)
    have h1 := e7 s
    rw [e6.continuousWithinAt.leftLim_eq, sub_self, mul_zero, funext e5, e5] at h1
    rw [leftProcess, h1, mul_zero]
  refine ⟨F, hF, ?_⟩
  filter_upwards [ae_eq_zero_of_covariation_self_ae_eq_zero hWI hWm hWa hWc (by
    filter_upwards [hI.zero_ae_eq hH hb] with ω h1
    simp only [Pi.add_apply, Pi.smul_apply, h1, hF.zero, smul_zero, add_zero]) hWW] with ω h1 t
  have h2 := h1 t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  linarith

/-- **The integral of a thin integrand is the sum of its jumps**, for a finite measure and under the
usual conditions. Let `H` be predictable, locally bounded and different from `0` at countably many
times only, almost surely, and let `X` be a semimartingale. If the
sums `∑_{0 < s ≤ t} H_s ΔX_s` converge absolutely to a process `V` of finite variation, then
`∫ H dX = V`. -/
theorem IsIntegralOperator.ae_eq_of_hasSum_jump (hI : IsIntegralOperator 𝓕 P X I)
    (hX : IsSemimartingale 𝓕 P X) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) (hs : ∀ᵐ ω ∂P, {s | H (s, ω) ≠ 0}.Countable)
    (hV : IsCadlagFiniteVariation 𝓕 V) (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun s : Ioc 0 t ↦ H (s, ω) * (X s ω - leftProcess X (s, ω))) (V t ω)) :
    ∀ᵐ ω ∂P, ∀ t, I H t ω = V t ω := by
  classical
  obtain ⟨-, M, A, hM, ha, hc, -, hA, hXe⟩ := id hX
  obtain ⟨J, hJ⟩ := (isIntegrator_of_isLocalMartingale hM ha hc).exists_isIntegralOperator
  have hD := hA.isCadlagFiniteVariation_stieltjesOperator (P := P) hH hb
  have hDe := hA.stieltjesOperator_ae_eq (P := P) hb
  -- the integral against `M` has finite variation, so the one against `X` has it as well
  obtain ⟨F, hF, hFe⟩ := exists_ae_eq_isCadlagFiniteVariation hJ hM ha hc hH hb hs
    (V := V + (-1 : ℝ) • hA.stieltjesOperator H)
    (by simpa only [neg_one_smul, ← sub_eq_add_neg] using hV.sub hD) (by
      filter_upwards [h, hDe, hb.ae_isPathBounded] with ω h1 h2 h3 t
      have e1 := hA.integral_sub_leftLim hH h3 t
      rw [← h2 t, ← funext h2] at e1
      have e2 : V t ω - leftProcess V (t, ω) = H (t, ω) * (X t ω - leftProcess X (t, ω)) := by
        rcases eq_or_ne t 0 with rfl | ht
        · rw [leftProcess_zero, leftProcess_zero, sub_self, sub_self, mul_zero]
        · refine sub_leftLim_of_hasSum (b := (V · ω))
            (w := fun s ↦ H (s, ω) * (X s ω - leftProcess X (s, ω))) (fun t ↦ ?_)
            (pos_iff_ne_zero.2 ht)
          rw [hV.zero, sub_zero]
          exact h1 t
      rw [jump_add_smul hV.cadlag hD.cadlag, e2, sub_leftProcess_of_eq_add hXe hc hA.cadlag]
      simp only [leftProcess] at e1 ⊢
      rw [e1]
      ring)
  have hFD := hF.add hD
  have hIe : ∀ᵐ ω ∂P, ∀ t, I H t ω = (F + hA.stieltjesOperator H) t ω := by
    filter_upwards [hI.ae_eq_add_integral hJ hA hXe hH hb, hFe, hDe] with ω h1 h2 h3 t
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3]
  -- `∫ H dX` lives on the set `{H ≠ 0}`
  have hK := (hI.assoc hH hb).iff_of_sub_zero.2 (hIe.mono fun ω h t ↦
    congrArg₂ (· - ·) (h t) (h 0))
  set S : Set (ℝ≥0 × Ω) := {z | H z ≠ 0} with hS
  set G : ℝ≥0 × Ω → ℝ := S.indicator 1 with hG
  have hGm : StronglyMeasurable[𝓕.predictable] G :=
    stronglyMeasurable_one.indicator (hH.measurable (measurableSet_singleton 0).compl)
  have hGb : IsLocallyBounded 𝓕 P G := isLocallyBounded_of_bounded (c := 1) fun z ↦ by
    by_cases hz : z ∈ S <;> simp [hG, hz]
  have hGH : G * H = H := by
    ext z
    by_cases hz : H z = 0 <;> simp [hG, hS, hz]
  filter_upwards [hK.ae_hasSum_of_countable hFD hGm hGb (hs.mono fun ω hω ↦ hω.mono fun s hs ↦
    show H (s, ω) ≠ 0 from fun h0 ↦ hs (by simp [hG, hS, h0])), h, hIe,
    hI.jump_ae_eq hH hb] with ω h1 h2 h3 h4 t
  have h5 := h1 t
  rw [hGH] at h5
  refine h5.unique ((h2 t).congr_fun fun s ↦ ?_)
  rw [leftProcess, ← funext h3, ← h3, h4 s, ← mul_assoc]
  exact congrArg (· * _) (congrFun hGH (s, ω))

/-- **Yœurp's lemma**: for a local martingale `M` and a predictable process `B` of finite variation
the covariation `[M, B]` is the integral `∫ ΔB dM`, for a finite measure and under the usual
conditions. -/
theorem covariation_ae_eq_integral_jump (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P B J) (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, IsCadlag (M · ω)) (hB : IsCadlagFiniteVariation 𝓕 B)
    (hp : IsStronglyPredictable 𝓕 B) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J M B t ω
      = I (fun z ↦ uncurry B z - leftProcess B z) t ω := by
  obtain ⟨h1, h2⟩ := stronglyMeasurable_jump_and_isLocallyBounded (P := P) hp hB.cadlag
  obtain ⟨V, hV, hVe⟩ := exists_isCadlagFiniteVariation_covariation hI hJ ha hc hB.adapted
    hB.cadlag
  have h3 := hI.ae_eq_of_hasSum_jump (isSemimartingale_of_isLocalMartingale hM ha hc) h1 h2
    (.of_forall fun ω ↦ (countable_leftJumpSet_of_isCadlag (hB.cadlag ω)).mono fun s hs ↦ by
      rw [mem_leftJumpSet_iff, jump_eq_sub_leftLim]
      exact hs) hV (by
    filter_upwards [ae_hasSum_covariation hJ hI hB.adapted hB.cadlag
      (.of_forall hB.boundedVariation) ha hc, hVe] with ω h4 h5 t
    rw [← h5, covariation_comm]
    exact h4 t)
  filter_upwards [h3, hVe] with ω h4 h5 t
  rw [h5]
  exact (h4 t).symm

/-- The covariation of a local martingale and a predictable process of finite variation is a local
martingale, for a finite measure and under the usual conditions. -/
theorem isLocalMartingale_covariation (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P B J) (hM : IsLocalMartingale M 𝓕 P) (ha : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, IsCadlag (M · ω)) (hB : IsCadlagFiniteVariation 𝓕 B)
    (hp : IsStronglyPredictable 𝓕 B) : IsLocalMartingale (covariation I J M B) 𝓕 P := by
  obtain ⟨h1, h2⟩ := stronglyMeasurable_jump_and_isLocallyBounded (P := P) hp hB.cadlag
  exact isLocalMartingale_congr_ae (hI.isLocalMartingale hM h1 h2)
    (stronglyAdapted_covariation hI hJ ha hc hB.adapted hB.cadlag)
    (isCadlag_covariation hI hJ ha hc hB.adapted hB.cadlag)
    ((covariation_ae_eq_integral_jump hI hJ hM ha hc hB hp).mono fun ω h t ↦ (h t).symm)

end Usual

end MathFinLib
