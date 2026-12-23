/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.ContinuousBracket
public import MathFinLib.Probability.Brownian.ExitTime
public import Mathlib.MeasureTheory.Integral.Indicator
import MathFinLib.Probability.Martingales.MartingaleSetIntegral
import BrownianMotion.StochasticIntegral.OptionalSampling

/-!
# The bracket of a continuous local martingale

A bracket of a local martingale `M` is a nondecreasing continuous adapted process `A`, started at
`0`, such that `M² − A` is a local martingale. For a filtration complete for `P`, every continuous
local martingale started at `0` has one, unique up to indistinguishability, and the sums of squared
increments of `M` along the dyadic grids of `[0, T]` converge to it uniformly on `[0, T]` in
probability. The bracket is built by stopping `M` when it leaves `[−n, n]`, taking the bracket of
each bounded martingale so obtained, and gluing: the same gluing serves for any processes that
agree up to the stopping times of an increasing sequence.

## Main definitions

* `IsLocalBracket`: `A` is a bracket of the local martingale `M`.

## Main results

* `IsBracket.stoppedProcess`: stopping a martingale stops its bracket.
* `exists_glue`: gluing processes that are consistent along increasing stopping times.
* `IsLocalBracket.ae_eq`: a continuous local martingale has at most one bracket.
* `exists_isLocalBracket`: it has one.
* `IsLocalBracket.tendsto_measure_sqSum`: the dyadic sums of squared increments converge to it,
  uniformly on `[0, T]` in probability.
* `martingale_mul_stopped_sub`: if `X Y − A` is a local martingale, then
  `X^τ Y^τ' − A^(min τ τ')` is a martingale, when both stopped factors are bounded. After
  `min τ τ'` one of the two factors is constant, so the bracket of two local martingales can be read
  from versions that are localised at different times.
* `isLocalizingSequence_natCast`: the constant times `n` localise.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §1.5

## Tags

quadratic variation, continuous local martingale, localisation, stopping time, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M A : ℝ≥0 → Ω → ℝ}

/-- The probability that the `n`-th time of a localising sequence comes before `T` tends to
`0`. -/
theorem _root_.ProbabilityTheory.IsLocalizingSequence.tendsto_measure_le [IsFiniteMeasure P]
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence 𝓕 σ P) (T : ℝ≥0) :
    Tendsto (fun n ↦ P {ω | σ n ω ≤ T}) atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := ∅) (As := fun n ↦ {ω | σ n ω ≤ T}) MeasurableSet.empty
    (fun n ↦ (𝓕.le T) _ (hσ.isStoppingTime n T))
    (hσ.tendsto_top.mono fun ω hω ↦ by
      filter_upwards [hω.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))] with n hn
      exact iff_of_false hn.not_ge (Set.notMem_empty ω))
  simpa using h

/-- The deterministic times `n` localise. -/
theorem isLocalizingSequence_natCast (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) P where
  isStoppingTime _ := isStoppingTime_const 𝓕 _
  mono := .of_forall fun _ _ _ h ↦ WithTop.coe_le_coe.2 (Nat.cast_le.2 h)
  tendsto_top := .of_forall fun _ ↦ WithTop.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop

/-! ### Stopping a process that starts at zero -/

/-- For a process that starts at `0`, the indicator in Mathlib's localisation is inert. -/
theorem stoppedProcess_indicator_of_zero {X : ℝ≥0 → Ω → ℝ} (h0 : ∀ ω, X 0 ω = 0)
    (σ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator (X i)) σ = stoppedProcess X σ := by
  funext t ω
  by_cases h : ⊥ < σ ω
  · exact Set.indicator_of_mem (show ω ∈ {ω : Ω | ⊥ < σ ω} from h) _
  · have hσ : σ ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := not_bot_lt_iff.1 h
    simp only [stoppedProcess]
    rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω | ⊥ < σ ω} from h), hσ,
      min_eq_right (WithTop.coe_le_coe.2 zero_le), coe_untopA, h0]

theorem stronglyAdapted_stoppedProcess_of_zero {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) (h0 : ∀ ω, X 0 ω = 0) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) : StronglyAdapted 𝓕 (stoppedProcess X σ) := by
  rw [← stoppedProcess_indicator_of_zero h0]
  exact hX.stoppedProcess_indicator (fun ω ↦ (hc ω).isCadlag.isRightContinuous) hσ

theorem martingale_stoppedProcess_of_zero [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X 𝓕 P) (hc : ∀ ω, Continuous fun t ↦ X t ω) (h0 : ∀ ω, X 0 ω = 0)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    Martingale (stoppedProcess X σ) 𝓕 P := by
  rw [← stoppedProcess_indicator_of_zero h0]
  exact hX.stoppedProcess_indicator (fun ω ↦ (hc ω).isCadlag.isRightContinuous) hσ

/-- An increasing process stopped at a stopping time is an increasing process. -/
theorem IsIncreasingProcess.stoppedProcess (hA : IsIncreasingProcess 𝓕 A)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    IsIncreasingProcess 𝓕 (MeasureTheory.stoppedProcess A σ) where
  adapted := stronglyAdapted_stoppedProcess_of_zero hA.adapted hA.continuous hA.zero hσ
  continuous ω := continuous_stoppedProcess hA.continuous σ ω
  zero ω := by simp only [MeasureTheory.stoppedProcess, untopA_min_zero, hA.zero]
  mono ω _ _ hst := hA.mono ω <|
    WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
      (min_le_min_right _ (WithTop.coe_le_coe.2 hst))

/-- An increasing process indistinguishable from a bracket is a bracket. -/
theorem IsBracket.congr_ae {A' : ℝ≥0 → Ω → ℝ} (hA : IsBracket 𝓕 P M A)
    (hA' : IsIncreasingProcess 𝓕 A') (hM : StronglyAdapted 𝓕 M)
    (h : ∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω) : IsBracket 𝓕 P M A' := by
  refine ⟨hA', fun t ↦ ((hM t).pow 2).sub (hA'.adapted t), fun s t hst ↦ ?_⟩
  have e (u : ℝ≥0) : (fun ω ↦ M u ω ^ 2 - A' u ω) =ᵐ[P] fun ω ↦ M u ω ^ 2 - A u ω :=
    h.mono fun ω hω ↦ by simp only [hω u]
  exact (condExp_congr_ae (e t)).trans ((hA.martingale.condExp_ae_eq hst).trans (e s).symm)

/-- **Stopping a martingale stops its bracket.** -/
theorem IsBracket.stoppedProcess [IsFiniteMeasure P] (hA : IsBracket 𝓕 P M A)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    IsBracket 𝓕 P (MeasureTheory.stoppedProcess M σ) (MeasureTheory.stoppedProcess A σ) :=
  ⟨hA.toIsIncreasingProcess.stoppedProcess hσ,
    martingale_stoppedProcess_of_zero hA.martingale
      (fun ω ↦ ((hc ω).pow 2).sub (hA.continuous ω)) (fun ω ↦ by simp [h0, hA.zero]) hσ⟩

/-! ### Gluing -/

/-- **Gluing.** Let `σₙ` be stopping times increasing to `∞` and `Xₙ` continuous adapted
processes with `Xₙ₊₁` stopped at `σₙ` equal to `Xₙ`. Then there is a continuous adapted `Y` with
`Y` stopped at `σₙ` equal to `Xₙ`. Each path of `Y` is `0` or, on every `[0, s]`, a path of one
of the `Xₙ`. -/
theorem exists_glue [𝓕.IsComplete P] {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : IsLocalizingSequence 𝓕 σ P) {X : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ n, StronglyAdapted 𝓕 (X n)) (hc : ∀ n ω, Continuous fun t ↦ X n t ω)
    (hcons : ∀ n, ∀ᵐ ω ∂P, ∀ t, stoppedProcess (X (n + 1)) (σ n) t ω = X n t ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      (∀ ω, (∀ t, Y t ω = 0) ∨ ∀ s, ∃ n, ∀ t ≤ s, Y t ω = X n t ω) ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ t, stoppedProcess Y (σ n) t ω = X n t ω := by
  have hgood : ∀ᵐ ω ∂P, (∀ n t, stoppedProcess (X (n + 1)) (σ n) t ω = X n t ω) ∧
      Monotone (σ · ω) ∧ Tendsto (σ · ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.2 hcons, hσ.mono, hσ.tendsto_top] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨G, hGae, hG, hGnull⟩ : ∃ G : Set Ω, (∀ᵐ ω ∂P, ω ∈ G) ∧
      (∀ ω ∈ G, (∀ n t, stoppedProcess (X (n + 1)) (σ n) t ω = X n t ω) ∧
        Monotone (σ · ω) ∧ Tendsto (σ · ω) atTop (𝓝 ⊤)) ∧ P Gᶜ = 0 := by
    obtain ⟨F, hF, -, hF0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
    have hae : ∀ᵐ ω ∂P, ω ∈ Fᶜ := by
      rw [ae_iff]
      simpa only [mem_compl_iff, not_not, Set.ofPred_mem_eq] using hF0
    exact ⟨Fᶜ, hae, fun ω hω ↦ by_contra fun h ↦ hω (hF h), by rwa [compl_compl]⟩
  have hG0 (t : ℝ≥0) : MeasurableSet[𝓕 t] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) hGnull t).of_compl
  -- below `σ n` all the later processes agree with `X n`
  have hstab {ω : Ω} (hω : ω ∈ G) {n m : ℕ} (hnm : n ≤ m) {t : ℝ≥0} (ht : ↑t ≤ σ n ω) :
      X m t ω = X n t ω := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      rw [← ih, ← (hG ω hω).1 m t, stoppedProcess_eq_of_le (ht.trans ((hG ω hω).2.1 hnm))]
  have hlarge {ω : Ω} (hω : ω ∈ G) (s : ℝ≥0) : ∃ n : ℕ, (s : WithTop ℝ≥0) ≤ σ n ω := by
    obtain ⟨n, hn⟩ := ((hG ω hω).2.2.eventually
      (eventually_gt_nhds (WithTop.coe_lt_top s))).exists
    exact ⟨n, hn.le⟩
  set Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop fun n ↦ G.indicator (X n t) ω with hY
  have hYon {ω : Ω} (hω : ω ∈ G) {n : ℕ} {t : ℝ≥0} (ht : ↑t ≤ σ n ω) : Y t ω = X n t ω := by
    refine (tendsto_const_nhds.congr' ?_).limUnder_eq
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [indicator_of_mem hω, hstab hω hm ht]
  have hYoff {ω : Ω} (hω : ω ∉ G) (t : ℝ≥0) : Y t ω = 0 := by
    refine Tendsto.limUnder_eq ?_
    simpa only [indicator_of_notMem hω] using tendsto_const_nhds
  have hYlim (t : ℝ≥0) (ω : Ω) : Tendsto (fun n ↦ G.indicator (X n t) ω) atTop (𝓝 (Y t ω)) := by
    by_cases hω : ω ∈ G
    · obtain ⟨n, hn⟩ := hlarge hω t
      rw [hYon hω hn]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [indicator_of_mem hω, hstab hω hm hn]
    · rw [hYoff hω]
      simpa only [indicator_of_notMem hω] using tendsto_const_nhds
  have hYpath (ω : Ω) : (∀ t, Y t ω = 0) ∨ ∀ s, ∃ n, ∀ t ≤ s, Y t ω = X n t ω := by
    by_cases hω : ω ∈ G
    · refine .inr fun s ↦ ?_
      obtain ⟨n, hn⟩ := hlarge hω s
      exact ⟨n, fun t ht ↦ hYon hω ((WithTop.coe_le_coe.2 ht).trans hn)⟩
    · exact .inl (hYoff hω)
  refine ⟨Y, fun t ↦ ?_, fun ω ↦ ?_, hYpath, fun n ↦ ?_⟩
  · exact stronglyMeasurable_of_tendsto atTop (fun n ↦ (hX n t).indicator (hG0 t))
      (tendsto_pi_nhds.2 (hYlim t))
  · rcases hYpath ω with h | h
    · simpa only [h] using continuous_const
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    obtain ⟨n, hn⟩ := h (s + 1)
    refine (hc n ω).continuousAt.congr ?_
    filter_upwards [eventually_lt_nhds (lt_add_one s)] with t ht using (hn t ht.le).symm
  · filter_upwards [hGae] with ω hω t
    set u := (min (t : WithTop ℝ≥0) (σ n ω)).untopA with hu
    have huc : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ n ω) := coe_untopA_min _ _
    have h1 : Y u ω = X n u ω := hYon hω (huc.trans_le (min_le_right _ _))
    change Y u ω = X n t ω
    rw [h1, ← (hG ω hω).1 n u, ← (hG ω hω).1 n t]
    simp only [stoppedProcess]
    rw [← hu, huc, min_assoc, min_self]

/-! ### The bracket of a local martingale -/

/-- `A` is a **bracket** of the local martingale `M`: an increasing process for which `M² − A` is a
local martingale. -/
structure IsLocalBracket (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M A : ℝ≥0 → Ω → ℝ) : Prop
    extends IsIncreasingProcess 𝓕 A where
  localMartingale : IsLocalMartingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝓕 P

theorem IsBracket.isLocalBracket (hA : IsBracket 𝓕 P M A)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) : IsLocalBracket 𝓕 P M A :=
  ⟨hA.toIsIncreasingProcess, Locally.of_prop
    ⟨hA.martingale, fun ω ↦ (((hc ω).pow 2).sub (hA.continuous ω)).isCadlag⟩⟩

/-- **A continuous local martingale has at most one bracket.** -/
theorem IsLocalBracket.ae_eq [IsProbabilityMeasure P] {A' : ℝ≥0 → Ω → ℝ}
    (hA : IsLocalBracket 𝓕 P M A) (hA' : IsLocalBracket 𝓕 P M A') :
    ∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω := by
  have h := isLocalMartingale_sub hA.localMartingale hA'.localMartingale
  have e : (fun t ω ↦ M t ω ^ 2 - A t ω - (M t ω ^ 2 - A' t ω))
      = fun t ω ↦ A' t ω - A t ω := by
    funext t ω
    ring
  rw [e] at h
  have h0 := ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation h
    (fun t ↦ (hA'.adapted t).sub (hA.adapted t))
    (fun ω ↦ (hA'.continuous ω).sub (hA.continuous ω))
    (fun ω ↦ locallyBoundedVariationOn_sub ((hA'.mono ω).monotoneOn univ).locallyBoundedVariationOn
      ((hA.mono ω).monotoneOn univ).locallyBoundedVariationOn)
    fun ω ↦ by simp [hA.zero, hA'.zero]
  exact h0.mono fun ω hω t ↦ (sub_eq_zero.1 (hω t)).symm

/-- The stopped process of a continuous local martingale at an exit time is a bounded
martingale. -/
theorem martingale_stoppedProcess_exitTime [IsProbabilityMeasure P]
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) (n : ℕ) :
    Martingale (stoppedProcess M (exitTime M (n + 1))) 𝓕 P :=
  martingale_stoppedProcess_of_locally_bounded hM had hc
    (isStoppingTime_exitTime_of_measurable (fun t ↦ (had t).measurable) hc (n + 1))
    (bot_lt_exitTime_succ hc h0 n)
    fun _ ↦ ⟨(n + 1 : ℕ), fun t _ ω ↦ abs_stoppedProcess_exitTime_le hc h0 n t ω⟩

/-- **A continuous local martingale has a bracket**, which up to the `n`-th exit time is the
bracket of the bounded martingale stopped there. -/
theorem exists_isLocalBracket [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) :
    ∃ A, IsLocalBracket 𝓕 P M A ∧ ∀ n, IsBracket 𝓕 P (stoppedProcess M (exitTime M (n + 1)))
      (stoppedProcess A (exitTime M (n + 1))) := by
  set σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ exitTime M (n + 1) with hσdef
  have hσ : IsLocalizingSequence 𝓕 σ P :=
    isLocalizingSequence_exitTime_succ (fun t ↦ (had t).measurable) hc
  set N : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ stoppedProcess M (σ n) with hN
  have hNm (n : ℕ) : Martingale (N n) 𝓕 P := martingale_stoppedProcess_exitTime hM had hc h0 n
  have hNc (n : ℕ) (ω : Ω) : Continuous fun t ↦ N n t ω := continuous_stoppedProcess hc _ ω
  have hN0 (n : ℕ) (ω : Ω) : N n 0 ω = 0 := by
    simp only [hN, stoppedProcess, untopA_min_zero, h0]
  -- the bracket of each stopped martingale
  have hex (n : ℕ) : ∃ B, IsBracket 𝓕 P (N n) B := by
    set τ : Ω → WithTop ℝ≥0 := σ n
    -- the bracket on each horizon, glued through uniqueness
    have hT (T : ℕ) : ∃ B, IsBracket 𝓕 P (fun t ω ↦ N n (min t T) ω) B := by
      obtain ⟨B, hB, -, -⟩ := exists_isBracket (hNm n) (K := (n + 1 : ℕ))
        (abs_stoppedProcess_exitTime_le hc h0 n)
        (hNc n) (hN0 n) T
      exact ⟨B, hB⟩
    choose B hB using hT
    have hcons (T : ℕ) : ∀ᵐ ω ∂P, ∀ t,
        stoppedProcess (B (T + 1)) (fun _ ↦ ((T : ℝ≥0) : WithTop ℝ≥0)) t ω = B T t ω := by
      have hst := (hB (T + 1)).stoppedProcess (σ := fun _ ↦ ((T : ℝ≥0) : WithTop ℝ≥0))
        (fun ω ↦ (hNc n ω).comp (continuous_id.min continuous_const))
        (fun ω ↦ by simp only [zero_le, inf_of_le_left, hN0])
        (isStoppingTime_const 𝓕 _)
      have e : stoppedProcess (fun t ω ↦ N n (min t ((T + 1 : ℕ) : ℝ≥0)) ω)
          (fun _ ↦ ((T : ℝ≥0) : WithTop ℝ≥0)) = fun t ω ↦ N n (min t T) ω := by
        funext t ω
        simp only [stoppedProcess, ← WithTop.coe_min, coe_untopA]
        rw [min_eq_left ((min_le_right _ _).trans (Nat.cast_le.2 T.le_succ))]
      rw [e] at hst
      have hcT (ω : Ω) : Continuous fun t ↦ N n (min t T) ω :=
        (hNc n ω).comp (continuous_id.min continuous_const)
      exact (hst.isLocalBracket hcT).ae_eq ((hB T).isLocalBracket hcT)
    have hloc : IsLocalizingSequence 𝓕 (fun (T : ℕ) (_ : Ω) ↦ ((T : ℝ≥0) : WithTop ℝ≥0)) P :=
      { isStoppingTime := fun T ↦ isStoppingTime_const 𝓕 _
        mono := .of_forall fun _ a b h ↦ WithTop.coe_le_coe.2 (Nat.cast_le.2 h)
        tendsto_top := .of_forall fun _ ↦
          WithTop.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop }
    obtain ⟨Y, hYad, hYc, hYpath, hYstop⟩ := exists_glue hloc (X := B)
      (fun T ↦ (hB T).adapted) (fun T ↦ (hB T).continuous) hcons
    have hY0 (ω : Ω) : Y 0 ω = 0 := by
      rcases hYpath ω with h | h
      · exact h 0
      · obtain ⟨T, hT⟩ := h 0
        rw [hT 0 le_rfl, (hB T).zero]
    refine ⟨Y, ⟨⟨hYad, hYc, hY0, fun ω s t hst ↦ ?_⟩, ?_⟩⟩
    · rcases hYpath ω with h | h
      · simp only [h]
        exact le_rfl
      · obtain ⟨T, hT⟩ := h t
        change Y s ω ≤ Y t ω
        rw [hT s hst, hT t le_rfl]
        exact (hB T).mono ω hst
    · have hYeq (t : ℝ≥0) : Y t =ᵐ[P] B ⌈t⌉₊ t := by
        filter_upwards [hYstop ⌈t⌉₊] with ω hω
        rw [← hω t]
        exact (stoppedProcess_eq_of_le (u := Y)
          (τ := fun _ ↦ ((⌈t⌉₊ : ℝ≥0) : WithTop ℝ≥0)) (WithTop.coe_le_coe.2 (Nat.le_ceil t))).symm
      have hXm : StronglyAdapted 𝓕 fun t ω ↦ N n t ω ^ 2 - Y t ω :=
        fun t ↦ (((hNm n).stronglyAdapted t).pow 2).sub (hYad t)
      refine ⟨hXm, fun s t hst ↦ ?_⟩
      have h1 := (hB ⌈t⌉₊).martingale.condExp_ae_eq hst
      have hs : s ≤ (⌈t⌉₊ : ℝ≥0) := hst.trans (Nat.le_ceil t)
      have h2 : (fun ω ↦ N n t ω ^ 2 - Y t ω)
          =ᵐ[P] fun ω ↦ N n (min t ⌈t⌉₊) ω ^ 2 - B ⌈t⌉₊ t ω := by
        filter_upwards [hYeq t] with ω hω
        rw [min_eq_left (Nat.le_ceil t), hω]
      have h3 : (fun ω ↦ N n (min s ⌈t⌉₊) ω ^ 2 - B ⌈t⌉₊ s ω)
          =ᵐ[P] fun ω ↦ N n s ω ^ 2 - Y s ω := by
        filter_upwards [hYstop ⌈t⌉₊] with ω hω
        rw [min_eq_left hs, ← hω s, stoppedProcess_eq_of_le (u := Y)
          (τ := fun _ ↦ ((⌈t⌉₊ : ℝ≥0) : WithTop ℝ≥0)) (WithTop.coe_le_coe.2 hs)]
      exact (condExp_congr_ae h2).trans (h1.trans h3)
  choose B hB using hex
  -- consistency of the brackets along the exit times
  have hcons (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, stoppedProcess (B (n + 1)) (σ n) t ω = B n t ω := by
    have hst := (hB (n + 1)).stoppedProcess (hNc _) (hN0 _) (hσ.isStoppingTime n)
    have e : stoppedProcess (N (n + 1)) (σ n) = N n :=
      stoppedProcess_stoppedProcess_of_le_right fun ω ↦ exitTime_mono hc (n + 1).le_succ ω
    rw [e] at hst
    exact (hst.isLocalBracket (hNc n)).ae_eq ((hB n).isLocalBracket (hNc n))
  obtain ⟨A, hAad, hAc, hApath, hAstop⟩ := exists_glue hσ (X := B)
    (fun n ↦ (hB n).adapted) (fun n ↦ (hB n).continuous) hcons
  have hA0 (ω : Ω) : A 0 ω = 0 := by
    rcases hApath ω with h | h
    · exact h 0
    · obtain ⟨n, hn⟩ := h 0
      rw [hn 0 le_rfl, (hB n).zero]
  have hAmono (ω : Ω) : Monotone fun t ↦ A t ω := by
    intro s t hst
    rcases hApath ω with h | h
    · simp only [h]
      exact le_rfl
    · obtain ⟨n, hn⟩ := h t
      change A s ω ≤ A t ω
      rw [hn s hst, hn t le_rfl]
      exact (hB n).mono ω hst
  have hAinc : IsIncreasingProcess 𝓕 A := ⟨hAad, hAc, hA0, hAmono⟩
  have hbr (n : ℕ) : IsBracket 𝓕 P (N n) (stoppedProcess A (σ n)) :=
    (hB n).congr_ae (hAinc.stoppedProcess (hσ.isStoppingTime n)) (hNm n).stronglyAdapted
      ((hAstop n).mono fun _ hω t ↦ (hω t).symm)
  refine ⟨A, ⟨hAinc, ?_⟩, hbr⟩
  refine ⟨σ, hσ, fun n ↦ ?_⟩
  have h0' (ω : Ω) : M 0 ω ^ 2 - A 0 ω = 0 := by simp [h0, hA0]
  rw [stoppedProcess_indicator_of_zero (X := fun t ω ↦ M t ω ^ 2 - A t ω) h0']
  exact ⟨(hbr n).martingale, fun ω ↦
    (((hNc n ω).pow 2).sub (continuous_stoppedProcess hAc _ ω)).isCadlag⟩

/-- Stopping a local bracket at the exit times gives brackets of the stopped martingales. -/
theorem IsLocalBracket.isBracket_exitTime [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) (n : ℕ) :
    IsBracket 𝓕 P (stoppedProcess M (exitTime M (n + 1)))
      (stoppedProcess A (exitTime M (n + 1))) := by
  obtain ⟨A', hA', hbr⟩ := exists_isLocalBracket hM had hc h0
  exact (hbr n).congr_ae (hA.toIsIncreasingProcess.stoppedProcess
      (isStoppingTime_exitTime_of_measurable (fun t ↦ (had t).measurable) hc (n + 1)))
    (martingale_stoppedProcess_exitTime hM had hc h0 n).stronglyAdapted
    ((hA'.ae_eq hA).mono fun _ hω _ ↦ hω _)

/-- The uniform distance of two continuous adapted processes is measurable. -/
theorem measurable_iSup_enorm_sub {X Y : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hY : StronglyAdapted 𝓕 Y) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) : Measurable fun ω ↦ ⨆ t, ‖X t ω - Y t ω‖ₑ := by
  have hm (t : ℝ≥0) : Measurable fun ω ↦ ‖X t ω - Y t ω‖ₑ :=
    ((((hX t).mono (𝓕.le t)).measurable).sub (((hY t).mono (𝓕.le t)).measurable)).eNorm
  have h := measurable_iSup_of_rightContinuous (β := ℝ≥0∞) (ι := ℝ≥0)
    (f := fun t ω ↦ ‖X t ω - Y t ω‖ₑ)
    (fun ω ↦ fun _ ↦ (((hXc ω).sub (hYc ω)).eNorm).continuousWithinAt) hm
  have e : (fun ω ↦ ⨆ t, ‖X t ω - Y t ω‖ₑ) = ⨆ t, fun ω ↦ ‖X t ω - Y t ω‖ₑ := by
    funext ω
    rw [iSup_apply]
  rw [e]
  exact h

/-! ### The sums of squared increments -/

/-- For a bounded martingale the dyadic sums of squared increments converge to any bracket,
uniformly on `[0, T]` in `L²`. -/
theorem IsBracket.tendsto_sqSum [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hA : IsBracket 𝓕 P M A) (hM : Martingale M 𝓕 P) {K : ℝ} (hK : ∀ t ω, |M t ω| ≤ K)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) (T : ℝ≥0) :
    ∃ B : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, ∀ t ≤ T, B t ω = A t ω) ∧
      StronglyAdapted 𝓕 B ∧ (∀ ω, Continuous fun t ↦ B t ω) ∧
      Tendsto (fun n ↦ ∫⁻ ω, (⨆ t, ‖sqSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω
        - B t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨B, hB, -, hlim⟩ := exists_isBracket hM hK hc h0 T
  refine ⟨B, ?_, hB.adapted, hB.continuous, hlim⟩
  have hcT (ω : Ω) : Continuous fun t ↦ M (min t T) ω :=
    (hc ω).comp (continuous_id.min continuous_const)
  have hst := hA.stoppedProcess (σ := fun _ ↦ (T : WithTop ℝ≥0)) hc h0
    (isStoppingTime_const 𝓕 _)
  have e (X : ℝ≥0 → Ω → ℝ) : MeasureTheory.stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))
      = fun t ω ↦ X (min t T) ω := by
    funext t ω
    simp only [MeasureTheory.stoppedProcess, ← WithTop.coe_min, coe_untopA]
  rw [e, e] at hst
  filter_upwards [(hB.isLocalBracket hcT).ae_eq (hst.isLocalBracket hcT)] with ω hω t ht
  rw [hω t, min_eq_left ht]

/-- **The sums of squared increments of a continuous local martingale converge to its bracket**,
uniformly on `[0, T]` in probability, along the dyadic grids. -/
theorem IsLocalBracket.tendsto_measure_sqSum [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hA : IsLocalBracket 𝓕 P M A) (hM : IsLocalMartingale M 𝓕 P) (had : StronglyAdapted 𝓕 M)
    (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ t ≤ T,
      ε ≤ |sqSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω - A t ω|}) atTop (𝓝 0) := by
  have hσ := isLocalizingSequence_exitTime_succ (μ := P) (fun t ↦ (had t).measurable) hc
  -- the event of not having exited by `T` exhausts `Ω`
  have hbad := hσ.tendsto_measure_le T
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  have hδ2 : (0 : ℝ≥0∞) < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 hbad _ hδ2).exists
  set X := stoppedProcess M (exitTime M (N + 1)) with hX
  have hXm : Martingale X 𝓕 P := martingale_stoppedProcess_exitTime hM had hc h0 N
  have hXc (ω : Ω) : Continuous fun t ↦ X t ω := continuous_stoppedProcess hc _ ω
  have hX0 (ω : Ω) : X 0 ω = 0 := by simp only [hX, stoppedProcess, untopA_min_zero, h0]
  obtain ⟨B, hBA, hBad, hBc, hlim⟩ := (hA.isBracket_exitTime hM had hc h0 N).tendsto_sqSum hXm
    (abs_stoppedProcess_exitTime_le hc h0 N) hXc hX0 T
  set Z : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ⨆ t, ‖sqSum X (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω - B t ω‖ₑ with hZ
  have hZm (n : ℕ) : Measurable (Z n) := by
    have hS : StronglyAdapted 𝓕 fun t ω ↦
        sqSum X (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω := fun t ↦ by
      have hm (u : ℝ≥0) : Measurable[𝓕 t] (X (min u t)) :=
        ((hXm.stronglyAdapted (min u t)).mono (𝓕.mono (min_le_right u t))).measurable
      have h : Measurable[𝓕 t] fun ω ↦
          sqSum X (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω :=
        Finset.measurable_sum _ fun k _ ↦ ((hm _).sub (hm _)).pow_const 2
      exact h.stronglyMeasurable
    exact measurable_iSup_enorm_sub hS hBad (fun ω ↦ continuous_finsetSum _ fun k _ ↦
      (((hXc ω).comp (continuous_const.min continuous_id)).sub
        ((hXc ω).comp (continuous_const.min continuous_id))).pow 2) hBc
  have hcheb : Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ^ 2 ≤ Z n ω ^ 2}) atTop (𝓝 0) := by
    have hε0 : ENNReal.ofReal ε ^ 2 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hε).ne'
    have h := ENNReal.Tendsto.div_const (b := ENNReal.ofReal ε ^ 2) hlim (.inr hε0)
    rw [ENNReal.zero_div] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ meas_ge_le_lintegral_div ((hZm n).pow_const 2).aemeasurable hε0 (by finiteness)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hcheb _ hδ2] with n hn
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ t ≤ T,
        ε ≤ |sqSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω - A t ω|}
      → ω ∈ {ω | exitTime M (N + 1) ω ≤ T} ∪ {ω | ENNReal.ofReal ε ^ 2 ≤ Z n ω ^ 2} := by
    filter_upwards [hBA] with ω hω
    rintro ⟨t, ht, hle⟩
    refine (le_or_gt (exitTime M (N + 1) ω) T).imp id fun hgt ↦ ?_
    have hstop (u : ℝ≥0) (hu : u ≤ T) (Y : ℝ≥0 → Ω → ℝ) :
        stoppedProcess Y (exitTime M (N + 1)) u ω = Y u ω :=
      stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hu).trans hgt.le)
    have hsq : sqSum X (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω
        = sqSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hX, hstop _ ((min_le_right _ _).trans ht), hstop _ ((min_le_right _ _).trans ht)]
    change ENNReal.ofReal ε ^ 2 ≤ Z n ω ^ 2
    refine pow_le_pow_left' (le_trans ?_ (le_iSup _ t)) 2
    rw [hsq, hω t ht, hstop t ht, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hle
  calc P _ ≤ P ({ω | exitTime M (N + 1) ω ≤ T} ∪ {ω | ENNReal.ofReal ε ^ 2 ≤ Z n ω ^ 2}) :=
        measure_mono_ae hsub
    _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hN hn)
    _ = δ := ENNReal.add_halves δ

/-! ### Two processes stopped at different times -/

/-- What is known at `s` and happens while `s < ρ` is known at `min ρ t`. -/
theorem measurableSet_inter_lt_min {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) {s t : ℝ≥0}
    (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[𝓕 s] F) :
    MeasurableSet[(hρ.min_const t).measurableSpace] (F ∩ {ω | (s : WithTop ℝ≥0) < ρ ω}) := by
  have hlt : MeasurableSet[𝓕 s] {ω | (s : WithTop ℝ≥0) < ρ ω} := by
    have h := (hρ s).compl
    have e : {ω | ρ ω ≤ (s : WithTop ℝ≥0)}ᶜ = {ω | (s : WithTop ℝ≥0) < ρ ω} := by
      ext ω
      exact not_le (a := ρ ω) (b := (s : WithTop ℝ≥0))
    rwa [e] at h
  rw [hρ.measurableSet_min_const_iff]
  refine ⟨(hρ.measurableSet _).2 ⟨?_, fun u ↦ ?_⟩, 𝓕.mono hst _ (hF.inter hlt)⟩
  · exact le_iSup 𝓕 s _ (hF.inter hlt)
  rcases le_or_gt u s with hu | hu
  · have e : F ∩ {ω | (s : WithTop ℝ≥0) < ρ ω} ∩ {ω | ρ ω ≤ (u : WithTop ℝ≥0)} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      exact (hω.1.2.trans_le hω.2).not_ge (WithTop.coe_le_coe.2 hu)
    rw [e]
    exact @MeasurableSet.empty _ (𝓕 u)
  · exact (𝓕.mono hu.le _ (hF.inter hlt)).inter (hρ u)

/-- **The product of a stopped bounded process with what comes after the stop is a martingale.** -/
theorem martingale_stopped_mul_sub_stopped [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hY : Martingale Y 𝓕 P)
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) {C : ℝ}
    (hC : ∀ t ω, ‖stoppedProcess X ρ t ω‖ ≤ C) :
    Martingale (fun t ω ↦ stoppedProcess X ρ t ω * (Y t ω - stoppedProcess Y ρ t ω)) 𝓕 P := by
  have hR {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous fun t ↦ Z t ω) (ω : Ω) :
      IsRightContinuous fun t ↦ Z t ω := (hZ ω).isCadlag.isRightContinuous
  have hst (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
      stoppedProcess Z ρ t = stoppedValue Z fun ω ↦ min (ρ ω) t := by
    funext ω
    rw [stoppedProcess, stoppedValue, min_comm]
  -- the weight and the stopped process at `t` are known at `min ρ t`
  have hmeas {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
      (t : ℝ≥0) : StronglyMeasurable[(hρ.min_const t).measurableSpace] (stoppedProcess Z ρ t) := by
    have h := stronglyMeasurable_stoppedValue
      (hZ.isStronglyProgressive_of_rightContinuous (hR hZc)) (hR hZc) (hρ.min_const t)
    rwa [← hst] at h
  have hYρ (t : ℝ≥0) :
      stoppedProcess Y ρ t =ᵐ[P] P[Y t | (hρ.min_const t).measurableSpace] := by
    have h := hY.stoppedValue_ae_eq_condExp_of_le_const' (hR hYc) (hρ.min_const t)
      (n := t) fun ω ↦ min_le_right _ _
    rwa [← hst] at h
  have hle (t : ℝ≥0) : (hρ.min_const t).measurableSpace ≤ 𝓕 t := fun A hA ↦
    ((hρ.measurableSet_min_const_iff A).1 hA).2
  have key (t : ℝ≥0) := integral_mul_sub_condExp_eq_zero ((hle t).trans (𝓕.le t))
    (hmeas hX hXc t) (hC t) (hY.integrable t) (hYρ t)
  refine martingale_iff_setIntegral_eq.2 ⟨fun t ↦ ((hmeas hX hXc t).mono (hle t)).mul
    ((hY.stronglyAdapted t).sub ((hmeas hY.stronglyAdapted hYc t).mono (hle t))),
    fun t ↦ (key t).1, fun s t hst F hF ↦ ?_⟩
  -- split `F` by whether the stop has happened at `s`
  set G₁ := (F ∩ {ω | ρ ω ≤ (s : WithTop ℝ≥0)}).indicator (stoppedProcess X ρ s) with hG₁
  set G₂ := (F ∩ {ω | (s : WithTop ℝ≥0) < ρ ω}).indicator (stoppedProcess X ρ t) with hG₂
  have h1 := integral_mul_sub_condExp_eq_zero (μ := P) (𝓕.le s) (G := G₁) (C := C)
    (((hmeas hX hXc s).mono (hle s)).indicator (hF.inter (hρ s)))
    (fun ω ↦ (norm_indicator_le_norm_self _ _).trans (hC s ω)) (hY.integrable t)
    (hY.condExp_ae_eq hst).symm
  have h2 := integral_mul_sub_condExp_eq_zero (μ := P) ((hle t).trans (𝓕.le t)) (G := G₂)
    (C := C) ((hmeas hX hXc t).indicator (measurableSet_inter_lt_min hρ hst hF))
    (fun ω ↦ (norm_indicator_le_norm_self _ _).trans (hC t ω)) (hY.integrable t) (hYρ t)
  have hF' := 𝓕.le s _ hF
  have hsum := (integral_add h1.1 h2.1).trans (by rw [h1.2, h2.2, add_zero])
  rw [eq_comm, ← sub_eq_zero, ← integral_sub (key t).1.integrableOn (key s).1.integrableOn,
    ← integral_indicator hF', ← hsum]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  beta_reduce
  by_cases hω : ω ∈ F
  · rw [indicator_of_mem hω]
    rcases le_or_gt (ρ ω) s with hs | hs
    · have ht : ρ ω ≤ (t : WithTop ℝ≥0) := hs.trans (WithTop.coe_le_coe.2 hst)
      have e (Z : ℝ≥0 → Ω → ℝ) : stoppedProcess Z ρ t ω = stoppedProcess Z ρ s ω := by
        rw [stoppedProcess_eq_of_ge hs, stoppedProcess_eq_of_ge ht]
      have e1 : G₁ ω = stoppedProcess X ρ s ω := by
        rw [hG₁, indicator_of_mem]
        exact ⟨hω, hs⟩
      have e2 : G₂ ω = 0 := by
        rw [hG₂, indicator_of_notMem]
        exact fun h ↦ h.2.not_ge hs
      rw [e1, e2, e X, e Y]
      ring
    · have e1 : G₁ ω = 0 := by
        rw [hG₁, indicator_of_notMem]
        exact fun h ↦ hs.not_ge h.2
      have e2 : G₂ ω = stoppedProcess X ρ t ω := by
        rw [hG₂, indicator_of_mem]
        exact ⟨hω, hs⟩
      rw [e1, e2, stoppedProcess_eq_of_le (u := Y) (i := s) hs.le]
      ring
  · have e1 : G₁ ω = 0 := by
      rw [hG₁, indicator_of_notMem]
      exact fun h ↦ hω h.1
    have e2 : G₂ ω = 0 := by
      rw [hG₂, indicator_of_notMem]
      exact fun h ↦ hω h.1
    rw [indicator_of_notMem hω, e1, e2]
    ring

/-- **The bracket of two processes stopped at different times.** If `X Y - A` is a local
martingale, then `X^τ Y^τ' - A^(min τ τ')` is a martingale, when `X^τ` and `Y^τ'` are bounded
martingales and `A` is bounded before `min τ τ'`. -/
theorem martingale_mul_stopped_sub [IsProbabilityMeasure P] {X Y A : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hA : StronglyAdapted 𝓕 A) (hAc : ∀ ω, Continuous fun t ↦ A t ω)
    (hloc : IsLocalMartingale (fun t ω ↦ X t ω * Y t ω - A t ω) 𝓕 P)
    {τ τ' : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hτ' : IsStoppingTime 𝓕 τ')
    (hpos : ∀ ω, ⊥ < τ ω) (hpos' : ∀ ω, ⊥ < τ' ω)
    (hXτ : Martingale (stoppedProcess X τ) 𝓕 P) (hYτ : Martingale (stoppedProcess Y τ') 𝓕 P)
    {C : ℝ} (hCX : ∀ t ω, ‖stoppedProcess X τ t ω‖ ≤ C)
    (hCY : ∀ t ω, ‖stoppedProcess Y τ' t ω‖ ≤ C)
    (hCA : ∀ t ω, ‖stoppedProcess A (fun ω ↦ min (τ ω) (τ' ω)) t ω‖ ≤ C) :
    Martingale (fun t ω ↦ stoppedProcess X τ t ω * stoppedProcess Y τ' t ω
      - stoppedProcess A (fun ω ↦ min (τ ω) (τ' ω)) t ω) 𝓕 P := by
  set ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (τ' ω) with hρdef
  have hρ : IsStoppingTime 𝓕 ρ := hτ.min hτ'
  have eX : stoppedProcess (stoppedProcess X τ) ρ = stoppedProcess X ρ :=
    stoppedProcess_stoppedProcess_of_le_right fun ω ↦ min_le_left _ _
  have eY : stoppedProcess (stoppedProcess Y τ') ρ = stoppedProcess Y ρ :=
    stoppedProcess_stoppedProcess_of_le_right fun ω ↦ min_le_right _ _
  have hbd {Z : ℝ≥0 → Ω → ℝ} (h : ∀ t ω, ‖Z t ω‖ ≤ C) (t : ℝ≥0) (ω : Ω) :
      ‖stoppedProcess Z ρ t ω‖ ≤ C := h _ _
  -- the common part
  have m0 : Martingale (stoppedProcess (fun t ω ↦ X t ω * Y t ω - A t ω) ρ) 𝓕 P := by
    refine martingale_stoppedProcess_of_locally_bounded hloc
      (fun t ↦ ((hX t).mul (hY t)).sub (hA t)) (fun ω ↦ ((hXc ω).mul (hYc ω)).sub (hAc ω)) hρ
      (fun ω ↦ lt_min (hpos ω) (hpos' ω)) fun T ↦ ⟨C * C + C, fun t _ ω ↦ ?_⟩
    have h1 := hbd hCX t ω
    have h2 := hbd hCY t ω
    rw [eX] at h1
    rw [eY] at h2
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hCA t ω))
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have m1 := martingale_stopped_mul_sub_stopped hXτ.stronglyAdapted
    (fun ω ↦ continuous_stoppedProcess hXc τ ω) hYτ
    (fun ω ↦ continuous_stoppedProcess hYc τ' ω) hρ (hbd hCX)
  have m2 := martingale_stopped_mul_sub_stopped hYτ.stronglyAdapted
    (fun ω ↦ continuous_stoppedProcess hYc τ' ω) hXτ
    (fun ω ↦ continuous_stoppedProcess hXc τ ω) hρ (hbd hCY)
  rw [eX, eY] at m1 m2
  convert (m0.add m1).add m2 using 1
  funext t ω
  -- after `min τ τ'` one of the two stopped factors is constant
  have h : (stoppedProcess X τ t ω - stoppedProcess X ρ t ω)
      * (stoppedProcess Y τ' t ω - stoppedProcess Y ρ t ω) = 0 := by
    rcases le_total (τ ω) (τ' ω) with h | h <;> simp [stoppedProcess, hρdef, h]
  have e0 : stoppedProcess (fun t ω ↦ X t ω * Y t ω - A t ω) ρ t ω
      = stoppedProcess X ρ t ω * stoppedProcess Y ρ t ω - stoppedProcess A ρ t ω := rfl
  simp only [Pi.add_apply, e0]
  linear_combination h

end MathFinLib
