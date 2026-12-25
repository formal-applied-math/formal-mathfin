/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.ElementaryIncrements
public import MathFinLib.Probability.Martingales.Approximable
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Probability.Martingales.ContinuousExit
public import BrownianMotion.StochasticIntegral.LocalMartingale
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A common local martingale law for locally bounded prices

The coordinates may have different localizing sequences. Each stopped price is assumed
bounded on every deterministic bounded interval. For right-continuous adapted paths on a
second-countable time axis, no free lunch for the stopped increments is
both necessary and sufficient. In particular the test is independent of which admissible
localizing sequences are used. Positions are finite linear combinations of the indicated
trades. For continuous paths the stops can be chosen canonically at first exits from
balls of integer radius. The closure is taken for the pairing of `L∞` with `L¹`.

The same test shows that a continuous process on `[0, ∞)` is a local martingale if and only if it is
one when frozen at each time `n`, and that a continuous local martingale is one for every smaller
filtration to which it is adapted.

## Main definitions

* `stoppedFamily` indexes a stopped asset by the asset and the localising level.
* `exitFamily` uses the first exits from balls of integer radius.

## Main results

* `locally_martingale_iff_martingale_stoppedFamily` tests local martingales on a specified
  bounded family of stopped processes.
* `isLocalMartingale_iff_martingale_exitFamily` gives the test on continuous paths.
* `exists_equivalent_local_martingale_iff_continuous_weakStarClosure` uses the first exits
  from balls of integer radius to construct such a family for continuous prices.
* `MathFinLib.isLocalMartingale_iff_forall_min`, `MathFinLib.isLocalMartingale_smaller_filtration`:
  continuous local martingales from finite horizons, and on smaller filtrations.

## References

* [D. M. Kreps, *Arbitrage and equilibrium in economies with infinitely many
  commodities*][Kreps1981]
* [W. Schachermayer, *Introduction to the Mathematics of Financial Markets*][Schachermayer2000],
  Section 4

## Tags

localisation, stopping time, martingale law, MSC 60G44, JEL G13
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- For càdlàg paths the path condition in BrownianMotion's `IsLocalMartingale`
automatically holds along every localizing sequence. -/
theorem isLocalMartingale_iff_locally_martingale {ι Ω E : Type*}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ι m} {X : ι → Ω → E} (hc : ∀ ω, IsCadlag (X · ω)) :
    IsLocalMartingale X 𝓕 P ↔ Locally (fun Y ↦ Martingale Y 𝓕 P) 𝓕 X P := by
  refine ⟨Locally.mono (fun _ h ↦ h.1), ?_⟩
  rintro ⟨σ, hσ, hm⟩
  exact ⟨σ, hσ, fun n ↦ ⟨hm n, isStable_isCadlag X hc _ (hσ.isStoppingTime n)⟩⟩

variable {Ω J ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι]
    {𝓕 : Filtration ι m} {τ : J → ℕ → Ω → WithTop ι} {S : J → ι → Ω → ℝ}

/-- Stopped coordinates indexed by the asset and the localizing level. The indicator
is the one in `Locally`, excluding paths already stopped at the initial date. -/
noncomputable def stoppedFamily (S : J → ι → Ω → ℝ)
    (τ : J → ℕ → Ω → WithTop ι) (k : J × ℕ) : ι → Ω → ℝ :=
  stoppedProcess (fun u ↦ {ω | ⊥ < τ k.1 k.2 ω}.indicator (S k.1 u)) (τ k.1 k.2)

omit [IsProbabilityMeasure P] in
/-- Strong adaptation of every stopped coordinate. -/
theorem stronglyAdapted_stoppedFamily
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, IsRightContinuous (S j · ω))
    (hτ : ∀ j, IsLocalizingSequence 𝓕 (τ j) P) (k : J × ℕ) :
    StronglyAdapted 𝓕 (stoppedFamily S τ k) := by
  have h := (hτ k.1).isStoppingTime k.2
  exact (ha k.1).stoppedProcess_indicator (hc k.1) h

/-- Right continuity and the martingale property are stable under stopping with the
time-zero indicator. The discrete approximation is supplied locally. -/
theorem isStable_rightContinuous_martingale (𝓕 : Filtration ι m) (P : Measure Ω)
    [IsFiniteMeasure P] : IsStable 𝓕 (fun Y : ι → Ω → ℝ ↦
      Martingale Y 𝓕 P ∧ ∀ ω, IsRightContinuous (Y · ω)) := by
  let _ := approximableOfSecondCountable 𝓕 P
  rintro X ⟨hm, hc⟩ τ hτ
  exact ⟨hm.stoppedProcess_indicator hc hτ,
    fun ω ↦ (rightContinuous_indicator hc _ ω).stoppedProcess τ⟩

omit [IsProbabilityMeasure P] in
/-- A local martingale law makes the supplied bounded stopped coordinates
martingales even if it was originally witnessed by different stopping times.
Conversely the stopped coordinates provide the localizing sequence. -/
theorem locally_martingale_iff_martingale_stoppedFamily
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, IsRightContinuous (S j · ω))
    (hτ : ∀ j, IsLocalizingSequence 𝓕 (τ j) P)
    (hb : ∀ j n t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t,
      ‖stoppedProcess (fun u ↦ {ω | ⊥ < τ j n ω}.indicator (S j u)) (τ j n) s ω‖ ≤ C) :
    (∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) ↔
      ∀ k, Martingale (stoppedFamily S τ k) 𝓕 Q := by
  let Z := stoppedFamily S τ
  have hz := stronglyAdapted_stoppedFamily ha hc hτ
  constructor
  · intro hm k
    have hloc : Locally (fun Y ↦ Martingale Y 𝓕 Q ∧
        ∀ ω, IsRightContinuous (Y · ω)) 𝓕 (S k.1) Q := by
      obtain ⟨σ, hσ, hM⟩ := hm k.1
      exact ⟨σ, hσ, fun n ↦ ⟨hM n, fun ω ↦
        (rightContinuous_indicator (hc k.1) _ ω).stoppedProcess (σ n)⟩⟩
    have hl : Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (Z k) Q :=
      ((isStable_rightContinuous_martingale 𝓕 Q).locally _ hloc _
        ((hτ k.1).isStoppingTime k.2)).of_and.left
    refine hl.martingale_of_dominated (hz k) (fun t ↦ ?_)
    obtain ⟨C, hC⟩ := hb k.1 k.2 t
    exact ⟨fun _ ↦ C, integrable_const _, hQP.ae_le hC⟩
  · intro hm j
    refine ⟨τ j, ?_, fun n ↦ hm (j, n)⟩
    exact { isStoppingTime := (hτ j).isStoppingTime
            tendsto_top := hQP.ae_le (hτ j).tendsto_top
            mono := hQP.ae_le (hτ j).mono }

/-- **Locally bounded first FTAP with a weak-star closure.** Some equivalent law makes
every coordinate a local martingale exactly when the stopped family has no free lunch.
The forward implication allows the law to come with completely different stops. -/
theorem exists_equivalent_local_martingale_iff_stopped_weakStarClosure
    (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, IsRightContinuous (S j · ω))
    (hτ : ∀ j, IsLocalizingSequence 𝓕 (τ j) P)
    (hb : ∀ j n t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t,
      ‖stoppedProcess (fun u ↦ {ω | ⊥ < τ j n ω}.indicator (S j u)) (τ j n) s ω‖ ≤ C) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Locally (fun Y ↦ Martingale Y 𝓕 Q) 𝓕 (S j) Q) ↔
    let Z := stoppedFamily S τ
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓕.elementaryIncrements Z P), x ≤ g} → f = 0 := by
  let Z := stoppedFamily S τ
  have hz := stronglyAdapted_stoppedFamily ha hc hτ
  have hZ (k : J × ℕ) (t) : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖Z k t ω‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb k.1 k.2 t
    exact ⟨C, hC.mono fun _ hω ↦ hω t le_rfl⟩
  refine Iff.trans ?_ (exists_equivalent_martingale_iff_weakStarClosure hz hZ)
  refine exists_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun hQP ↦ ?_
  exact and_congr_right fun _ ↦ locally_martingale_iff_martingale_stoppedFamily hQP ha hc hτ hb

section Continuous

variable {I : Type*} [ConditionallyCompleteLinearOrderBot I] [TopologicalSpace I]
    [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    {𝓕 : Filtration I m} {S : J → I → Ω → ℝ}

/-- All coordinates localized at their integer absolute levels. -/
noncomputable def exitFamily (S : J → I → Ω → ℝ) : J × ℕ → I → Ω → ℝ :=
  stoppedFamily S (fun j (n : ℕ) ↦ hittingAfter (S j) {x | n ≤ ‖x‖} ⊥)

/-- Canonically stopped assets are adapted, pathwise continuous and bounded
on the whole interval, with a bound for each coordinate. -/
lemma exitFamily_properties (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) :
    (∀ k, StronglyAdapted 𝓕 (exitFamily S k)) ∧
    (∀ k ω, Continuous fun t ↦ exitFamily S k t ω) ∧
    ∀ k, ∃ C : ℝ, ∀ t ω, ‖exitFamily S k t ω‖ ≤ C := by
  let σ (j : J) (n : ℕ) := hittingAfter (S j) {x | n ≤ ‖x‖} ⊥
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, n⟩
    have ht : IsStoppingTime 𝓕 (σ j n) :=
      (ha j).isStoppingTime_hittingAfter_norm (hc j) n ⊥
    exact (ha j).stoppedProcess_indicator (fun ω ↦ (hc j ω).isRightContinuous) ht
  · rintro ⟨j, n⟩ ω
    unfold exitFamily stoppedFamily
    apply Continuous.stoppedProcess
    change Continuous fun t ↦ {ω | ⊥ < σ j n ω}.indicator (S j t) ω
    by_cases h : ω ∈ {ω | ⊥ < σ j n ω}
    · simp only [indicator_of_mem h]
      exact hc j ω
    · simp only [indicator_of_notMem h]
      exact continuous_const
  · rintro ⟨j, n⟩
    exact ⟨n, fun t ω ↦ norm_stoppedIndicator_hittingAfter_le
      (hc j) (Nat.cast_nonneg n) t ω⟩

/-- Common local martingale laws are tested by one canonical family of true
martingales. No bound or integrability of the original prices is needed. -/
theorem isLocalMartingale_iff_martingale_exitFamily {Q : Measure Ω} [IsProbabilityMeasure Q]
    (ha : ∀ j, StronglyAdapted 𝓕 (S j)) (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) :
    (∀ j, IsLocalMartingale (S j) 𝓕 Q) ↔ ∀ k, Martingale (exitFamily S k) 𝓕 Q := by
  refine Iff.trans (forall_congr' fun j ↦ isLocalMartingale_iff_locally_martingale
    (fun ω ↦ (hc j ω).isCadlag)) ?_
  refine locally_martingale_iff_martingale_stoppedFamily (Measure.AbsolutelyContinuous.refl Q)
    (τ := fun j (n : ℕ) ↦ hittingAfter (S j) {x | n ≤ ‖x‖} ⊥) ha
    (fun j ω ↦ (hc j ω).isRightContinuous)
    (fun j ↦ (ha j).isLocalizingSequence_hittingAfter_norm (hc j) ⊥ Q) ?_
  intro j n _
  obtain ⟨C, hC⟩ := (exitFamily_properties ha hc).2.2 (j, n)
  exact ⟨C, ae_of_all Q fun ω t _ ↦ hC t ω⟩

lemma exitFamily_ae_bounded (P : Measure Ω) (ha : ∀ j, StronglyAdapted 𝓕 (S j))
    (hc : ∀ j ω, Continuous (fun t ↦ S j t ω)) (k : J × ℕ) (t) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ‖exitFamily S k t ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := (exitFamily_properties ha hc).2.2 k
  exact ⟨C, ae_of_all P (hC t)⟩

end Continuous

/-- **Continuous-path first FTAP with no free lunch.** Use the elementary gains of
prices stopped at the first time their absolute value reaches each integer level.
The price paths may be unbounded and there is no moment condition under the reference law.
This includes the nonnegative real time axis. -/
theorem exists_equivalent_local_martingale_iff_continuous_weakStarClosure
    {I : Type*} [ConditionallyCompleteLinearOrderBot I] [TopologicalSpace I]
    [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]
    {𝓖 : Filtration I m} {X : J → I → Ω → ℝ}
    (ha : ∀ j, StronglyAdapted 𝓖 (X j)) (hc : ∀ j ω, Continuous (fun t ↦ X j t ω)) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, IsLocalMartingale (X j) 𝓖 Q) ↔
    let Z := exitFamily X
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ Submodule.span ℝ (𝓖.elementaryIncrements Z P), x ≤ g} → f = 0 := by
  refine Iff.trans ?_ (exists_equivalent_martingale_iff_weakStarClosure
    (exitFamily_properties ha hc).1 (exitFamily_ae_bounded P ha hc))
  exact exists_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ isLocalMartingale_iff_martingale_exitFamily ha hc

end ProbabilityTheory

namespace MathFinLib

open ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- **Local martingales and finite horizons.** An adapted process with continuous paths is a local
martingale if and only if it is one when frozen at each time `n`. The filtration need not be
right-continuous. -/
theorem isLocalMartingale_iff_forall_min {M : ℝ≥0 → Ω → ℝ} (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) :
    IsLocalMartingale M 𝓕 P ↔ ∀ n : ℕ, IsLocalMartingale (fun t ω ↦ M (min t n) ω) 𝓕 P := by
  refine ⟨fun h n ↦ isLocalMartingale_min_const h hMc n, fun h ↦ ?_⟩
  refine (isLocalMartingale_iff_martingale_exitFamily (S := fun _ : Unit ↦ M) (fun _ ↦ hMa)
    fun _ ↦ hMc).2 (fun k ↦ ?_) ()
  obtain ⟨hZa, -, hZb⟩ := exitFamily_properties (S := fun _ : Unit ↦ M) (fun _ ↦ hMa) fun _ ↦ hMc
  obtain ⟨C, hC⟩ := hZb k
  refine ⟨hZa k, fun s t hst ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  -- frozen at `n`, the stopped process is a bounded local martingale
  have h1 := (isStable_martingale (𝓕 := 𝓕) (P := P)).locally _ (h n) _
    (hMa.isStoppingTime_hittingAfter_norm hMc k.2 ⊥)
  have h2 : (fun t ↦ exitFamily (fun _ : Unit ↦ M) k (min t n)) = stoppedProcess
      (fun s ↦ {ω | ⊥ < hittingAfter M {x | (k.2 : ℝ) ≤ ‖x‖} ⊥ ω}.indicator fun ω ↦ M (min s n) ω)
      (hittingAfter M {x | (k.2 : ℝ) ≤ ‖x‖} ⊥) := by
    funext t ω
    simp only [exitFamily, stoppedFamily, stoppedProcess, indicator_apply, min_untopA_min]
  rw [← h2] at h1
  simpa only [min_eq_left hn, min_eq_left (hst.trans hn)] using
    (bounded_localMartingale_is_martingale h1 (fun t ↦ (hZa k _).mono (𝓕.mono (min_le_left _ _)))
      fun t ω ↦ hC (min t n) ω).condExp_ae_eq hst

/-- A continuous local martingale is one for every smaller filtration to which it is adapted. -/
theorem isLocalMartingale_smaller_filtration {𝒢 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hle : 𝓕 ≤ 𝒢) (hM : IsLocalMartingale M 𝒢 P) (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) : IsLocalMartingale M 𝓕 P :=
  (isLocalMartingale_iff_martingale_exitFamily (S := fun _ : Unit ↦ M) (fun _ ↦ hMa)
    fun _ ↦ hMc).2 (fun k ↦ martingale_smaller_filtration hle
      ((isLocalMartingale_iff_martingale_exitFamily (fun _ t ↦ (hMa t).mono (hle t))
        fun _ ↦ hMc).1 (fun _ ↦ hM) k)
      ((exitFamily_properties (fun _ ↦ hMa) fun _ ↦ hMc).1 k)) ()

end MathFinLib
