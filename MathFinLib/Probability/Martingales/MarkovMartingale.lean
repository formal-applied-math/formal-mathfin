/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.IndepFreezing
public import MathFinLib.Probability.Laws.ConvexOrder
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Markov martingales and peacocks

A process is **Markov** for a filtration when, for all dates `s ≤ t`, the conditional law of
the value at `t` given the information at `s` depends on the value at `s` alone. The filtration
is an argument: a process can be Markov for its raw filtration and fail to be Markov for the
completed right-continuous one.

A **peacock** is a family of laws increasing in convex order: the marginals a martingale can
have. A martingale **mimics** the family when it has these marginals.

## Main definitions

* `IsMarkovProcess X 𝓕 P`: `E[f(X_t) | 𝓕_s] = E[f(X_t) | X_s]` for bounded measurable `f`.
* `IsMarkovMartingale X 𝓕 P`: a martingale that is a Markov process for the same filtration.
* `IsPeacock μ`: integrable laws, increasing in convex order.

## Main results

* `isMarkovProcess_of_indep_sub`: an adapted process whose increments are independent of the past
  is Markov, for any filtration.
* `isPeacock_of_martingale`: the marginals of a martingale form a peacock.

## References

* [G. Pammer, B. A. Robinson and W. Schachermayer, *A regularized Kellerer theorem in arbitrary
  dimension*][PammerRobinsonSchachermayer2025]

## Tags

Markov process, martingale, peacock, convex order, mimicking, MSC 60G44, MSC 60J25
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathFinLib

variable {T Ω E : Type*} [Preorder T] {mΩ : MeasurableSpace Ω}

/-- **The Markov property for a given filtration**: for `s ≤ t` and every bounded measurable
`f`, `E[f(X_t) | 𝓕_s] = E[f(X_t) | X_s]` almost surely. No completeness or right-continuity of
`𝓕` is assumed. The definition is meant for a finite measure and a measurable process: Mathlib's
conditional expectation of a payoff that is not integrable is zero, and both sides then agree for
no reason. -/
def IsMarkovProcess [MeasurableSpace E] (X : T → Ω → E) (𝓕 : Filtration T mΩ) (P : Measure Ω) :
    Prop :=
  ∀ ⦃s t : T⦄, s ≤ t → ∀ ⦃f : E → ℝ⦄, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
    P[fun ω ↦ f (X t ω) | 𝓕 s] =ᵐ[P]
      P[fun ω ↦ f (X t ω) | MeasurableSpace.comap (X s) inferInstance]

/-- **Independent increments give the Markov property.** If `X` is adapted to `𝓕` and `X_t - X_s`
is independent of `𝓕_s` for `s ≤ t`, then `X` is Markov for `𝓕`: given `𝓕_s` or given `X_s` alone,
the conditional expectation of `f(X_t)` is `∫ f(X_s + y) dν(y)`, with `ν` the law of the increment
(the freezing lemma `condExp_comp_prodMk_of_indep`, used for both σ-algebras). -/
theorem isMarkovProcess_of_indep_sub [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] {X : T → Ω → E} {𝓕 : Filtration T mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hi : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (X t - X s) inferInstance) (𝓕 s) P) :
    IsMarkovProcess X 𝓕 P := by
  intro s t hst f hf ⟨C, hC⟩
  have hXm (u : T) : Measurable (X u) := (hX u).mono (𝓕.le u) le_rfl
  have hs : MeasurableSpace.comap (X s) inferInstance ≤ 𝓕 s := (hX s).comap_le
  have hg : StronglyMeasurable fun p : E × E ↦ f (p.1 + p.2) :=
    (hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  have hf_eq : (fun ω ↦ f (X t ω)) = fun ω ↦ f (X s ω + (X t - X s) ω) := by
    funext ω
    simp
  have hint : Integrable (fun ω ↦ f (X s ω + (X t - X s) ω)) P := by
    rw [← hf_eq]
    exact .of_bound (hf.comp (hXm t)).aestronglyMeasurable C (.of_forall fun ω ↦ hC _)
  have hinc : AEMeasurable (X t - X s) P := ((hXm t).sub (hXm s)).aemeasurable
  rw [hf_eq]
  exact (condExp_comp_prodMk_of_indep (𝓕.le s) (hX s) hinc (hi s t hst) hg hint).trans
    (condExp_comp_prodMk_of_indep (hs.trans (𝓕.le s)) (comap_measurable (X s)) hinc
      (indep_of_indep_of_le_right (hi s t hst) hs) hg hint).symm

/-- **A Markov martingale** for a given filtration. -/
structure IsMarkovMartingale [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (X : T → Ω → E) (𝓕 : Filtration T mΩ) (P : Measure Ω) : Prop where
  /-- The process is a martingale. -/
  martingale : Martingale X 𝓕 P
  /-- The process is Markov for the same filtration. -/
  isMarkovProcess : IsMarkovProcess X 𝓕 P

/-- **A peacock**: laws with a first moment, increasing in convex order. -/
structure IsPeacock [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : T → ProbabilityMeasure E) : Prop where
  /-- Every law has a first moment. -/
  integrable_id (t : T) : Integrable id (μ t : Measure E)
  /-- The laws increase in convex order. -/
  convexOrder ⦃s t : T⦄ (hst : s ≤ t) : ConvexOrder (μ s : Measure E) (μ t : Measure E)

/-- **The marginals of a martingale form a peacock**, by the conditional Jensen inequality.
Kellerer's theorem (`IsPeacock.exists_isMarkovMartingale`) is the converse for weakly continuous
families on `[0, 1]`. -/
theorem isPeacock_of_martingale [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : T → Ω → E} {𝓕 : Filtration T mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Martingale X 𝓕 P) {μ : T → ProbabilityMeasure E}
    (hμ : ∀ t, HasLaw (X t) (μ t) P) : IsPeacock μ where
  integrable_id t := by
    rw [← (hμ t).map_eq, integrable_map_measure aestronglyMeasurable_id (hμ t).aemeasurable]
    exact hX.integrable t
  convexOrder s t hst φ hφ hs ht := by
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    have hc : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
    rw [← (hμ s).map_eq] at hs ⊢
    rw [← (hμ t).map_eq] at ht ⊢
    rw [integrable_map_measure hc.aestronglyMeasurable (hμ s).aemeasurable] at hs
    rw [integrable_map_measure hc.aestronglyMeasurable (hμ t).aemeasurable] at ht
    rw [integral_map (hμ s).aemeasurable hc.aestronglyMeasurable,
      integral_map (hμ t).aemeasurable hc.aestronglyMeasurable]
    calc ∫ ω, φ (X s ω) ∂P ≤ ∫ ω, P[φ ∘ X t | 𝓕 s] ω ∂P := by
          refine integral_mono_ae hs integrable_condExp ?_
          filter_upwards [hX.condExp_ae_eq hst, hφ.map_condExp_le_univ (𝓕.le s)
            hc.lowerSemicontinuous (hX.integrable t) ht] with ω h1 h2
          rwa [Function.comp_apply, h1] at h2
      _ = ∫ ω, φ (X t ω) ∂P := integral_condExp (𝓕.le s)

end MathFinLib
