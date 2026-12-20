/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.MartingaleSetIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated limits of martingales and submartingales

Pass the martingale identity or submartingale inequality to the limit on each
event observable at the earlier date. The integrable envelope may depend on
the date. Adaptedness is required of the chosen version of the limit.

The proof of `Martingale.of_dominated_limits` generalizes Robert Martin's
`martingale_of_bounded_limits` for the American put (commit `e986c383`). His argument
passes the set-integral identity through a uniform bound. Here the bound can be an
integrable random variable and the limit can take values in a Banach space.

## Main results

* `integrable_and_tendsto_setIntegral_of_dominated_convergence` gives integrability
  and convergence of the integrals on every set for one dominated sequence.
* `Martingale.of_dominated_limits` applies to complete real normed spaces.
* `Submartingale.of_dominated_limits` treats real-valued processes under finite measures.

## Tags

dominated convergence, martingale, submartingale, set integral, MSC 60G44, MSC 60G42
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {Ω I E : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}
    [Preorder I] {𝓕 : Filtration I m} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under domination, an almost everywhere limit of measurable functions is
integrable, and the integrals converge on every set. No measurability assumption
on the limit or on the set is needed. -/
theorem integrable_and_tendsto_setIntegral_of_dominated_convergence
    {f : Ω → E} {u : ℕ → Ω → E}
    (hu : ∀ n, AEStronglyMeasurable (u n) Q)
    (hb : ∃ g : Ω → ℝ, Integrable g Q ∧ ∀ n, ∀ᵐ ω ∂Q, ‖u n ω‖ ≤ g ω)
    (ht : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) :
    Integrable f Q ∧ ∀ s : Set Ω,
      Tendsto (fun n ↦ ∫ ω in s, u n ω ∂Q) atTop (𝓝 (∫ ω in s, f ω ∂Q)) := by
  obtain ⟨g, hg, hle⟩ := hb
  have hf := aestronglyMeasurable_of_tendsto_ae _ hu ht
  refine ⟨⟨hf, hasFiniteIntegral_of_dominated_convergence hg.hasFiniteIntegral hle ht⟩, ?_⟩
  intro s
  exact tendsto_integral_of_dominated_convergence g
    (fun n ↦ (hu n).restrict) hg.integrableOn
    (fun n ↦ ae_restrict_of_ae (hle n)) (ae_restrict_of_ae ht)

/-- An integrable bound at each date suffices for an adapted pointwise
almost sure limit of martingales to be a martingale. -/
theorem Martingale.of_dominated_limits [CompleteSpace E] [SigmaFiniteFiltration Q 𝓕]
    {X : I → Ω → E} {Y : ℕ → I → Ω → E}
    (ha : StronglyAdapted 𝓕 X) (hm : ∀ n, Martingale (Y n) 𝓕 Q)
    (hb : ∀ t, ∃ g : Ω → ℝ, Integrable g Q ∧ ∀ n, ∀ᵐ ω ∂Q, ‖Y n t ω‖ ≤ g ω)
    (ht : ∀ t, ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Y n t ω) atTop (𝓝 (X t ω))) :
    Martingale X 𝓕 Q := by
  have h (t) := integrable_and_tendsto_setIntegral_of_dominated_convergence
    (fun n ↦ ((hm n).integrable t).aestronglyMeasurable) (hb t) (ht t)
  refine martingale_iff_setIntegral_eq.mpr ⟨ha, fun t ↦ (h t).1, fun i j hij s hs ↦ ?_⟩
  exact tendsto_nhds_unique (((h i).2 s).congr' (Eventually.of_forall
    fun n ↦ (hm n).setIntegral_eq hij hs)) ((h j).2 s)

/-- The same limit argument preserves the submartingale inequality. -/
theorem Submartingale.of_dominated_limits [IsFiniteMeasure Q]
    {X : I → Ω → ℝ} {Y : ℕ → I → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 X) (hm : ∀ n, Submartingale (Y n) 𝓕 Q)
    (hb : ∀ t, ∃ g : Ω → ℝ, Integrable g Q ∧ ∀ n, ∀ᵐ ω ∂Q, ‖Y n t ω‖ ≤ g ω)
    (ht : ∀ t, ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Y n t ω) atTop (𝓝 (X t ω))) :
    Submartingale X 𝓕 Q := by
  have h (t) := integrable_and_tendsto_setIntegral_of_dominated_convergence
    (fun n ↦ ((hm n).integrable t).aestronglyMeasurable) (hb t) (ht t)
  apply submartingale_of_setIntegral_le ha (fun t ↦ (h t).1)
  intro i j hij s hs
  exact le_of_tendsto_of_tendsto ((h i).2 s) ((h j).2 s)
    (Eventually.of_forall fun n ↦ (hm n).setIntegral_le hij hs)

end MeasureTheory
