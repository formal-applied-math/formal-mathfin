/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Using the library: a signal that the model says nothing about

A desk uses the robust binomial model for a stock: in each step the price doubles, triples or does
something in between, or it halves, each with probability one half. It then records a signal in
each step, a news indicator or the price of another asset, and has no view on it. The box of the
model constrains the stock only, so every joint behaviour of the signal is allowed.

Does the desk still have the duality between scenario laws and payoffs? That is: is every bounded
linear rule that gives a value to each scenario law the expectation of one bounded payoff, once
payoffs may depend on every set that all scenario laws can measure?

The last condition matters: with Borel measurable payoffs only, the duality fails for every signal
as soon as there is one step, because the box leaves more than one up move
(`MathFinLib.RobustBinomialModel.hasLInftyDuality_laws_iff`). On the completion the answer depends
only on how many values the signal can take.

* The signal takes countably many values, such as a rating or a yes-or-no indicator: yes, for
  every horizon (`signalModel_duality_of_countable`).
* The signal takes uncountably many values, such as another price: no, and no larger σ-algebra
  repairs it (`signalModel_not_duality_of_uncountable`).

`signalModel_checked` states both for a coin flip and for a real-valued signal.

## What the library supplies

* `MathFinLib.RobustBinomialModel.hasLInftyDuality_tfae`: duality on some extension, duality on the
  completion and countable level sets of the factor maps are equivalent.
* `MathFinLib.constantBoxModel`: the binomial model with one factor map and a constant box.

## Limits

The box is the same in every step and is chosen for illustration. The result says which rules are
payoffs. It gives no price and no hedge.
-/

@[expose] public section

open MeasureTheory Set MathFinLib

namespace MathFinLib.Examples.UnmodelledSignal

variable (Z : Type) [MeasurableSpace Z]

/-- The outcome of a step is the factor of the stock and a signal in `Z`. The box constrains the
factor only. -/
noncomputable def signalModel [Nonempty Z] : RobustBinomialModel fun _ ↦ Ioi (0 : ℝ) × Z :=
  constantBoxModel (fun x ↦ (x.1 : ℝ)) (measurable_subtype_coe.comp measurable_fst) (by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.1.2, fun hy ↦ ⟨(⟨y, hy⟩, Classical.arbitrary Z), rfl⟩⟩)

variable [Nonempty Z]

/-- With a signal that takes countably many values, the factor map has countable level sets. -/
theorem signalModel_hasCountableLevels [Countable Z] (T : ℕ) :
    (signalModel Z).HasCountableLevels T := by
  intro t _ _ _ y _
  refine countable_of_injective_of_countable_image (f := Prod.snd) ?_ (to_countable _)
  intro a ha b hb hab
  exact Prod.ext (Subtype.ext ((show (a.1 : ℝ) = y from ha).trans
    (show (b.1 : ℝ) = y from hb).symm)) hab

/-- The factor map has countable level sets exactly when the signal takes countably many values. -/
theorem signalModel_hasCountableLevels_iff {T : ℕ} (hT : 0 < T) :
    (signalModel Z).HasCountableLevels T ↔ Countable Z := by
  constructor
  · intro h
    have h2 := h 0 hT PUnit.unit trivial 2
      (.inl ⟨le_rfl, by norm_num [signalModel, constantBoxModel]⟩)
    have : Countable ((signalModel Z).factor 0 ⁻¹' {2}) := h2.to_subtype
    exact Function.Injective.countable
      (f := fun z ↦ (⟨(⟨2, by norm_num⟩, z), rfl⟩ : (signalModel Z).factor 0 ⁻¹' {2}))
      fun a b hab ↦ congrArg (fun x ↦ x.1.2) hab
  · intro _
    exact signalModel_hasCountableLevels Z T

variable [StandardBorelSpace Z]

/-- With a signal that takes countably many values, every bounded linear rule on the scenario laws
is a payoff that is measurable for the completion of those laws. -/
theorem signalModel_duality_of_countable [Countable Z] (T : ℕ) :
    HasLInftyDuality (completedFamily ((signalModel Z).laws T)) := by
  have : StandardBorelSpace (Ioi (0 : ℝ)) := measurableSet_Ioi.standardBorel
  exact (((signalModel Z).hasLInftyDuality_tfae T).out 2 4).2 (signalModel_hasCountableLevels Z T)

/-- With a signal that takes uncountably many values, some bounded linear rule on the scenario laws
is not a payoff, on every extension of the σ-algebra. -/
theorem signalModel_not_duality_of_uncountable [Uncountable Z] {T : ℕ} (hT : 0 < T)
    {m' : MeasurableSpace (History (fun _ ↦ Ioi (0 : ℝ) × Z) T)}
    {𝒬' : Set (Measure[m'] (History (fun _ ↦ Ioi (0 : ℝ) × Z) T))}
    (hext : IsExtension ((signalModel Z).laws T) 𝒬') : ¬ HasLInftyDuality 𝒬' := fun hd ↦ by
  have : StandardBorelSpace (Ioi (0 : ℝ)) := measurableSet_Ioi.standardBorel
  have hex : ∃ (m₁ : MeasurableSpace (History (fun _ ↦ Ioi (0 : ℝ) × Z) T))
      (𝒬₁ : Set (Measure[m₁] (History (fun _ ↦ Ioi (0 : ℝ) × Z) T))),
      IsExtension ((signalModel Z).laws T) 𝒬₁ ∧ HasLInftyDuality 𝒬₁ := ⟨m', 𝒬', hext, hd⟩
  exact not_countable (α := Z) ((signalModel_hasCountableLevels_iff Z hT).1
    ((((signalModel Z).hasLInftyDuality_tfae T).out 1 4).1 hex))

/-- A coin flip as the signal keeps the duality, a real number as the signal destroys it, for every
horizon of at least one step. -/
theorem signalModel_checked {T : ℕ} (hT : 0 < T) :
    HasLInftyDuality (completedFamily ((signalModel Bool).laws T)) ∧
      ∀ (m' : MeasurableSpace (History (fun _ ↦ Ioi (0 : ℝ) × ℝ) T))
        (𝒬' : Set (Measure[m'] (History (fun _ ↦ Ioi (0 : ℝ) × ℝ) T))),
        IsExtension ((signalModel ℝ).laws T) 𝒬' → ¬ HasLInftyDuality 𝒬' :=
  ⟨signalModel_duality_of_countable Bool T,
    fun _ _ hext ↦ signalModel_not_duality_of_uncountable ℝ hT hext⟩

end MathFinLib.Examples.UnmodelledSignal
