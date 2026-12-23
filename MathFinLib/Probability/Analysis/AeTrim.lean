/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Trim

/-!
# Almost everywhere statements along nested σ-algebras

A statement that holds almost everywhere for the restriction of a measure to a σ-algebra also
holds almost everywhere for its restriction to any larger σ-algebra.

## Main results

* `ae_trim_of_ae_trim`: almost everywhere for `μ.trim` on `m₁` implies almost everywhere for
  `μ.trim` on `m₂` when `m₁ ≤ m₂`.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995]

## Tags

almost everywhere, sub-σ-algebra, trimmed measure, MSC 28A25
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

/-- An almost everywhere statement for the measure trimmed to a smaller σ-algebra holds for
the measure trimmed to a larger one. -/
theorem ae_trim_of_ae_trim {α : Type*} {m₁ m₂ m0 : MeasurableSpace α} {μ : Measure α}
    (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m0) {p : α → Prop} (h : ∀ᵐ x ∂μ.trim (h₁₂.trans h₂), p x) :
    ∀ᵐ x ∂μ.trim h₂, p x :=
  ae_of_ae_trim h₁₂ (by rwa [trim_trim])

end MathFinLib
