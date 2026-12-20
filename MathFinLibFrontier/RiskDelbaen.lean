/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.Coherent
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Delbaen's representation on essentially bounded losses

This frontier statement for #478 is the representation direction of Delbaen's
Theorem 3.2, in the loss convention. For Delbaen's monetary utility on gains
`φ`, the loss risk measure is `ρ(X) = -φ(-X)`. Coherence and the Fatou property
are expressed on `Lp ℝ ∞ P` using almost-sure order and uniformly essentially
bounded almost-sure convergence. Absolute continuity makes the expectation under
each representing measure independent of the chosen representative.

The statement asks for the supremum over a family of absolutely continuous
probability measures. The literature also gives the converse and specifies the
closed convex family of densities. The one-state example checks that the
hypotheses hold for the ordinary expectation on the unit space.

## References

* [F. Delbaen, *Coherent Risk Measures on General Probability Spaces*][Delbaen2002], Theorem 3.2.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

/-- **Delbaen's representation theorem** (Delbaen 2002): a coherent risk measure on `L^∞(P)` with
the Fatou property is the supremum of `E_Q[X]` over a set of probability measures `Q ≪ P`. -/
theorem MathFinLibFrontier.delbaen_representation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ρ : Lp ℝ ∞ P → ℝ)
    (mono : ∀ X Y : Lp ℝ ∞ P, (X : Ω → ℝ) ≤ᵐ[P] Y → ρ X ≤ ρ Y)
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    (smul_nonneg : ∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X)
    (add_le : ∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y)
    (fatou : ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), (∃ C, ∀ n, ‖X n‖ ≤ C) →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n : Ω → ℝ) ω) atTop (nhds ((Y : Ω → ℝ) ω))) →
      ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop) :
    ∃ S : Set (Measure Ω), (∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) ∧
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, (X : Ω → ℝ) ω ∂Q) '' S) (ρ X) := by
  sorry

-- On a one-state probability space evaluation is expectation. In particular, almost-sure
-- convergence reduces to convergence at that state, so Fatou's inequality holds with equality.
example :
    let P : Measure Unit := Measure.dirac ()
    let ρ : Lp ℝ ∞ P → ℝ := fun X ↦ X ()
    (∀ X Y : Lp ℝ ∞ P, (X : Unit → ℝ) ≤ᵐ[P] Y → ρ X ≤ ρ Y) ∧
    (∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m) ∧
    (∀ (X : Lp ℝ ∞ P) (c : ℝ), 0 ≤ c → ρ (c • X) = c * ρ X) ∧
    (∀ X Y : Lp ℝ ∞ P, ρ (X + Y) ≤ ρ X + ρ Y) ∧
    (∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), (∃ C, ∀ n, ‖X n‖ ≤ C) →
      (∀ᵐ u ∂P, Tendsto (fun n ↦ X n u) atTop (nhds (Y u))) →
      ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y h
    simpa only [Measure.ae_dirac_eq, eventually_pure] using h
  · intro X m
    have hadd := (Lp.coeFn_add X (Lp.const ∞ (Measure.dirac ()) m))
    have hconst := (Lp.coeFn_const (p := ∞) (μ := Measure.dirac ()) (c := m))
    simp only [Measure.ae_dirac_eq, eventually_pure, Pi.add_apply, Function.const_apply] at hadd hconst
    exact hadd.trans (congrArg (X () + ·) hconst)
  · intro X c _
    simpa only [Measure.ae_dirac_eq, eventually_pure, Pi.smul_apply, smul_eq_mul] using Lp.coeFn_smul c X
  · intro X Y
    have h := Lp.coeFn_add X Y
    simp only [Measure.ae_dirac_eq, eventually_pure, Pi.add_apply] at h
    exact h.le
  · intro X Y _ h
    simp only [Measure.ae_dirac_eq, eventually_pure] at h
    exact h.liminf_eq.ge
