/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import MathFinLib.Pricing.FTAP.FTAPMultiState
public import MathFinLib.Probability.Analysis.Sublinear
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Coherent risk measures: the four axioms of Artzner, Delbaen, Eber and Heath

A **coherent risk measure** on the integrable losses of a measure space `(Ω, P)` is a functional
`ρ : (Ω → ℝ) → ℝ` with the four axioms of Artzner, Delbaen, Eber and Heath, *Coherent measures of
risk*, Math. Finance **9** (1999), in the convention of McNeil, Frey and Embrechts (*Quantitative
Risk Management*, Definition 2.18): a **loss** is signed as a loss, so a larger `X` is worse and
`ρ` increases with it.

* `mono`: `X ≤ Y` almost surely gives `ρ X ≤ ρ Y`;
* `add_const`: `ρ (X + m) = ρ X + m`, so `ρ X` is the capital that makes the loss `X` acceptable;
* `const_mul`: `ρ (c X) = c ρ X` for `c ≥ 0`;
* `add_le`: `ρ (X + Y) ≤ ρ X + ρ Y`.

This is the one coherence structure of the library: value-at-risk's cousin expected shortfall, the
spectral risk measures, worst-case loss and the acceptance-set theory
(`Risk/AcceptanceSet.lean`) all land in it. The older *positions* convention of the ADEH
paper (a position `X` is a gain, its loss is `−X`; `ρ` decreases with `X` and
`ρ (X + m) = ρ X − m`) is the same object at `L ↦ ρ(−L)` on a finite state space with counting
measure; `Risk/PositionsConvention.lean` proves that.

The axioms only constrain `ρ` on integrable losses, and almost-sure monotonicity makes `ρ` invariant
under changes to the loss on null sets. On a finite state space with a finite measure
every function is integrable and the order is still implied by the pointwise order, so the
finite-state theory (`IsCoherentRiskMeasure.mono_of_le`, `IsCoherentRiskMeasure.continuous`) needs
no support hypothesis.

## Main definitions

* `IsConvexRiskMeasure`: the base object of the theory (Föllmer and Schied 2002): almost-sure
  monotonicity, translation `ρ (X + m) = ρ X + m`, and convexity on the integrable losses.
* `IsCoherentRiskMeasure`: the four axioms of a coherent risk measure `ρ` of losses on a measure
  space `(Ω, P)`: almost-sure monotonicity, translation `ρ (X + m) = ρ X + m`, positive
  homogeneity `ρ (c X) = c ρ X` for `c ≥ 0`, and subadditivity.

## Main results

* `IsCoherentRiskMeasure.toIsConvexRiskMeasure`: a coherent risk measure is a convex one (a parent
  projection).
* `IsCoherentRiskMeasure.rho_zero`: `ρ 0 = 0`.
* `IsCoherentRiskMeasure.sum_le`: subadditivity over finite sums.
* `convexOn_of_const_mul_of_add_le`: positive homogeneity and subadditivity give convexity.
* `IsCoherentRiskMeasure.mono_of_le`, `IsCoherentRiskMeasure.continuous`: on a finite state space
  `ρ` is pointwise-monotone and continuous.

## Tags

coherent risk measure, Artzner-Delbaen-Eber-Heath, subadditivity, translation invariance,
positive homogeneity, monotonicity, capital requirement, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The three axioms of a **convex risk measure** (Föllmer and Schied, *Convex measures of risk
and trading constraints*, Finance Stoch. 6 (2002)) for a functional `ρ` on the integrable losses of
`(Ω, P)`, in the loss convention of `IsCoherentRiskMeasure`: almost-sure monotonicity,
translation `ρ (X + m) = ρ X + m`, and convexity. This is the base object: the entropic risk
measure and shortfall risk are convex and not coherent, and `IsCoherentRiskMeasure` extends it
with positive homogeneity and subadditivity. -/
structure IsConvexRiskMeasure (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ) : Prop where
  mono : ∀ ⦃X Y : Ω → ℝ⦄, Integrable X P → Integrable Y P → X ≤ᵐ[P] Y → ρ X ≤ ρ Y
  add_const : ∀ ⦃X : Ω → ℝ⦄, Integrable X P → ∀ m : ℝ, ρ (fun ω ↦ X ω + m) = ρ X + m
  convexOn : ConvexOn ℝ {X | Integrable X P} ρ

/-- Positive homogeneity and subadditivity give convexity on the integrable losses. -/
lemma convexOn_of_const_mul_of_add_le {P : Measure Ω} {ρ : (Ω → ℝ) → ℝ}
    (const_mul : ∀ ⦃X : Ω → ℝ⦄, Integrable X P → ∀ ⦃c : ℝ⦄, 0 ≤ c →
      ρ (fun ω ↦ c * X ω) = c * ρ X)
    (add_le : ∀ ⦃X Y : Ω → ℝ⦄, Integrable X P → Integrable Y P →
      ρ (fun ω ↦ X ω + Y ω) ≤ ρ X + ρ Y) :
    ConvexOn ℝ {X | Integrable X P} ρ :=
  convexOn_of_smul_of_add_le (fun _ hX c _ ↦ hX.smul c) (fun _ hX _ hY ↦ hX.add hY)
    (fun _ hX _ hc ↦ const_mul hX hc) fun _ hX _ hY ↦ add_le hX hY

/-- The four axioms of a **coherent risk measure** (Artzner, Delbaen, Eber and Heath 1999;
McNeil–Frey–Embrechts, Definition 2.18) for a functional `ρ` on the integrable losses of
`(Ω, P)`: monotonicity, translation invariance, positive homogeneity and subadditivity. A loss is
signed as a loss, so a larger `X` is worse and `ρ` increases with it. It is a convex risk measure
(`toIsConvexRiskMeasure`): convexity is the default of that field, derived from positive
homogeneity and subadditivity, so a constructor supplies the four axioms only. -/
structure IsCoherentRiskMeasure (P : Measure Ω) (ρ : (Ω → ℝ) → ℝ) : Prop
    extends IsConvexRiskMeasure P ρ where
  const_mul : ∀ ⦃X : Ω → ℝ⦄, Integrable X P → ∀ ⦃c : ℝ⦄, 0 ≤ c →
    ρ (fun ω ↦ c * X ω) = c * ρ X
  add_le : ∀ ⦃X Y : Ω → ℝ⦄, Integrable X P → Integrable Y P →
    ρ (fun ω ↦ X ω + Y ω) ≤ ρ X + ρ Y
  convexOn := convexOn_of_const_mul_of_add_le const_mul add_le

namespace IsCoherentRiskMeasure

variable {P : Measure Ω} {ρ : (Ω → ℝ) → ℝ}

/-- `ρ 0 = 0` (positive homogeneity at `c = 2`). -/
lemma rho_zero (hρ : IsCoherentRiskMeasure P ρ) : ρ 0 = 0 := by
  have h := hρ.const_mul (integrable_zero Ω ℝ P) (c := 2) (by norm_num)
  rw [show (fun ω ↦ 2 * (0 : Ω → ℝ) ω) = 0 by ext; simp] at h
  linarith

/-- **Subadditivity over a finite sum**: `ρ (∑ i ∈ s, X i) ≤ ∑ i ∈ s, ρ (X i)`. -/
lemma sum_le (hρ : IsCoherentRiskMeasure P ρ) {ι : Type*} {X : ι → Ω → ℝ} (s : Finset ι)
    (hX : ∀ i ∈ s, Integrable (X i) P) : ρ (fun ω ↦ ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, ρ (X i) := by
  induction s using Finset.cons_induction with
  | empty => simpa [Pi.zero_def] using hρ.rho_zero.le
  | cons a s ha ih =>
    simp only [Finset.sum_cons, Finset.forall_mem_cons] at hX ⊢
    exact (hρ.add_le hX.1 (integrable_finsetSum s hX.2)).trans (by gcongr; exact ih hX.2)

section Finite

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {P : Measure ι} [IsFiniteMeasure P] {ρ : (ι → ℝ) → ℝ}

omit [Fintype ι] in
/-- On a finite state space a pointwise smaller loss has the smaller risk: pointwise order implies
almost-sure order, and every function is integrable. -/
lemma mono_of_le [Finite ι] (hρ : IsCoherentRiskMeasure P ρ) {X Y : ι → ℝ} (h : X ≤ Y) :
    ρ X ≤ ρ Y :=
  hρ.mono .of_finite .of_finite (ae_of_all _ h)

omit [Fintype ι] in
/-- A finite-state coherent risk measure is convex on all of `ℝ^ι`. -/
lemma convexOn_univ [Finite ι] (hρ : IsCoherentRiskMeasure P ρ) : ConvexOn ℝ Set.univ ρ := by
  simpa [show {X : ι → ℝ | Integrable X P} = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ .of_finite] using hρ.convexOn

omit [Fintype ι] in
/-- A finite-state coherent risk measure is continuous (a finite convex function on `ℝ^ι`). -/
lemma continuous [Finite ι] (hρ : IsCoherentRiskMeasure P ρ) : Continuous ρ := by
  have := Fintype.ofFinite ι
  rw [← continuousOn_univ]
  exact hρ.convexOn_univ.continuousOn isOpen_univ

end Finite

end IsCoherentRiskMeasure

end MathFinLib
