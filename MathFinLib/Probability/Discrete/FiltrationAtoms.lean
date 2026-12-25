/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Process.Adapted

/-!
# The atoms of a filtration on a countable or finite space

On a finite probability space a filtration is a tree: its nodes at date `t` are the atoms of
`𝓕 t`. An adapted process is constant on each of them, a function of the node is known at the date
of the node, and the conditional expectation is the average over the atom.

## Main definitions

* `MathFinLib.FiltrationAtom`, `MathFinLib.atomOf`, `MathFinLib.FiltrationAtom.rep`.

## Main results

* `MathFinLib.apply_eq_of_mem_atomOf`: adapted values are constant on atoms.
* `MathFinLib.stronglyMeasurable_atomOf`: functions of the node are adapted.
* `MathFinLib.measureReal_atomOf_mul_condExp`: conditional expectation as an average.

## References

* [D. Williams, *Probability with Martingales*][Williams1991], §9 (conditional expectation).

## Tags

filtration, atom, event tree, finite probability space, conditional expectation, MSC 60G05,
MSC 60A10
-/

@[expose] public section

open MeasureTheory Set

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {s t : ℕ} {ω ω' : Ω}

/-- The atoms of `𝓕 t`: the smallest sets of the information at `t`. -/
abbrev FiltrationAtom (𝓕 : Filtration ℕ mΩ) (t : ℕ) : Type _ :=
  Set.range fun ω : Ω ↦ @measurableAtom Ω (𝓕 t) ω

/-- The atom of `𝓕 t` that holds the state `ω`. -/
def atomOf (𝓕 : Filtration ℕ mΩ) (t : ℕ) (ω : Ω) : FiltrationAtom 𝓕 t :=
  ⟨_, ω, rfl⟩

variable {𝓕 : Filtration ℕ mΩ} {s t : ℕ} {ω ω' : Ω}

theorem mem_atomOf : ω ∈ (atomOf 𝓕 t ω).1 := @mem_measurableAtom_self Ω (𝓕 t) ω

/-- A state of the atom. -/
noncomputable def FiltrationAtom.rep (a : FiltrationAtom 𝓕 t) : Ω := a.2.choose

theorem atomOf_rep (a : FiltrationAtom 𝓕 t) : atomOf 𝓕 t (a.rep) = a :=
  Subtype.ext a.2.choose_spec

theorem FiltrationAtom.rep_mem (a : FiltrationAtom 𝓕 t) : a.rep ∈ a.1 := by
  have h := mem_atomOf (𝓕 := 𝓕) (t := t) (ω := a.rep)
  rwa [atomOf_rep] at h

/-- A state of the atom of `ω` has the same atom. -/
theorem atomOf_eq_of_mem [Countable Ω] (h : ω' ∈ (atomOf 𝓕 t ω).1) :
    atomOf 𝓕 t ω' = atomOf 𝓕 t ω :=
  Subtype.ext (@measurableAtom_eq_of_mem Ω (𝓕 t) ω' ω h)

/-- A process known at `t` is constant on the atoms of `𝓕 t`. -/
theorem apply_eq_of_mem_atomOf {E : Type*} [TopologicalSpace E] [T1Space E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E] {f : Ω → E}
    (hf : StronglyMeasurable[𝓕 t] f) (h : ω' ∈ (atomOf 𝓕 t ω).1) : f ω' = f ω :=
  @mem_of_mem_measurableAtom Ω (𝓕 t) ω ω' h (f ⁻¹' {f ω})
    (hf.measurable (measurableSet_singleton _)) rfl

/-- An adapted process takes at the chosen state of an atom its value on the atom. -/
theorem apply_rep {E : Type*} [TopologicalSpace E] [T1Space E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E] {f : ℕ → Ω → E}
    (hf : StronglyAdapted 𝓕 f) (t : ℕ) (ω : Ω) : f t ((atomOf 𝓕 t ω).rep) = f t ω :=
  apply_eq_of_mem_atomOf (hf t) (FiltrationAtom.rep_mem _)

/-- Membership in an atom. -/
theorem mem_iff_atomOf_eq [Countable Ω] (a : FiltrationAtom 𝓕 t) : ω ∈ a.1 ↔ atomOf 𝓕 t ω = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mem_atomOf⟩
  rw [← atomOf_rep a] at h ⊢
  exact atomOf_eq_of_mem h

/-- An earlier atom is constant on a later one. -/
theorem atomOf_eq_of_mem_of_le [Countable Ω] (hst : s ≤ t)
    (h : ω' ∈ (atomOf 𝓕 t ω).1) : atomOf 𝓕 s ω' = atomOf 𝓕 s ω :=
  atomOf_eq_of_mem <| @mem_of_mem_measurableAtom Ω (𝓕 t) ω ω' h _
    (𝓕.mono hst _ (@MeasurableSet.measurableAtom_of_countable Ω (𝓕 s) _ _)) mem_atomOf

/-- The earlier atom of a state chosen in a later atom. -/
theorem atomOf_rep_atomOf [Countable Ω] (hst : s ≤ t) :
    atomOf 𝓕 s ((atomOf 𝓕 t ω).rep) = atomOf 𝓕 s ω :=
  atomOf_eq_of_mem_of_le hst (FiltrationAtom.rep_mem _)

/-- On a finite space the conditional expectation is the average over the atom. -/
theorem measureReal_atomOf_mul_condExp [Finite Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → ℝ) (t : ℕ) (ω : Ω) :
    P.real (atomOf 𝓕 t ω).1 * (P[Y | 𝓕 t]) ω = ∫ x in (atomOf 𝓕 t ω).1, Y x ∂P := by
  have ha : MeasurableSet[𝓕 t] (atomOf 𝓕 t ω).1 :=
    @MeasurableSet.measurableAtom_of_countable Ω (𝓕 t) _ _
  rw [← setIntegral_condExp (𝓕.le t) Integrable.of_finite ha, ← smul_eq_mul,
    ← setIntegral_const]
  exact setIntegral_congr_fun (𝓕.le _ _ ha) fun x hx ↦
    (apply_eq_of_mem_atomOf stronglyMeasurable_condExp hx).symm

/-- A function of the atom at `s` is known at every later date. -/
theorem stronglyMeasurable_atomOf [Finite Ω] {E : Type*} [TopologicalSpace E] (h : s ≤ t)
    (F : FiltrationAtom 𝓕 s → E) : StronglyMeasurable[𝓕 t] fun ω ↦ F (atomOf 𝓕 s ω) := by
  refine StronglyMeasurable.mono ?_ (𝓕.mono h)
  have : Finite (FiltrationAtom 𝓕 s) := (Set.finite_range _).to_subtype
  let _ : MeasurableSpace (FiltrationAtom 𝓕 s) := ⊤
  have hm : @Measurable Ω (FiltrationAtom 𝓕 s) (𝓕 s) ⊤ (atomOf 𝓕 s) := by
    let _ := 𝓕 s
    refine measurable_to_countable' fun a ↦ ?_
    have : atomOf 𝓕 s ⁻¹' {a} = @measurableAtom Ω (𝓕 s) (a.rep) := by
      ext ω
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hω := mem_atomOf (𝓕 := 𝓕) (t := s) (ω := ω)
        rwa [mem_singleton_iff.1 h, ← atomOf_rep a] at hω
      · exact (atomOf_eq_of_mem h).trans (atomOf_rep a)
    rw [this]
    exact .measurableAtom_of_countable _
  exact (StronglyMeasurable.of_discrete (f := F)).comp_measurable hm

end MathFinLib
