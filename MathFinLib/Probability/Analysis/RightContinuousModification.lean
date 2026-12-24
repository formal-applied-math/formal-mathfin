/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Order.Cadlag

/-!
# Right-continuous modifications are indistinguishable

Let the paths of a process be right-continuous on a set `s` of times. If at each time of `s` the
process lies almost surely in a closed set `C`, then almost surely it lies in `C` at all times of
`s`. Applied to a pair of processes this gives two facts. Processes which agree almost surely at
each time of `s` agree almost surely at all times of `s`, and the same holds for an inequality.

The set `s` is arbitrary. For `s = Iic T` the statement is on `[0, T]`, for `s = univ` on the whole
time axis. The time runs through a second-countable linear order, and no measurability is asked.

The proof needs a countable part `d` of `s` such that every `t` in `s` is a limit of points of
`d ∩ [t, ∞)`. Mathlib has it for every `s`, also if `s` has isolated points.

BrownianMotion states the fact about modifications, for `s = univ`, as
`ProbabilityTheory.indistinguishable_of_modification'`. Its proof there is `sorry`, so it is not
used.

## Main results

* `ae_forall_mem_of_isRightContinuousOn`: a right-continuous process in a closed set.
* `ae_forall_mem_eq_of_isRightContinuousOn`: right-continuous modifications are indistinguishable.
* `ae_forall_mem_le_of_isRightContinuousOn`: an inequality at each time holds at all times.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter I,
  theorem 2

## Tags

right-continuous process, modification, indistinguishable processes, MSC 60G07, MSC 60G17
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace MathFinLib

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace E]
  {X Y : ι → Ω → E} {s : Set ι}

/-- If a process lies almost surely in a closed set `C` at each time of a set `s`, and its paths are
almost surely right-continuous on `s`, then almost surely it lies in `C` at all times of `s`. -/
theorem ae_forall_mem_of_isRightContinuousOn {C : Set E} (hC : IsClosed C)
    (hX : ∀ᵐ ω ∂P, IsRightContinuousOn (X · ω) s) (h : ∀ t ∈ s, ∀ᵐ ω ∂P, X t ω ∈ C) :
    ∀ᵐ ω ∂P, ∀ t ∈ s, X t ω ∈ C := by
  obtain ⟨d, hds, hdc, hd⟩ := exists_countable_subset_mem_closure_inter_Ici s
  filter_upwards [hX, (ae_ball_iff hdc).2 fun t ht ↦ h t (hds ht)] with ω h1 h2 t ht
  have : (𝓝[d ∩ Ici t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd t ht)
  have h3 : ContinuousWithinAt (X · ω) (d ∩ Ici t) t :=
    (continuousWithinAt_insert_self.2 (h1 t ht)).mono fun u hu ↦
      hu.2.eq_or_lt.imp Eq.symm fun hu' ↦ ⟨hds hu.1, hu'⟩
  exact hC.mem_of_tendsto h3 (eventually_mem_nhdsWithin.mono fun u hu ↦ h2 u hu.1)

/-- **Right-continuous modifications are indistinguishable**: two processes which agree almost
surely at each time of a set `s`, and whose paths are almost surely right-continuous on `s`, agree
almost surely at all times of `s`. -/
theorem ae_forall_mem_eq_of_isRightContinuousOn [T2Space E]
    (hX : ∀ᵐ ω ∂P, IsRightContinuousOn (X · ω) s) (hY : ∀ᵐ ω ∂P, IsRightContinuousOn (Y · ω) s)
    (h : ∀ t ∈ s, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, ∀ t ∈ s, X t ω = Y t ω :=
  ae_forall_mem_of_isRightContinuousOn (X := fun t ω ↦ (X t ω, Y t ω)) isClosed_diagonal
    (hX.mp (hY.mono fun _ hY hX t ht ↦ (hX t ht).prodMk (hY t ht))) h

/-- **An inequality at each time holds at all times**: if `X t ≤ Y t` almost surely at each time `t`
of a set `s`, and the paths are almost surely right-continuous on `s`, then almost surely
`X t ≤ Y t` at all times of `s`. -/
theorem ae_forall_mem_le_of_isRightContinuousOn [Preorder E] [OrderClosedTopology E]
    (hX : ∀ᵐ ω ∂P, IsRightContinuousOn (X · ω) s) (hY : ∀ᵐ ω ∂P, IsRightContinuousOn (Y · ω) s)
    (h : ∀ t ∈ s, X t ≤ᵐ[P] Y t) : ∀ᵐ ω ∂P, ∀ t ∈ s, X t ω ≤ Y t ω :=
  ae_forall_mem_of_isRightContinuousOn (X := fun t ω ↦ (X t ω, Y t ω))
    OrderClosedTopology.isClosed_le'
    (hX.mp (hY.mono fun _ hY hX t ht ↦ (hX t ht).prodMk (hY t ht))) h

end MathFinLib
