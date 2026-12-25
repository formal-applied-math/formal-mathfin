/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# The law of a process with independent increments

The laws of the increments of a process with independent increments that starts at `0` determine the
law of its path. The increments need not be stationary, and the time set is any linear order with a
least element, such as `[0, ∞)` or `[0, T]`.

The values at finitely many times are the partial sums of the increments between these times, and
the increments are independent. So the finite-dimensional laws are images of products of laws of
increments, and they determine the law of the path.

This is uniqueness. For stationary increments existence is `exists_hasIndepIncrements`
(`Probability/Laws/ConvolutionSemigroup.lean`).

## Main results

* `map_path_eq_of_hasIndepIncrements`: two processes with independent increments that start at `0`
  and whose increments have the same laws have the same law as random paths.

## References

* [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*][Sato1999]

## Tags

independent increments, law of a process, finite-dimensional distributions, uniqueness in law,
MSC 60G51, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset

variable {Ω Ω' ι E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} [LinearOrder ι]
  [OrderBot ι]

-- Mathlib's enumeration of a finite set of times, `Finset.orderEmbOfFinWithBot`, is private.
/-- The `k`-th smallest element of `I`, starting with `⊥` for `k = 0`: the largest element of `I`
with fewer than `k` elements of `I` below it. -/
private noncomputable def gridTime (I : Finset ι) (k : ℕ) : ι :=
  (I.filter fun s ↦ #(I.filter (· < s)) < k).sup id

private lemma gridTime_mono (I : Finset ι) : Monotone (gridTime I) := fun _ _ h ↦
  Finset.sup_mono (monotone_filter_right _ fun _ _ hs ↦ lt_of_lt_of_le hs h)

private lemma gridTime_zero (I : Finset ι) : gridTime I 0 = ⊥ := by simp [gridTime]

private lemma gridTime_card_add_one {I : Finset ι} {s : ι} (hs : s ∈ I) :
    gridTime I (#(I.filter (· < s)) + 1) = s := by
  refine le_antisymm (Finset.sup_le fun r hr ↦ ?_) (Finset.le_sup (f := id) (by simp [hs]))
  by_contra! hlt
  have h1 : #(I.filter (· < s)) < #(I.filter (· < r)) := card_lt_card <| by
    refine ⟨monotone_filter_right _ fun x _ hx ↦ lt_trans hx hlt, fun h ↦ ?_⟩
    simpa using h (mem_filter.2 ⟨hs, hlt⟩)
  have h2 := (mem_filter.1 hr).2
  lia

variable [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E] {P : Measure Ω}
  {P' : Measure Ω'} {X : ι → Ω → E} {X' : ι → Ω' → E}

/-- The values at the times in `I` are the partial sums of independent increments. -/
private lemma map_path_restrict_eq (hX : HasIndepIncrements X P) (hm : ∀ t, Measurable (X t))
    (h0 : ∀ᵐ ω ∂P, X ⊥ ω = 0) (I : Finset ι) :
    (P.map fun ω t ↦ X t ω).map I.restrict
      = (Measure.infinitePi fun k : ℕ ↦
          P.map fun ω ↦ X (gridTime I (k + 1)) ω - X (gridTime I k) ω).map
        fun x (s : I) ↦ ∑ k ∈ range (#(I.filter (· < s.1)) + 1), x k := by
  rw [← (hX.nat (gridTime_mono I)).map_fun_eq_infinitePi_map (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [h0] with ω hω
  ext s
  simp [Finset.sum_range_sub (fun k ↦ X (gridTime I k) ω), gridTime_zero, hω,
    gridTime_card_add_one s.2]

/-- **The laws of the increments determine the law of the path.** Let `X` and `X'` have independent
increments and measurable sections and start at `0` almost surely, perhaps on different probability
spaces. If `X_t - X_s` and `X'_t - X'_s` have the same law for all `s ≤ t`, then `X` and `X'` have
the same law as random paths, that is on `ι → E` with the product σ-algebra. -/
theorem map_path_eq_of_hasIndepIncrements (hX : HasIndepIncrements X P)
    (hX' : HasIndepIncrements X' P') (hm : ∀ t, Measurable (X t)) (hm' : ∀ t, Measurable (X' t))
    (h0 : ∀ᵐ ω ∂P, X ⊥ ω = 0) (h0' : ∀ᵐ ω ∂P', X' ⊥ ω = 0)
    (h : ∀ s t, s ≤ t → P.map (fun ω ↦ X t ω - X s ω) = P'.map fun ω ↦ X' t ω - X' s ω) :
    P.map (fun ω t ↦ X t ω) = P'.map fun ω t ↦ X' t ω := by
  have := (hX 0 (fun _ ↦ ⊥) (fun _ _ _ ↦ le_rfl)).isProbabilityMeasure
  have := (hX' 0 (fun _ ↦ ⊥) (fun _ _ _ ↦ le_rfl)).isProbabilityMeasure
  have hP (I : Finset ι) := map_path_restrict_eq hX hm h0 I
  simp only [h _ _ (gridTime_mono _ (Nat.le_succ _))] at hP
  refine IsProjectiveLimit.unique (P := fun I ↦ (P'.map fun ω t ↦ X' t ω).map I.restrict)
    (fun I ↦ ?_) (fun _ ↦ rfl)
  exact (hP I).trans (map_path_restrict_eq hX' hm' h0' I).symm

end MathFinLib
