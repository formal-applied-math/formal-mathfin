/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Choquet integral of a submodular set function on a finite set

On a finite set `Ω` a **set function** `ν : Finset Ω → ℝ` with `ν ∅ = 0` is integrated against a
loss `X : Ω → ℝ` by sorting the outcomes, `X x₍₀₎ ≤ ⋯ ≤ X x₍ₙ₎`, and weighting the `k`-th outcome by
the increment of `ν` along the chain of upper sets `A_k = {x₍ₖ₎, …, x₍ₙ₎}`:

  `∫ X dν = ∑ₖ X x₍ₖ₎ · (ν A_k − ν A_{k+1})`

(Choquet 1954; Denneberg, *Non-additive measure and integral*, Ch. 4). The weight vector
`k ↦ ν A_k − ν A_{k+1}` is the **greedy vector** of the ordering. For an additive `ν` it is the
vector of point masses and the integral is the expectation.

The reusable fact is the one behind every distortion and spectral risk measure: when `ν` is
**submodular** (`ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B`), the greedy vector lies in the **core**
`{q | q(B) ≤ ν(B) for all B, q(Ω) = ν(Ω)}`, and the integral is the *largest* pairing with the
core, `∫ X dν = max_{q ∈ core ν} ∑ q X` (`isGreatest_choquet`). A supremum of linear functionals is
subadditive, so `∫ (X + Y) dν ≤ ∫ X dν + ∫ Y dν` (`choquet_add_le`), and translation and positive
homogeneity are read off the same maximiser. The proof is the greedy algorithm: the greedy vector
is in the core by diminishing returns (`sum_greedyWeight_le`), and every core vector pairs below it
by summation by parts along the sorted chain (`sum_mul_le_choquetAlong`).

## Main definitions

* `IsSubmodular`: `ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B`.
* `core`: the vectors dominated by `ν` on every set and equal to it on `Ω`.
* `choquet ν X`: the Choquet integral, the sum over a sorted enumeration of the outcomes
  (`sortEnum`). `choquetAlong e ν X` is the same sum along an arbitrary enumeration `e`;
  `choquet` is its value along a sorting one.

## Main results

* `isGreatest_choquet`: for submodular `ν` with `ν ∅ = 0`, `∫ X dν` is the greatest value of
  `∑ q X` over the core.
* `choquet_add_le`: subadditivity of the Choquet integral of a submodular set function.
* `choquet_add_const`, `choquet_const_mul`: translation by `m` adds `m · ν Ω`, and positive
  homogeneity.
* `choquet_le_choquet`, `choquet_mono`: monotonicity for a monotone `ν`.

## References

* [G. Choquet, *Théorie des capacités*][Choquet1954]
* [D. Denneberg, *Non-additive measure and integral*][Denneberg1994], Ch. 4 and 6

## Tags

Choquet integral, submodular set function, capacity, core, greedy algorithm, subadditivity,
MSC 28A25, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open Finset
open Fin.NatCast

section SetFunction

variable {Ω : Type*}

/-- A set function `ν` on the finite subsets of `Ω` is **submodular** when
`ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B`. -/
def IsSubmodular [DecidableEq Ω] (ν : Finset Ω → ℝ) : Prop :=
  ∀ A B : Finset Ω, ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B

/-- **Diminishing returns**: for a submodular `ν`, adding `a` to the larger set `T ⊇ S` gains no
more than adding it to `S`. -/
lemma IsSubmodular.insert_sub_le [DecidableEq Ω] {ν : Finset Ω → ℝ} (hν : IsSubmodular ν)
    {S T : Finset Ω} (hST : S ⊆ T) {a : Ω} (ha : a ∉ T) :
    ν (insert a T) - ν T ≤ ν (insert a S) - ν S := by
  have h := hν (insert a S) T
  rw [Finset.insert_union, Finset.union_eq_right.2 hST, Finset.insert_inter_of_notMem ha,
    Finset.inter_eq_left.2 hST] at h
  linarith

variable [Fintype Ω]

/-- The **core** of a set function `ν`: the vectors `q` with `q(B) ≤ ν(B)` for every set `B`, and
equality on the whole space. -/
def core (ν : Finset Ω → ℝ) : Set (Ω → ℝ) :=
  {q | (∀ B : Finset Ω, ∑ ω ∈ B, q ω ≤ ν B) ∧ ∑ ω, q ω = ν univ}

/-- An enumeration of the outcomes that lists `X` in nondecreasing order. -/
noncomputable def sortEnum (X : Ω → ℝ) : Fin (Fintype.card Ω) ≃ Ω :=
  (Tuple.sort (X ∘ (Fintype.equivFin Ω).symm)).trans (Fintype.equivFin Ω).symm

/-- `sortEnum X` lists `X` in nondecreasing order. -/
lemma monotone_sortEnum (X : Ω → ℝ) : Monotone (X ∘ sortEnum X) :=
  Tuple.monotone_sort (X ∘ (Fintype.equivFin Ω).symm)

section Enumeration

variable {N : ℕ} (e : Fin N ≃ Ω)

/-- The outcomes at positions `≥ k` of the enumeration `e`: the `k`-th upper set of the chain. -/
def enumTail (k : ℕ) : Finset Ω := univ.filter fun ω ↦ k ≤ (e.symm ω : ℕ)

/-- The increment `ν A_k − ν A_{k+1}` of `ν` along the chain of upper sets of `e` at position
`k`. -/
def enumGain (ν : Finset Ω → ℝ) (k : ℕ) : ℝ := ν (enumTail e k) - ν (enumTail e (k + 1))

/-- The **greedy vector** of the enumeration `e`: each outcome carries the increment of `ν`
at its position. -/
def greedyWeight (ν : Finset Ω → ℝ) (ω : Ω) : ℝ := enumGain e ν (e.symm ω)

/-- The Choquet sum `∑ₖ X x₍ₖ₎ (ν A_k − ν A_{k+1})` along the enumeration `e`. -/
def choquetAlong (ν : Finset Ω → ℝ) (X : Ω → ℝ) : ℝ := ∑ ω, greedyWeight e ν ω * X ω

lemma enumTail_zero : enumTail e 0 = univ := by simp [enumTail]

lemma enumTail_card : enumTail e N = ∅ := by
  ext ω
  simp [enumTail]

lemma enumTail_succ_subset (k : ℕ) : enumTail e (k + 1) ⊆ enumTail e k := fun ω h ↦ by
  simp only [enumTail, mem_filter, mem_univ, true_and] at h ⊢
  omega

lemma notMem_enumTail_rank (ω : Ω) : ω ∉ enumTail e (e.symm ω + 1) := by
  simp [enumTail]

variable [NeZero N]

lemma enumTail_eq_insert [DecidableEq Ω] {k : ℕ} (hk : k < N) :
    enumTail e k = insert (e (k : Fin N)) (enumTail e (k + 1)) := by
  ext ω
  obtain ⟨j, rfl⟩ := e.surjective ω
  simp only [enumTail, mem_filter, mem_univ, true_and, mem_insert, Equiv.symm_apply_apply,
    e.injective.eq_iff]
  rw [Fin.ext_iff, Fin.val_cast_of_lt hk]
  omega

lemma enum_notMem_enumTail {k : ℕ} (hk : k < N) : e (k : Fin N) ∉ enumTail e (k + 1) := by
  simp [enumTail, Fin.val_cast_of_lt hk]

lemma enumTail_rank [DecidableEq Ω] (ω : Ω) :
    enumTail e (e.symm ω) = insert ω (enumTail e (e.symm ω + 1)) := by
  have h := enumTail_eq_insert e (e.symm ω).isLt
  rwa [Fin.cast_val_eq_self, e.apply_symm_apply] at h

/-- The greedy vector of any enumeration of a submodular `ν` with `ν ∅ = 0` is dominated by `ν`
on every set: each outcome gains at least its greedy weight when added to the later ones. -/
lemma sum_greedyWeight_le [DecidableEq Ω] {ν : Finset Ω → ℝ} (hν : IsSubmodular ν) (h0 : ν ∅ = 0)
    (B : Finset Ω) : ∑ ω ∈ B, greedyWeight e ν ω ≤ ν B := by
  suffices ∀ n, ∀ B : Finset Ω, B.card = n → ∑ ω ∈ B, greedyWeight e ν ω ≤ ν B from
    this _ B rfl
  intro n
  induction n with
  | zero => intro B hB; rw [card_eq_zero.1 hB, sum_empty, h0]
  | succ n ih =>
    intro B hB
    obtain ⟨a, haB, hmin⟩ := B.exists_min_image (fun ω ↦ (e.symm ω : ℕ))
      (card_pos.1 (by omega))
    have hB' : (B.erase a).card = n := by rw [card_erase_of_mem haB]; omega
    have hsub : B.erase a ⊆ enumTail e (e.symm a + 1) := fun x hx ↦ by
      have h1 : (e.symm a : ℕ) ≤ e.symm x := hmin x (mem_of_mem_erase hx)
      have h2 : (e.symm x : ℕ) ≠ e.symm a := fun h ↦
        ne_of_mem_erase hx (e.symm.injective (Fin.ext h))
      simp only [enumTail, mem_filter, mem_univ, true_and]
      omega
    have hd := hν.insert_sub_le hsub (notMem_enumTail_rank e a)
    rw [← enumTail_rank e a] at hd
    have hih := ih (B.erase a) hB'
    have hg : greedyWeight e ν a = ν (enumTail e (e.symm a)) - ν (enumTail e (e.symm a + 1)) :=
      rfl
    rw [← insert_erase haB, sum_insert (notMem_erase a B)]
    linarith

omit [NeZero N] in
/-- The greedy vector has total mass `ν Ω − ν ∅`: the increments telescope along the chain. -/
lemma sum_greedyWeight (ν : Finset Ω → ℝ) : ∑ ω, greedyWeight e ν ω = ν univ - ν ∅ := by
  have h1 : ∑ ω, greedyWeight e ν ω = ∑ i : Fin N, enumGain e ν i :=
    Equiv.sum_comp e.symm (fun i : Fin N ↦ enumGain e ν i)
  rw [h1, Fin.sum_univ_eq_sum_range (enumGain e ν) N]
  calc ∑ i ∈ range N, enumGain e ν i = ν (enumTail e 0) - ν (enumTail e N) :=
        Finset.sum_range_sub' (fun k ↦ ν (enumTail e k)) N
    _ = ν univ - ν ∅ := by rw [enumTail_zero, enumTail_card]

/-- **The greedy vector lies in the core** of a submodular `ν` with `ν ∅ = 0`. -/
lemma greedyWeight_mem_core [DecidableEq Ω] {ν : Finset Ω → ℝ} (hν : IsSubmodular ν)
    (h0 : ν ∅ = 0) : greedyWeight e ν ∈ core ν :=
  ⟨sum_greedyWeight_le e hν h0, by rw [sum_greedyWeight, h0, sub_zero]⟩

omit [NeZero N] in
/-- The greedy vector of a monotone `ν` is nonnegative. -/
lemma greedyWeight_nonneg {ν : Finset Ω → ℝ} (hν : Monotone ν) (ω : Ω) :
    0 ≤ greedyWeight e ν ω :=
  sub_nonneg.2 (hν (enumTail_succ_subset e _))

/-- An outcome that adds nothing to any set it is not in carries greedy weight `0`. -/
lemma greedyWeight_eq_zero [DecidableEq Ω] {ν : Finset Ω → ℝ} {a : Ω}
    (h : ∀ B, a ∉ B → ν (insert a B) = ν B) : greedyWeight e ν a = 0 := by
  rw [greedyWeight, enumGain, enumTail_rank e a, h _ (notMem_enumTail_rank e a), sub_self]

/-- Summation of a function over the outcomes is summation over the positions of the enumeration. -/
lemma sum_eq_sum_range (f : Ω → ℝ) : ∑ ω, f ω = ∑ k ∈ range N, f (e (k : Fin N)) := by
  have h := Fin.sum_univ_eq_sum_range (fun k ↦ f (e (k : Fin N))) N
  simp only [Fin.cast_val_eq_self] at h
  rw [← h]
  exact (Equiv.sum_comp e f).symm

lemma choquetAlong_eq_sum_range (ν : Finset Ω → ℝ) (X : Ω → ℝ) :
    choquetAlong e ν X = ∑ k ∈ range N, enumGain e ν k * X (e (k : Fin N)) := by
  rw [choquetAlong, sum_eq_sum_range e]
  refine sum_congr rfl fun k hk ↦ ?_
  simp [greedyWeight, Fin.val_cast_of_lt (mem_range.1 hk)]

lemma sum_range_comp_enum [DecidableEq Ω] (q : Ω → ℝ) {k : ℕ} (hk : k ≤ N) :
    ∑ j ∈ range k, q (e (j : Fin N)) = ∑ ω, q ω - ∑ ω ∈ enumTail e k, q ω := by
  induction k with
  | zero => simp [enumTail_zero]
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), enumTail_eq_insert e hk,
      sum_insert (enum_notMem_enumTail e hk)]
    ring

end Enumeration

/-- **Summation by parts**: if the partial sums of `d` are nonnegative and its total is `0`, then
`d` pairs nonpositively with any nondecreasing sequence `x`. -/
lemma sum_mul_le_zero_of_prefix {N : ℕ} {x d : ℕ → ℝ} (hx : ∀ k, k + 1 < N → x k ≤ x (k + 1))
    (hE : ∀ k ≤ N, 0 ≤ ∑ j ∈ range k, d j) (h0 : ∑ j ∈ range N, d j = 0) :
    ∑ j ∈ range N, x j * d j ≤ 0 := by
  rcases N with _ | n
  · simp
  have key : ∀ k ≤ n, ∑ j ∈ range (k + 1), x j * d j ≤ x k * ∑ j ∈ range (k + 1), d j := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hx k (by omega)
      have h3 := hE (k + 1) (by omega)
      have e1 : ∑ j ∈ range (k + 1 + 1), x j * d j =
          ∑ j ∈ range (k + 1), x j * d j + x (k + 1) * d (k + 1) := Finset.sum_range_succ _ _
      have e2 : ∑ j ∈ range (k + 1 + 1), d j = ∑ j ∈ range (k + 1), d j + d (k + 1) :=
        Finset.sum_range_succ _ _
      rw [e1, e2]
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  have := key n le_rfl
  rwa [h0, mul_zero] at this

/-- **Every core vector pairs below the Choquet sum** along an enumeration that sorts `X`: the
pairing `∑ q X` is summed by parts along the sorted chain, against the nonnegative increments
`X x₍ₖ₊₁₎ − X x₍ₖ₎` of `X` and the nonnegative partial sums of `q − greedy` (the core
inequality `q(A_k) ≤ ν(A_k)`). -/
theorem sum_mul_le_choquetAlong {N : ℕ} [NeZero N] (e : Fin N ≃ Ω) {ν : Finset Ω → ℝ}
    (h0 : ν ∅ = 0) {q : Ω → ℝ} (hq : q ∈ core ν) {X : Ω → ℝ} (hX : Monotone (X ∘ e)) :
    ∑ ω, q ω * X ω ≤ choquetAlong e ν X := by
  classical
  have hx : ∀ k, k + 1 < N → X (e (k : Fin N)) ≤ X (e ((k + 1 : ℕ) : Fin N)) := fun k hk ↦ by
    have hle : (k : Fin N) ≤ ((k + 1 : ℕ) : Fin N) := by
      rw [Fin.le_iff_val_le_val, Fin.val_cast_of_lt (a := k) (by omega), Fin.val_cast_of_lt hk]
      omega
    exact hX hle
  have hE : ∀ k ≤ N, 0 ≤ ∑ j ∈ range k, (q (e (j : Fin N)) - enumGain e ν j) := by
    intro k hk
    have hg : ∑ j ∈ range k, enumGain e ν j = ν (enumTail e 0) - ν (enumTail e k) :=
      Finset.sum_range_sub' (fun k ↦ ν (enumTail e k)) k
    rw [sum_sub_distrib, sum_range_comp_enum e q hk, hg, enumTail_zero, hq.2]
    linarith [hq.1 (enumTail e k)]
  have h0' : ∑ j ∈ range N, (q (e (j : Fin N)) - enumGain e ν j) = 0 := by
    have hg : ∑ j ∈ range N, enumGain e ν j = ν (enumTail e 0) - ν (enumTail e N) :=
      Finset.sum_range_sub' (fun k ↦ ν (enumTail e k)) N
    rw [sum_sub_distrib, sum_range_comp_enum e q le_rfl, hg, enumTail_zero, enumTail_card, hq.2,
      h0]
    simp
  have key := sum_mul_le_zero_of_prefix (N := N) (x := fun k ↦ X (e (k : Fin N)))
    (d := fun j ↦ q (e (j : Fin N)) - enumGain e ν j) hx hE h0'
  rw [sum_eq_sum_range e (fun ω ↦ q ω * X ω), choquetAlong_eq_sum_range, ← sub_nonpos,
    ← sum_sub_distrib]
  exact le_trans (le_of_eq (sum_congr rfl fun k _ ↦ by ring)) key

/-- The **Choquet integral** `∫ X dν` of a set function `ν` on the finite set `Ω`: the sum
`∑ₖ X x₍ₖ₎ (ν A_k − ν A_{k+1})` over the outcomes sorted by `X` (`sortEnum`), `A_k` the outcomes
from the `k`-th on. For a submodular `ν` with `ν ∅ = 0` the value does not depend on how ties are
broken: it is the largest pairing with the core (`isGreatest_choquet`). -/
noncomputable def choquet (ν : Finset Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  choquetAlong (sortEnum X) ν X

variable [DecidableEq Ω] {ν : Finset Ω → ℝ}

/-- **The Choquet integral of a submodular set function is the maximum of `∑ q X` over the
core** (the greedy algorithm, Edmonds 1970; Denneberg, Ch. 6): the maximiser is the greedy vector
of the ordering that sorts `X`. -/
theorem isGreatest_choquet [Nonempty Ω] (hν : IsSubmodular ν) (h0 : ν ∅ = 0) (X : Ω → ℝ) :
    IsGreatest ((fun q ↦ ∑ ω, q ω * X ω) '' core ν) (choquet ν X) :=
  ⟨⟨greedyWeight (sortEnum X) ν, greedyWeight_mem_core _ hν h0, rfl⟩, by
    rintro _ ⟨q, hq, rfl⟩
    exact sum_mul_le_choquetAlong _ h0 hq (monotone_sortEnum X)⟩

/-- **Subadditivity of the Choquet integral of a submodular set function**: `∫ (X + Y) dν ≤
∫ X dν + ∫ Y dν` (Denneberg, Ch. 6). A maximum of linear functionals is subadditive. -/
theorem choquet_add_le [Nonempty Ω] (hν : IsSubmodular ν) (h0 : ν ∅ = 0) (X Y : Ω → ℝ) :
    choquet ν (fun ω ↦ X ω + Y ω) ≤ choquet ν X + choquet ν Y := by
  obtain ⟨q, hq, hqe⟩ := (isGreatest_choquet hν h0 fun ω ↦ X ω + Y ω).1
  have hX := (isGreatest_choquet hν h0 X).2 ⟨q, hq, rfl⟩
  have hY := (isGreatest_choquet hν h0 Y).2 ⟨q, hq, rfl⟩
  calc choquet ν (fun ω ↦ X ω + Y ω) = ∑ ω, q ω * (X ω + Y ω) := hqe.symm
    _ = ∑ ω, q ω * X ω + ∑ ω, q ω * Y ω := by simp only [mul_add, sum_add_distrib]
    _ ≤ choquet ν X + choquet ν Y := add_le_add hX hY

omit [DecidableEq Ω] in
/-- Pairing a core vector with `X + m` adds `m ν Ω`. -/
lemma sum_mul_add_const {q : Ω → ℝ} (hq : q ∈ core ν) (X : Ω → ℝ) (m : ℝ) :
    ∑ ω, q ω * (X ω + m) = ∑ ω, q ω * X ω + m * ν univ := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, hq.2]
  ring

/-- **Translation**: `∫ (X + m) dν = ∫ X dν + m ν(Ω)`. -/
theorem choquet_add_const [Nonempty Ω] (hν : IsSubmodular ν) (h0 : ν ∅ = 0) (X : Ω → ℝ)
    (m : ℝ) : choquet ν (fun ω ↦ X ω + m) = choquet ν X + m * ν univ := by
  obtain ⟨⟨q, hq, hqe⟩, hub⟩ := isGreatest_choquet hν h0 fun ω ↦ X ω + m
  obtain ⟨⟨q', hq', hqe'⟩, hub'⟩ := isGreatest_choquet hν h0 X
  have e1 : ∑ ω, q ω * (X ω + m) = choquet ν (fun ω ↦ X ω + m) := hqe
  have e1' : ∑ ω, q' ω * X ω = choquet ν X := hqe'
  have h1 : ∑ ω, q ω * X ω ≤ choquet ν X := hub' ⟨q, hq, rfl⟩
  have h2 : ∑ ω, q' ω * (X ω + m) ≤ choquet ν (fun ω ↦ X ω + m) := hub ⟨q', hq', rfl⟩
  have e2 := sum_mul_add_const hq X m
  have e3 := sum_mul_add_const hq' X m
  linarith

/-- **Positive homogeneity**: `∫ (c X) dν = c ∫ X dν` for `c ≥ 0`. -/
theorem choquet_const_mul [Nonempty Ω] (hν : IsSubmodular ν) (h0 : ν ∅ = 0) (X : Ω → ℝ)
    {c : ℝ} (hc : 0 ≤ c) : choquet ν (fun ω ↦ c * X ω) = c * choquet ν X := by
  have hsum (q : Ω → ℝ) : ∑ ω, q ω * (c * X ω) = c * ∑ ω, q ω * X ω := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨⟨q, hq, hqe⟩, hub⟩ := isGreatest_choquet hν h0 fun ω ↦ c * X ω
  obtain ⟨⟨q', hq', hqe'⟩, hub'⟩ := isGreatest_choquet hν h0 X
  have e1 : ∑ ω, q ω * (c * X ω) = choquet ν (fun ω ↦ c * X ω) := hqe
  have e1' : ∑ ω, q' ω * X ω = choquet ν X := hqe'
  have h1 : ∑ ω, q ω * X ω ≤ choquet ν X := hub' ⟨q, hq, rfl⟩
  have h2 : ∑ ω, q' ω * (c * X ω) ≤ choquet ν (fun ω ↦ c * X ω) := hub ⟨q', hq', rfl⟩
  refine le_antisymm ?_ ?_
  · calc choquet ν (fun ω ↦ c * X ω) = ∑ ω, q ω * (c * X ω) := e1.symm
      _ = c * ∑ ω, q ω * X ω := hsum q
      _ ≤ c * choquet ν X := mul_le_mul_of_nonneg_left h1 hc
  · calc c * choquet ν X = c * ∑ ω, q' ω * X ω := by rw [e1']
      _ = ∑ ω, q' ω * (c * X ω) := (hsum q').symm
      _ ≤ choquet ν (fun ω ↦ c * X ω) := h2

/-- **Monotonicity**: if `X ≤ Y` wherever the greedy vector of the ordering sorting `X` is
nonzero, then `∫ X dν ≤ ∫ Y dν`, for a monotone submodular `ν`. -/
theorem choquet_le_choquet [Nonempty Ω] (hν : IsSubmodular ν) (h0 : ν ∅ = 0) (hm : Monotone ν)
    {X Y : Ω → ℝ} (h : ∀ ω, greedyWeight (sortEnum X) ν ω ≠ 0 → X ω ≤ Y ω) :
    choquet ν X ≤ choquet ν Y :=
  calc choquet ν X = ∑ ω, greedyWeight (sortEnum X) ν ω * X ω := rfl
    _ ≤ ∑ ω, greedyWeight (sortEnum X) ν ω * Y ω := Finset.sum_le_sum fun ω _ ↦ by
        by_cases hω : greedyWeight (sortEnum X) ν ω = 0
        · simp [hω]
        · exact mul_le_mul_of_nonneg_left (h ω hω) (greedyWeight_nonneg _ hm ω)
    _ ≤ choquet ν Y :=
        sum_mul_le_choquetAlong _ h0 (greedyWeight_mem_core _ hν h0) (monotone_sortEnum Y)

/-- **Monotonicity** of the Choquet integral of a monotone submodular set function. -/
theorem choquet_mono [Nonempty Ω] (hν : IsSubmodular ν) (h0 : ν ∅ = 0) (hm : Monotone ν)
    {X Y : Ω → ℝ} (h : X ≤ Y) : choquet ν X ≤ choquet ν Y :=
  choquet_le_choquet hν h0 hm fun ω _ ↦ h ω

end SetFunction

end MathFinLib
