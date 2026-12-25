/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Jumps.PoissonMarks
public import MathFinLib.Probability.Jumps.PoissonSuperposition
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Thinning (splitting) of a Poisson count and of a Poisson process

Saporito, Theorem 3.3.10: mark each event of a `Poisson(r)` count
independently as type 1 with probability `p`, type 2 with probability `1 − p`.
Then the two type counts are **independent** Poissons with rates `p·r` and
`(1−p)·r`. The surprise is the conclusion — independence plus the thinned
marginal laws — and none of it is in Mathlib.

The textbook marking mechanism says: the joint pmf of the pair
`(type-1 count, type-2 count)` at `(j, k)` is

  `P(N = j+k) · C(j+k, j) pʲ (1−p)ᵏ  =  e^{−r} r^{j+k}/(j+k)! · C(j+k,j) pʲ (1−p)ᵏ`

(a Poisson count split by a conditional Binomial). This file takes exactly
that marking law as the hypothesis and **derives** the theorem: the marked
joint measure *is* the product `Poisson(p·r) × Poisson((1−p)·r)`. The heart is
the pointwise factorisation `C(j+k,j)/(j+k)! = 1/(j!·k!)` together with
`e^{−r} = e^{−p·r}·e^{−(1−p)·r}` — after which marginals fall out by
projection and independence by the joint-law-equals-product-law criterion.

The marking law itself is derived as well, from the mechanism it describes: a `Poisson(r)`
count `N` and i.i.d. marks `Y 0, Y 1, …` independent of `N`, the type of the `i`-th event being
whether `Y i` lies in a set `A`. Given `N = n` the number of the first `n` marks in `A` is
`Binomial(n, p)` with `p = P(Y 0 ∈ A)`, by independence and identical distribution of the
marks (a sum over the `C(n, j)` sets of `j` indices), and `N` is independent of the marks; so
the pair of counts satisfies the marking hypothesis (`thinned_streams_of_iid_marks`).

The last part is about processes. Let `N` be a Poisson process of rate `r` and let the i.i.d. marks
be independent of its path. For a measurable set `A` of marks the events with a mark in `A` are
counted by a Poisson process of rate `p·r` (`IsPoissonProcess.isPoissonProcess_marksIn`), and for
pairwise disjoint sets, as `A` and `Aᶜ`, these processes are independent, each with its whole path
(`IsPoissonProcess.iIndepFun_marksIn`, `IsPoissonProcess.thinned_streams`). The reason is that the
marks after a time `s` are new independent marks, independent of the past, although the number `N_s`
of marks used up to `s` is random (`Probability/Jumps/PoissonMarks`).

The independence of the numbers of marks in disjoint sets is here twice. For `A` and `Aᶜ` it comes
with the laws from the binomial weights (`thinned_streams_of_iid_marks`), as in the book. For any
family of disjoint sets it comes from characteristic functions (`iIndepFun_marksIn`), and this
contains the independence for `A` and `Aᶜ`.

## Main definitions

* `markedWeight`: the weight `e^{−r} r^{j+k}/(j+k)! · C(j+k, j) pʲ (1−p)ᵏ` of the binomially
  marked `Poisson(r)` pair law at `(j, k)`.
* `markedPoissonMeasure`: the measure on `ℕ × ℕ` with these weights.
* `marksIn`: the number of the first `n` marks `Y 0, …, Y (n−1)` that lie in `A`.

## Main results

* `PoissonThinning.markedPoissonMeasure_eq_prod` — the marked joint measure
  factorises as `Poisson(p·r) ×ₘ Poisson((1−p)·r)`.
* `PoissonThinning.thinned_streams` — for counts `M, K` whose joint law is the
  binomial marking of `Poisson(r)`: `M ∼ Poisson(p·r)`, `K ∼ Poisson((1−p)·r)`,
  and `M ⟂ K` (Theorem 3.3.10, all three conclusions derived). `thinned_streams₀` is the
  same statement for a.e.-measurable counts.
* `PoissonThinning.measure_marksIn_eq` — the number of the first `n` i.i.d. marks in `A` is
  `Binomial(n, P(Y 0 ∈ A))`.
* `PoissonThinning.thinned_streams_of_iid_marks` — Theorem 3.3.10 from the mechanism: for a
  `Poisson(r)` count with i.i.d. marks independent of it, the counts of marks in `A` and in
  `Aᶜ` are independent with laws `Poisson(p·r)` and `Poisson((1−p)·r)`.
* `PoissonThinning.iIndepFun_marksIn` — the numbers of marks in pairwise disjoint sets are
  independent, for any family of sets.
* `IsPoissonProcess.isPoissonProcess_marksIn`, `IsPoissonProcess.iIndepFun_marksIn`,
  `IsPoissonProcess.thinned_streams` — the thinned streams of a Poisson process are Poisson
  processes, and they are independent as processes.
* `PoissonThinning.exists_thinned_streams_of_arrival_times` — the same for the count of an
  arrival-time construction (i.i.d. `Exp(r)` interarrival times) with i.i.d. marks independent of
  it; `PoissonThinning.thinned_streams_of_arrival_times` is the case of one time.

## References

* [G. Last and M. Penrose, *Lectures on the Poisson Process*][LastPenrose2017], Corollary 5.9
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 3.3.10

## Tags

Poisson thinning, Poisson splitting, binomial marking, independent Poisson counts,
marked Poisson process, MSC 60G55, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal Nat

namespace PoissonThinning

/-! ### The marked joint measure -/

/-- Weight of the binomially-marked `Poisson(r)` pair law at `(j, k)`:
`e^{−r} r^{j+k}/(j+k)! · C(j+k, j) pʲ (1−p)ᵏ` — "`j+k` events arrived, and a
Binomial(`j+k`, `p`) draw sent `j` of them to stream 1". -/
noncomputable def markedWeight (r p : ℝ≥0) (jk : ℕ × ℕ) : ℝ :=
  rexp (-(r : ℝ)) * (r : ℝ) ^ (jk.1 + jk.2) / (jk.1 + jk.2)! *
    ((jk.1 + jk.2).choose jk.1) * (p : ℝ) ^ jk.1 * (1 - (p : ℝ)) ^ jk.2

/-- The joint law of the two thinned counts, as a measure on `ℕ × ℕ`. -/
noncomputable def markedPoissonMeasure (r p : ℝ≥0) : Measure (ℕ × ℕ) :=
  Measure.sum fun jk ↦ ENNReal.ofReal (markedWeight r p jk) • Measure.dirac jk

lemma markedPoissonMeasure_singleton (r p : ℝ≥0) (jk : ℕ × ℕ) :
    markedPoissonMeasure r p {jk} = ENNReal.ofReal (markedWeight r p jk) := by
  rw [markedPoissonMeasure, Measure.sum_smul_dirac_singleton]

/-! ### The pointwise factorisation -/

/-- **Pointwise factorisation of the marked weight.** For `p ≤ 1`,
`e^{−r} r^{j+k}/(j+k)! · C(j+k,j) pʲ (1−p)ᵏ
  = [e^{−pr}(pr)ʲ/j!] · [e^{−(1−p)r}((1−p)r)ᵏ/k!]`. -/
private lemma markedWeight_eq {r p : ℝ≥0} (hp : p ≤ 1) (j k : ℕ) :
    markedWeight r p (j, k)
      = rexp (-((p * r : ℝ≥0) : ℝ)) * ((p * r : ℝ≥0) : ℝ) ^ j / j ! *
          (rexp (-(((1 - p) * r : ℝ≥0) : ℝ)) *
            (((1 - p) * r : ℝ≥0) : ℝ) ^ k / k !) := by
  have hq : (((1 : ℝ≥0) - p : ℝ≥0) : ℝ) = 1 - (p : ℝ) := by
    rw [NNReal.coe_sub hp, NNReal.coe_one]
  have hfact : ((j + k).choose j : ℝ) * (j ! : ℝ) * (k ! : ℝ) = ((j + k)! : ℝ) := by
    rw [show (j + k).choose j = (j + k).choose k from Nat.choose_symm_add]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ)
      (Nat.add_choose_mul_factorial_mul_factorial j k)
  have hsplit : rexp (-(r : ℝ))
      = rexp (-((p : ℝ) * r)) * rexp (-((1 - (p : ℝ)) * r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hj0 : (j ! : ℝ) ≠ 0 := by positivity
  have hk0 : (k ! : ℝ) ≠ 0 := by positivity
  have hjk0 : ((j + k)! : ℝ) ≠ 0 := by positivity
  rw [markedWeight]
  push_cast [hq]
  rw [hsplit]
  simp only [mul_pow]
  field_simp
  linear_combination (r : ℝ) ^ (j + k) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ k * hfact

/-! ### The measure-level factorisation -/

/-- **Thinning factorisation (Theorem 3.3.10, law level).** The binomially
marked `Poisson(r)` joint measure is the product
`Poisson(p·r) ×ₘ Poisson((1−p)·r)` — thinned streams are independent Poissons
at the thinned rates. -/
theorem markedPoissonMeasure_eq_prod (r : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1) :
    markedPoissonMeasure r p
      = (poissonMeasure (p * r)).prod (poissonMeasure ((1 - p) * r)) := by
  refine Measure.ext_of_singleton fun jk ↦ ?_
  obtain ⟨j, k⟩ := jk
  rw [markedPoissonMeasure_singleton, markedWeight_eq hp,
    show ({(j, k)} : Set (ℕ × ℕ)) = {j} ×ˢ {k} from
      (Set.singleton_prod_singleton).symm,
    Measure.prod_prod, poissonMeasure_singleton, poissonMeasure_singleton,
    ENNReal.ofReal_mul (by positivity)]

/-! ### Thinned streams at random-variable level -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The marking hypothesis at event level determines the joint law (a.e.-measurable counts). -/
theorem map_pair_eq_marked₀ {M K : Ω → ℕ} (hM : AEMeasurable M μ) (hK : AEMeasurable K μ)
    {r p : ℝ≥0}
    (hjoint : ∀ j k : ℕ, μ {ω | M ω = j ∧ K ω = k}
        = ENNReal.ofReal (markedWeight r p (j, k))) :
    μ.map (fun ω ↦ (M ω, K ω)) = markedPoissonMeasure r p := by
  refine Measure.ext_of_singleton fun jk ↦ ?_
  obtain ⟨j, k⟩ := jk
  rw [Measure.map_apply_of_aemeasurable (hM.prodMk hK) (measurableSet_singleton _),
    markedPoissonMeasure_singleton,
    show (fun ω ↦ (M ω, K ω)) ⁻¹' {(j, k)} = {ω | M ω = j ∧ K ω = k} by
      ext ω; simp [Prod.ext_iff]]
  exact hjoint j k

/-- The marking hypothesis at event level determines the joint law. -/
theorem map_pair_eq_marked {M K : Ω → ℕ} (hM : Measurable M) (hK : Measurable K)
    {r p : ℝ≥0}
    (hjoint : ∀ j k : ℕ, μ {ω | M ω = j ∧ K ω = k}
        = ENNReal.ofReal (markedWeight r p (j, k))) :
    μ.map (fun ω ↦ (M ω, K ω)) = markedPoissonMeasure r p :=
  map_pair_eq_marked₀ hM.aemeasurable hK.aemeasurable hjoint

/-- **Theorem 3.3.10 (thinning/splitting) for a.e.-measurable counts.** If the joint law of the
type counts `(M, K)` is the binomial marking of `Poisson(r)` with marking probability `p ≤ 1`,
then `M ∼ Poisson(p·r)`, `K ∼ Poisson((1−p)·r)`, and `M` and `K` are independent. -/
theorem thinned_streams₀ {M K : Ω → ℕ} (hM : AEMeasurable M μ) (hK : AEMeasurable K μ)
    {r p : ℝ≥0} (hp : p ≤ 1)
    (hjoint : ∀ j k : ℕ, μ {ω | M ω = j ∧ K ω = k}
        = ENNReal.ofReal (markedWeight r p (j, k))) :
    μ.map M = poissonMeasure (p * r) ∧
      μ.map K = poissonMeasure ((1 - p) * r) ∧
      IndepFun M K μ := by
  have hpair : μ.map (fun ω ↦ (M ω, K ω))
      = (poissonMeasure (p * r)).prod (poissonMeasure ((1 - p) * r)) := by
    rw [map_pair_eq_marked₀ hM hK hjoint, markedPoissonMeasure_eq_prod r hp]
  have hMlaw : μ.map M = poissonMeasure (p * r) := by
    rw [← Measure.fst_map_prodMk₀ hM hK, hpair, Measure.fst_prod]
  have hKlaw : μ.map K = poissonMeasure ((1 - p) * r) := by
    rw [← Measure.snd_map_prodMk₀ hM hK, hpair, Measure.snd_prod]
  have σM : SigmaFinite (μ.map M) := by rw [hMlaw]; infer_instance
  have σK : SigmaFinite (μ.map K) := by rw [hKlaw]; infer_instance
  refine ⟨hMlaw, hKlaw, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map' hM hK σM σK, hMlaw, hKlaw]
  exact hpair

/-- **Theorem 3.3.10 (thinning/splitting), all three conclusions.** If the
joint law of the type counts `(M, K)` is the binomial marking of `Poisson(r)`
with marking probability `p ≤ 1`, then `M ∼ Poisson(p·r)`,
`K ∼ Poisson((1−p)·r)`, and `M` and `K` are **independent**. -/
theorem thinned_streams {M K : Ω → ℕ} (hM : Measurable M) (hK : Measurable K)
    {r p : ℝ≥0} (hp : p ≤ 1)
    (hjoint : ∀ j k : ℕ, μ {ω | M ω = j ∧ K ω = k}
        = ENNReal.ofReal (markedWeight r p (j, k))) :
    μ.map M = poissonMeasure (p * r) ∧
      μ.map K = poissonMeasure ((1 - p) * r) ∧
      IndepFun M K μ :=
  thinned_streams₀ hM.aemeasurable hK.aemeasurable hp hjoint

/-! ### Thinning by i.i.d. marks -/

section IidMarks

open Finset

variable {α : Type*} {mα : MeasurableSpace α}

open scoped Classical in
/-- The number of the first `n` marks `Y 0 ω, …, Y (n - 1) ω` that lie in `A`. -/
noncomputable def marksIn (Y : ℕ → Ω → α) (A : Set α) (n : ℕ) (ω : Ω) : ℕ :=
  ((range n).filter fun i ↦ Y i ω ∈ A).card

open scoped Classical in
/-- The event that the indices `i < n` with `Y i ∈ A` are exactly `S ⊆ range n` is the
intersection of the events `{Y i ∈ A}` (`i ∈ S`) and `{Y i ∉ A}` (`i ∉ S`), `i < n`. -/
lemma setOf_filter_eq (Y : ℕ → Ω → α) (A : Set α) {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range n) :
    {ω | (range n).filter (fun i ↦ Y i ω ∈ A) = S}
      = ⋂ i ∈ range n, Y i ⁻¹' (if i ∈ S then A else Aᶜ) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.ext_iff, mem_filter,
    mem_range]
  constructor
  · intro h i hi
    split_ifs with hiS
    · exact ((h i).2 hiS).2
    · exact fun hA ↦ hiS ((h i).1 ⟨hi, hA⟩)
  · intro h i
    constructor
    · rintro ⟨hi, hA⟩
      have hi' := h i hi
      split_ifs at hi' with hiS
      · exact hiS
      · exact absurd hA hi'
    · intro hiS
      have hi := mem_range.1 (hS hiS)
      have hi' := h i hi
      rw [ite_eq_left hiS] at hi'
      exact ⟨hi, hi'⟩

open scoped Classical in
/-- The number of marks in `A` among the first `m + n` is the number among the first `m` plus the
number among the next `n`. -/
lemma marksIn_add (Y : ℕ → Ω → α) (A : Set α) (m n : ℕ) (ω : Ω) :
    marksIn Y A (m + n) ω = marksIn Y A m ω + marksIn (fun i ↦ Y (m + i)) A n ω := by
  simp only [marksIn, card_filter, sum_range_add]

open scoped Classical in
lemma measurableSet_setOf_filter_eq {Y : ℕ → Ω → α} (hY : ∀ i, Measurable (Y i)) {A : Set α}
    (hA : MeasurableSet A) {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) :
    MeasurableSet {ω | (range n).filter (fun i ↦ Y i ω ∈ A) = S} := by
  rw [setOf_filter_eq Y A hS]
  exact Finset.measurableSet_biInter _ fun i _ ↦ hY i (by split_ifs; exacts [hA, hA.compl])

open scoped Classical in
/-- **The pattern of marks.** For i.i.d. marks, the probability that the indices `i < n` with
`Y i ∈ A` are exactly `S ⊆ range n` is `pᵏ (1 − p)ⁿ⁻ᵏ`, `p = P(Y 0 ∈ A)`, `k = #S`. -/
lemma measure_setOf_filter_eq [IsProbabilityMeasure μ] {Y : ℕ → Ω → α}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    {A : Set α} (hA : MeasurableSet A) {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) :
    μ {ω | (range n).filter (fun i ↦ Y i ω ∈ A) = S}
      = μ (Y 0 ⁻¹' A) ^ S.card * (1 - μ (Y 0 ⁻¹' A)) ^ (n - S.card) := by
  have hp (i : ℕ) : μ (Y i ⁻¹' A) = μ (Y 0 ⁻¹' A) := (hid i).measure_mem_eq hA
  have hq (i : ℕ) : μ (Y i ⁻¹' Aᶜ) = 1 - μ (Y 0 ⁻¹' A) := by
    rw [Set.preimage_compl, prob_compl_eq_one_sub (hY i hA), hp i]
  have hc1 : ((range n).filter fun i ↦ i ∈ S).card = S.card := by
    rw [filter_mem_eq_inter, inter_eq_right.2 hS]
  have hc2 : ((range n).filter fun i ↦ ¬ i ∈ S).card = n - S.card := by
    have h := card_filter_add_card_filter_not (s := range n) fun i ↦ i ∈ S
    rw [hc1, card_range] at h
    omega
  have hfac : ∀ i ∈ range n, μ (Y i ⁻¹' (if i ∈ S then A else Aᶜ))
      = if i ∈ S then μ (Y 0 ⁻¹' A) else 1 - μ (Y 0 ⁻¹' A) := fun i _ ↦ by
    split_ifs
    exacts [hp i, hq i]
  have hmeas : ∀ i ∈ range n, MeasurableSet (if i ∈ S then A else Aᶜ) := fun i _ ↦ by
    split_ifs
    exacts [hA, hA.compl]
  rw [setOf_filter_eq Y A hS,
    hind.measure_inter_preimage_eq_mul (range n) (sets := fun i ↦ if i ∈ S then A else Aᶜ) hmeas,
    prod_congr rfl hfac, prod_ite, prod_const, prod_const, hc1, hc2]

open scoped Classical in
/-- The event "exactly `j` of the first `n` marks lie in `A`" is the disjoint union, over the
`j`-element subsets `S` of `range n`, of the events "the marks in `A` are exactly `S`". -/
lemma setOf_marksIn_eq (Y : ℕ → Ω → α) (A : Set α) (n j : ℕ) :
    {ω | marksIn Y A n ω = j}
      = ⋃ S ∈ (range n).powersetCard j, {ω | (range n).filter (fun i ↦ Y i ω ∈ A) = S} := by
  ext ω
  simp only [marksIn, Set.mem_ofPred_eq, Set.mem_iUnion, mem_powersetCard, exists_prop]
  constructor
  · intro h
    exact ⟨_, ⟨filter_subset _ _, h⟩, rfl⟩
  · rintro ⟨S, ⟨-, hS⟩, rfl⟩
    exact hS

open scoped Classical in
lemma measurableSet_marksIn_eq {Y : ℕ → Ω → α} (hY : ∀ i, Measurable (Y i)) {A : Set α}
    (hA : MeasurableSet A) (n j : ℕ) : MeasurableSet {ω | marksIn Y A n ω = j} := by
  rw [setOf_marksIn_eq]
  exact Finset.measurableSet_biUnion _ fun S hS ↦
    measurableSet_setOf_filter_eq hY hA (mem_powersetCard.1 hS).1

open scoped Classical in
/-- **The binomial count of i.i.d. marks.** For i.i.d. marks, the number of the first `n` marks
in `A` is `Binomial(n, p)`, `p = P(Y 0 ∈ A)`:
`P(#{i < n : Y i ∈ A} = j) = C(n, j) pʲ (1 − p)ⁿ⁻ʲ`. -/
theorem measure_marksIn_eq [IsProbabilityMeasure μ] {Y : ℕ → Ω → α}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    {A : Set α} (hA : MeasurableSet A) (n j : ℕ) :
    μ {ω | marksIn Y A n ω = j}
      = n.choose j * μ (Y 0 ⁻¹' A) ^ j * (1 - μ (Y 0 ⁻¹' A)) ^ (n - j) := by
  rw [setOf_marksIn_eq, measure_biUnion_finset]
  · have hterm : ∀ S ∈ (range n).powersetCard j,
        μ {ω | (range n).filter (fun i ↦ Y i ω ∈ A) = S}
          = μ (Y 0 ⁻¹' A) ^ j * (1 - μ (Y 0 ⁻¹' A)) ^ (n - j) := fun S hS ↦ by
      rw [measure_setOf_filter_eq hY hind hid hA (mem_powersetCard.1 hS).1,
        (mem_powersetCard.1 hS).2]
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_range, nsmul_eq_mul, mul_assoc]
  · intro S _ T _ hST
    exact Set.disjoint_left.2 fun ω h₁ h₂ ↦
      hST ((show (range n).filter (fun i ↦ Y i ω ∈ A) = S from h₁).symm.trans h₂)
  · exact fun S hS ↦ measurableSet_setOf_filter_eq hY hA (mem_powersetCard.1 hS).1

open scoped Classical in
/-- The count of marks in `A` among the first `n`, as a function of `n` and of the whole mark
sequence, is measurable. -/
lemma measurable_marksIn_uncurry {A : Set α} (hA : MeasurableSet A) :
    Measurable fun q : ℕ × (ℕ → α) ↦ marksIn (fun i y ↦ y i) A q.1 q.2 := by
  refine measurable_to_countable' fun j ↦ ?_
  have h : (fun q : ℕ × (ℕ → α) ↦ marksIn (fun i y ↦ y i) A q.1 q.2) ⁻¹' {j}
      = ⋃ n : ℕ, {n} ×ˢ {y | marksIn (fun i y ↦ y i) A n y = j} := by
    ext ⟨n, y⟩
    simp
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod
    (measurableSet_marksIn_eq (fun i ↦ measurable_pi_apply i) hA n j)

open scoped Classical in
/-- **Thinning by i.i.d. marks (Theorem 3.3.10, the marking derived).** Let `N` be a `Poisson(r)`
count and `Y 0, Y 1, …` i.i.d. marks independent of `N`, and let `A` be a measurable set of marks,
`p = P(Y 0 ∈ A)`. Then the number of the first `N` marks in `A` and the number in `Aᶜ` are
independent, with laws `Poisson(p·r)` and `Poisson((1 − p)·r)`.

The binomial-marking hypothesis of `thinned_streams` is derived: the pair of counts is
`(j, k)` exactly when `N = j + k` and `j` of the first `j + k` marks lie in `A`; the two events
are independent (`N` is independent of the marks), the first has probability
`e^{−r} r^{j+k}/(j+k)!` and the second `C(j+k, j) pʲ (1 − p)ᵏ` (`measure_marksIn_eq`). -/
theorem thinned_streams_of_iid_marks [IsProbabilityMeasure μ] {r : ℝ≥0} {N : Ω → ℕ}
    {Y : ℕ → Ω → α} {A : Set α} (hA : MeasurableSet A)
    (hN : HasLaw N (poissonMeasure r) μ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hNY : IndepFun N (fun ω i ↦ Y i ω) μ) :
    μ.map (fun ω ↦ marksIn Y A (N ω) ω) = poissonMeasure ((μ (Y 0 ⁻¹' A)).toNNReal * r) ∧
      μ.map (fun ω ↦ marksIn Y Aᶜ (N ω) ω)
        = poissonMeasure ((1 - (μ (Y 0 ⁻¹' A)).toNNReal) * r) ∧
      IndepFun (fun ω ↦ marksIn Y A (N ω) ω) (fun ω ↦ marksIn Y Aᶜ (N ω) ω) μ := by
  set p : ℝ≥0 := (μ (Y 0 ⁻¹' A)).toNNReal
  have hpμ : μ (Y 0 ⁻¹' A) = p := (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm
  have hp1 : p ≤ 1 := by
    have h := prob_le_one (μ := μ) (s := Y 0 ⁻¹' A)
    rw [hpμ] at h
    exact_mod_cast h
  have hYvec : AEMeasurable (fun ω i ↦ Y i ω) μ := .of_eval fun i ↦ (hY i).aemeasurable
  -- the marks in `Aᶜ` are the marks not in `A`, so the two counts add up to the total
  have hsum (n : ℕ) (ω : Ω) : marksIn Y A n ω + marksIn Y Aᶜ n ω = n := by
    have h := card_filter_add_card_filter_not (s := range n) fun i ↦ Y i ω ∈ A
    rw [card_range] at h
    unfold marksIn
    convert h using 3
    ext i
    simp
  have hcount {B : Set α} (hB : MeasurableSet B) :
      AEMeasurable (fun ω ↦ marksIn Y B (N ω) ω) μ :=
    (measurable_marksIn_uncurry hB).comp_aemeasurable (hN.aemeasurable.prodMk hYvec)
  refine thinned_streams₀ (hcount hA) (hcount hA.compl) hp1 fun j k ↦ ?_
  -- the pair of counts is `(j, k)` iff `N = j + k` and `j` of the first `j + k` marks lie in `A`
  have hset : {ω | marksIn Y A (N ω) ω = j ∧ marksIn Y Aᶜ (N ω) ω = k}
      = N ⁻¹' {j + k} ∩ (fun ω i ↦ Y i ω) ⁻¹' {y | marksIn (fun i y ↦ y i) A (j + k) y = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    have htot := hsum (N ω) ω
    constructor
    · rintro ⟨h1, h2⟩
      have hN' : N ω = j + k := by omega
      refine ⟨hN', ?_⟩
      rw [← hN']
      exact h1
    · rintro ⟨hN', h1⟩
      have h1' : marksIn Y A (N ω) ω = j := by
        rw [hN']
        exact h1
      exact ⟨h1', by omega⟩
  have hmw : markedWeight r p (j, k) = (rexp (-(r : ℝ)) * (r : ℝ) ^ (j + k) / ((j + k)! : ℝ))
      * ((((j + k).choose j : ℕ) : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ k) := by
    simp only [markedWeight]
    ring
  have hq0 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.2 (by exact_mod_cast hp1)
  rw [hset, hNY.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton (j + k))
      (measurableSet_marksIn_eq (fun i ↦ measurable_pi_apply i) hA (j + k) j),
    ← Measure.map_apply_of_aemeasurable hN.aemeasurable (measurableSet_singleton (j + k)),
    hN.map_eq, poissonMeasure_singleton,
    show (fun ω i ↦ Y i ω) ⁻¹' {y | marksIn (fun i y ↦ y i) A (j + k) y = j}
      = {ω | marksIn Y A (j + k) ω = j} from rfl,
    measure_marksIn_eq hY hind hid hA, hpμ, Nat.add_sub_cancel_left, hmw,
    ENNReal.ofReal_mul (by positivity :
      (0 : ℝ) ≤ rexp (-(r : ℝ)) * (r : ℝ) ^ (j + k) / ((j + k)! : ℝ)),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (((j + k).choose j : ℕ) : ℝ) * (p : ℝ) ^ j),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (NNReal.coe_nonneg p), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow hq0,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg p), ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

open scoped Classical in
/-- **The counts of disjoint sets of marks are independent.** Let `N` be a `Poisson(r)` count and
`Y 0, Y 1, …` i.i.d. marks independent of `N`. For any family of pairwise disjoint measurable sets
`A k` of marks, the numbers of the first `N` marks in the `A k` are independent. -/
theorem iIndepFun_marksIn {κ : Type*} {r : ℝ≥0} {N : Ω → ℕ} {Y : ℕ → Ω → α} {A : κ → Set α}
    (hA : ∀ k, MeasurableSet (A k)) (hdisj : Pairwise (Function.onFun Disjoint A))
    (hN : HasLaw N (poissonMeasure r) μ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hNY : IndepFun N (fun ω i ↦ Y i ω) μ) :
    iIndepFun (fun k ω ↦ marksIn Y (A k) (N ω) ω) μ := by
  have h := (iIndepFun_sum_range_poisson (g := fun k ↦ (A k).indicator (1 : α → ℝ))
    (fun k ↦ measurable_one.indicator (hA k)) (fun y k l hk hl ↦ ?_) hN hY hind hid hNY).comp
    (fun _ ↦ Nat.floor) fun _ ↦ Nat.measurable_floor
  · convert h using 3 with k ω
    simp only [marksIn, card_filter, Function.comp_apply, Set.indicator_apply, Pi.one_apply]
    exact_mod_cast (Nat.floor_natCast (R := ℝ) _).symm
  · by_contra hkl
    exact Set.disjoint_left.1 (hdisj hkl) (Set.mem_of_indicator_ne_zero hk)
      (Set.mem_of_indicator_ne_zero hl)

end IidMarks

/-! ### The thinned streams as processes -/

section Process

open Set Function

variable {α : Type*} [MeasurableSpace α] {N : ℝ≥0 → Ω → ℕ} {Y : ℕ → Ω → α} {A : Set α} {r : ℝ≥0}

omit [MeasurableSpace α] in
/-- The number of marks in `A` which come between the times `s ≤ t` is a function of the number of
events in `(s, t]` and of the marks after the first `N s`. -/
lemma marksIn_sub_eq (hN : IsPoissonProcess N r μ) (Y : ℕ → Ω → α) (A : Set α) {s t : ℝ≥0}
    (hst : s ≤ t) (ω : Ω) : marksIn Y A (N t ω) ω - marksIn Y A (N s ω) ω
      = marksIn (fun i ω ↦ Y (N s ω + i) ω) A (N t ω - N s ω) ω := by
  have h : N t ω = N s ω + (N t ω - N s ω) := (Nat.add_sub_cancel' (hN.mono ω hst)).symm
  conv_lhs => rw [h, marksIn_add, Nat.add_sub_cancel_left]
  rfl

open scoped Classical in
/-- The number of marks in `A` up to time `s` is known at time `s`. -/
lemma measurable_marksIn_markFiltration (hN : IsPoissonProcess N r μ)
    (hY : ∀ i, Measurable (Y i)) (hA : MeasurableSet A) (s : ℝ≥0) :
    Measurable[hN.markFiltration hY s] fun ω ↦ marksIn Y A (N s ω) ω := by
  refine hN.measurable_markFiltration hY (g := marksIn Y A) (fun n ↦ ?_) fun _ ↦ rfl
  have h : marksIn Y A n = fun ω ↦ ∑ i ∈ Finset.range n, if Y i ω ∈ A then 1 else 0 := by
    ext ω
    simp only [marksIn, Finset.card_filter]
  rw [h]
  refine @Finset.measurable_fun_sum _ _ _ _ _ _ (hN.pastWithMarks Y s n) _ _ fun i hi ↦ ?_
  exact Measurable.ite (hN.measurable_pastWithMarks (Finset.mem_range.1 hi) hA) measurable_const
    measurable_const

/-- The numbers of marks in the sets `A k` which come between the times `s ≤ t` are together
independent of the past at time `s`. -/
lemma indep_marksIn_sub (hN : IsPoissonProcess N r μ) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ Y i ω) μ) {κ : Type*} {A : κ → Set α}
    (hA : ∀ k, MeasurableSet (A k)) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (⨆ k, MeasurableSpace.comap
        (fun ω ↦ marksIn Y (A k) (N t ω) ω - marksIn Y (A k) (N s ω) ω) inferInstance)
      (hN.markFiltration hY s) μ := by
  refine indep_of_indep_of_le_left (hN.hasLaw_indep_marks_restart hY hind hid hNY hst).2
    (iSup_le fun k ↦ Measurable.comap_le ?_)
  simp only [marksIn_sub_eq hN Y (A k) hst]
  exact (measurable_marksIn_uncurry (hA k)).comp (comap_measurable _)

/-- **A thinned Poisson process is a Poisson process.** Let `N` be a Poisson process of rate `r` and
`Y 0, Y 1, …` i.i.d. marks which are independent of `N` (of the whole path). For a measurable set
`A` of marks, the number of the first `N t` marks in `A` is a Poisson process in `t`, of rate `p·r`
with `p = P(Y 0 ∈ A)`. -/
theorem _root_.MathFinLib.IsPoissonProcess.isPoissonProcess_marksIn (hN : IsPoissonProcess N r μ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ Y i ω) μ) (hA : MeasurableSet A) :
    IsPoissonProcess (fun t ω ↦ marksIn Y A (N t ω) ω)
      ((μ (Y 0 ⁻¹' A)).toNNReal * r) μ := by
  have := hind.isProbabilityMeasure
  refine ⟨fun t ↦ ?_, fun ω ↦ ?_, fun ω s t hst ↦ ?_, fun ω t ↦ ?_, ?_, fun s t hst ↦ ?_⟩
  · exact (measurable_marksIn_uncurry hA).comp
      ((hN.measurable t).prodMk (measurable_pi_iff.2 hY))
  · simp [hN.zero, marksIn]
  · have h : N t ω = N s ω + (N t ω - N s ω) := (Nat.add_sub_cancel' (hN.mono ω hst)).symm
    change marksIn Y A (N s ω) ω ≤ marksIn Y A (N t ω) ω
    rw [h, marksIn_add]
    exact Nat.le_add_right _ _
  · exact (continuous_of_discreteTopology
      (f := fun n ↦ marksIn Y A n ω)).continuousAt.comp_continuousWithinAt
        (hN.rightCont ω t)
  · refine hasIndepIncrements_of_indep_past (hN.markFiltration hY)
      (measurable_marksIn_markFiltration hN hY hA) fun s t hst ↦ ?_
    exact indep_of_indep_of_le_left (indep_marksIn_sub hN hY hind hid hNY (A := fun _ : Unit ↦ A)
      (fun _ ↦ hA) hst) (le_iSup (fun _ : Unit ↦ MeasurableSpace.comap (fun ω ↦
        marksIn Y A (N t ω) ω - marksIn Y A (N s ω) ω) _) ())
  · obtain ⟨h1, h2, h3⟩ := hN.iIndepFun_marks_restart hY hind hid hNY hst
    have hm (i : ℕ) : Measurable fun ω ↦ Y (N s ω + i) ω :=
      (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ Y (p.1 + i) p.2)
        fun n ↦ hY (n + i)).comp ((hN.measurable s).prodMk measurable_id)
    have h4 := (thinned_streams_of_iid_marks hA
      ⟨((hN.measurable t).sub (hN.measurable s)).aemeasurable, hN.map_increment hst⟩ hm h1
      (fun i ↦ (h2 i).identDistrib (h2 0)) h3).1
    simp only [marksIn_sub_eq hN Y A hst]
    refine h4.trans ?_
    rw [← Measure.map_apply (hm 0) hA, (h2 0).map_eq, Measure.map_apply (hY 0) hA, mul_assoc]

/-- **The thinned streams of a Poisson process are independent as processes.** Let `N` be a Poisson
process and `Y 0, Y 1, …` i.i.d. marks which are independent of `N` (of the whole path). For any
family of pairwise disjoint measurable sets `A k` of marks, the processes which count the marks in
the `A k` are independent: the σ-algebras of the whole paths are independent. Each of them is a
Poisson process (`IsPoissonProcess.isPoissonProcess_marksIn`). -/
theorem _root_.MathFinLib.IsPoissonProcess.iIndepFun_marksIn (hN : IsPoissonProcess N r μ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ Y i ω) μ) {κ : Type*} {A : κ → Set α}
    (hA : ∀ k, MeasurableSet (A k)) (hdisj : Pairwise (onFun Disjoint A)) :
    iIndepFun (fun k ω t ↦ marksIn Y (A k) (N t ω) ω) μ := by
  have := hind.isProbabilityMeasure
  have hM (k : κ) := hN.isPoissonProcess_marksIn hY hind hid hNY (hA k)
  rw [iIndepFun_iff_iIndep]
  have h1 (k : κ) : MeasurableSpace.comap
        (fun ω (t : ℝ≥0) ↦ marksIn Y (A k) (N t ω) ω) MeasurableSpace.pi
      = ⨆ t : ℝ≥0, MeasurableSpace.comap
        (fun ω ↦ marksIn Y (A k) (N t ω) ω) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  rw [show (fun k ↦ MeasurableSpace.comap
    (fun ω (t : ℝ≥0) ↦ marksIn Y (A k) (N t ω) ω) _) = _ from funext h1]
  refine iIndep_iSup_of_increments (𝓕 := hN.markFiltration hY) (𝒟 := fun k s t ↦
    MeasurableSpace.comap (fun ω ↦ marksIn Y (A k) (N t ω) ω - marksIn Y (A k) (N s ω) ω)
      inferInstance) (fun k ↦ ?_) (fun k t ↦ ?_) (fun k s t ↦ ?_) (fun k s t hst ↦ ?_)
    (fun s t hst ↦ ?_)
    fun s t hst ↦ indep_marksIn_sub hN hY hind hid hNY hA hst
  · simp only [bot_eq_zero, (hM k).zero]
    exact MeasurableSpace.comap_const _
  · exact (measurable_marksIn_markFiltration hN hY (hA k) t).comap_le
  · exact (((hM k).measurable t).sub ((hM k).measurable s)).comap_le
  · refine Measurable.comap_le ?_
    have h2 : (fun ω ↦ marksIn Y (A k) (N t ω) ω) = fun ω ↦ marksIn Y (A k) (N s ω) ω
        + (marksIn Y (A k) (N t ω) ω - marksIn Y (A k) (N s ω) ω) :=
      funext fun ω ↦ (Nat.add_sub_cancel' ((hM k).mono ω hst)).symm
    rw [h2]
    exact ((comap_measurable _).mono le_sup_left le_rfl).add
      ((comap_measurable _).mono le_sup_right le_rfl)
  · obtain ⟨h2, h3, h4⟩ := hN.iIndepFun_marks_restart hY hind hid hNY hst
    have hm (i : ℕ) : Measurable fun ω ↦ Y (N s ω + i) ω :=
      (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ Y (p.1 + i) p.2)
        fun n ↦ hY (n + i)).comp ((hN.measurable s).prodMk measurable_id)
    have h5 := PoissonThinning.iIndepFun_marksIn hA hdisj
      ⟨((hN.measurable t).sub (hN.measurable s)).aemeasurable, hN.map_increment hst⟩ hm h2
      (fun i ↦ (h3 i).identDistrib (h3 0)) h4
    simp only [marksIn_sub_eq hN Y _ hst]
    exact (iIndepFun_iff_iIndep _ _ _).1 h5

/-- **The two streams of a Poisson process are independent Poisson processes** (Theorem 3.3.10 for
processes). Let `N` be a Poisson process of rate `r`, let `Y 0, Y 1, …` be i.i.d. marks which are
independent of `N` (of the whole path), and let `A` be a measurable set of marks with
`p = P(Y 0 ∈ A)`. Then the events with a mark in `A` and the events with a mark in `Aᶜ` are counted
by Poisson processes of rates `p·r` and `(1 − p)·r`, and the two processes are independent. -/
theorem _root_.MathFinLib.IsPoissonProcess.thinned_streams (hN : IsPoissonProcess N r μ)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hNY : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ Y i ω) μ) (hA : MeasurableSet A) :
    IsPoissonProcess (fun t ω ↦ marksIn Y A (N t ω) ω)
        ((μ (Y 0 ⁻¹' A)).toNNReal * r) μ ∧
      IsPoissonProcess (fun t ω ↦ marksIn Y Aᶜ (N t ω) ω)
        ((1 - (μ (Y 0 ⁻¹' A)).toNNReal) * r) μ ∧
      IndepFun (fun ω t ↦ marksIn Y A (N t ω) ω)
        (fun ω t ↦ marksIn Y Aᶜ (N t ω) ω) μ := by
  have := hind.isProbabilityMeasure
  refine ⟨hN.isPoissonProcess_marksIn hY hind hid hNY hA, ?_, ?_⟩
  · have h := hN.isPoissonProcess_marksIn hY hind hid hNY hA.compl
    rwa [preimage_compl, prob_compl_eq_one_sub (hY 0 hA), ENNReal.toNNReal_sub (measure_ne_top _ _),
      ENNReal.toNNReal_one] at h
  · have h := hN.iIndepFun_marksIn hY hind hid hNY (A := fun b : Bool ↦ bif b then A else Aᶜ)
      (by rintro (_ | _); exacts [hA.compl, hA]) (by
        rintro (_ | _) (_ | _) h
        exacts [absurd rfl h, disjoint_compl_left, disjoint_compl_right, absurd rfl h])
    exact h.indepFun (i := true) (j := false) (by simp)

/-- **Thinning an arrival-time construction, as processes.** Let `ξ` be i.i.d. `Exp(r)` interarrival
times, `r > 0`, `N` the count of their arrivals (`IsArrivalCount`) and `Y` i.i.d. marks independent
of `ξ`. Let `A` be a measurable set of marks and `p = P(Y 0 ∈ A)`. Then there are independent
Poisson processes of rates `p·r` and `(1 − p)·r` which are almost surely equal, for all times at
once, to the counts of the events with a mark in `A` and with a mark in `Aᶜ`. -/
theorem exists_thinned_streams_of_arrival_times (hr : 0 < r) {ξ : ℕ → Ω → ℝ}
    (hξlaw : ∀ i, HasLaw (ξ i) (expMeasure r) μ) (hξind : iIndepFun ξ μ)
    (hN : IsArrivalCount ξ N μ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hξY : IndepFun (fun ω i ↦ ξ i ω) (fun ω i ↦ Y i ω) μ) (hA : MeasurableSet A) :
    ∃ K₁ K₂ : ℝ≥0 → Ω → ℕ, IsPoissonProcess K₁ ((μ (Y 0 ⁻¹' A)).toNNReal * r) μ ∧
      IsPoissonProcess K₂ ((1 - (μ (Y 0 ⁻¹' A)).toNNReal) * r) μ ∧
      IndepFun (fun ω t ↦ K₁ t ω) (fun ω t ↦ K₂ t ω) μ ∧
      ∀ᵐ ω ∂μ, ∀ t, marksIn Y A (N t ω) ω = K₁ t ω ∧ marksIn Y Aᶜ (N t ω) ω = K₂ t ω := by
  obtain ⟨K, hK, hNK⟩ := hN.exists_isPoissonProcess hr hξind hξlaw
  obtain ⟨h1, h2, h3⟩ := hK.thinned_streams hY hind hid
    ((hN.indepFun_path hξY).congr (hNK.mono fun ω h ↦ funext h) .rfl) hA
  exact ⟨_, _, h1, h2, h3, hNK.mono fun ω h t ↦ by rw [h]; exact ⟨rfl, rfl⟩⟩

/-- **Thinning an arrival-time construction (Theorem 3.3.10 at a fixed time).** Let `ξ` be i.i.d.
`Exp(r)` interarrival times, `r > 0`, `N` the count of their arrivals (`IsArrivalCount`) and `Y`
i.i.d. marks independent of `ξ`. Then at every time `t` the numbers of the first `N t` marks in `A`
and in `Aᶜ`, the type-one and type-two counts by time `t`, are independent, with laws
`Poisson(p·r·t)` and `Poisson((1 − p)·r·t)`, where `p = P(Y 0 ∈ A)`: they are the values at `t` of
two independent Poisson processes (`exists_thinned_streams_of_arrival_times`). -/
theorem thinned_streams_of_arrival_times (hr : 0 < r) {ξ : ℕ → Ω → ℝ}
    (hξlaw : ∀ i, HasLaw (ξ i) (expMeasure r) μ) (hξind : iIndepFun ξ μ)
    (hN : IsArrivalCount ξ N μ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hξY : IndepFun (fun ω i ↦ ξ i ω) (fun ω i ↦ Y i ω) μ) (hA : MeasurableSet A) (t : ℝ≥0) :
    μ.map (fun ω ↦ marksIn Y A (N t ω) ω)
        = poissonMeasure ((μ (Y 0 ⁻¹' A)).toNNReal * (r * t)) ∧
      μ.map (fun ω ↦ marksIn Y Aᶜ (N t ω) ω)
        = poissonMeasure ((1 - (μ (Y 0 ⁻¹' A)).toNNReal) * (r * t)) ∧
      IndepFun (fun ω ↦ marksIn Y A (N t ω) ω) (fun ω ↦ marksIn Y Aᶜ (N t ω) ω) μ := by
  obtain ⟨K₁, K₂, h1, h2, h3, h⟩ :=
    exists_thinned_streams_of_arrival_times hr hξlaw hξind hN hY hind hid hξY hA
  have h4 : (fun ω ↦ marksIn Y A (N t ω) ω) =ᵐ[μ] K₁ t := h.mono fun ω h ↦ (h t).1
  have h5 : (fun ω ↦ marksIn Y Aᶜ (N t ω) ω) =ᵐ[μ] K₂ t := h.mono fun ω h ↦ (h t).2
  refine ⟨(Measure.map_congr h4).trans ?_, (Measure.map_congr h5).trans ?_, ?_⟩
  · simpa [h1.zero, mul_assoc] using h1.map_increment (zero_le (a := t))
  · simpa [h2.zero, mul_assoc] using h2.map_increment (zero_le (a := t))
  · exact (h3.comp (measurable_pi_apply t) (measurable_pi_apply t)).congr h4.symm h5.symm

end Process

end PoissonThinning

end MathFinLib
