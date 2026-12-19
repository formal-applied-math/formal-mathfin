/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Choice.Performance.LabelUniqueness
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Purged train/test interval disjointness

López de Prado (*Advances in Financial Machine Learning*, ch. 7) purges a
training interval `[t0 i, t1 i]` from a cross-validation fold whenever it
overlaps a test interval `[t0' j, t1' j]`: it starts inside the test interval,
ends inside it, or envelops it. This file states that three-way overlap
predicate literally as given (for times in any linear order) and proves the
combinatorial payoff: any training interval surviving purging against every
test interval is genuinely disjoint from each of them, and in fact ends
strictly before it starts or starts strictly after it ends.

**Why purging works.** When each label is a measurable function of the increments
of a pre-Brownian motion over its own nonempty span (`IsSpanLabel`), a surviving training
label and any test label sit on separated spans, so the weak Markov property of
Brownian motion (`IsPreBrownianReal.indepFun_shift`: the increments after a time are
independent of the path before it) makes them independent
(`indepFun_of_purged`): no single test label carries information about a surviving
training label. The joint statement, `indep_iSup_of_purged`, is at the σ-algebra level: the
σ-algebra of any set of surviving training labels is independent of that of all test labels,
even though test spans can lie on both sides of a training span (the increments inside the
two groups of spans are jointly Gaussian and uncorrelated). On the sample-weight side,
a surviving label's uniqueness (`Choice/Performance/LabelUniqueness.lean`) is the same
whether computed on the training sample alone or on the pooled sample
(`uniqueness_pooled_eq_of_purged`).

## Main definitions

* `overlapsTest`: the purge trigger, training interval `i` starts inside, ends inside, or
  envelops test interval `j`.
* `IsSpanLabel`: a label determined by the increments of `X` over a span `[a, b]`.

## Main results

* `overlapsTest_of_mem_of_mem`: if some point lies in both a training and a test
  interval, the overlap predicate holds between them (the interval-arithmetic
  heart of the result).
* `purged_disjoint`: a training interval `i` purging leaves untouched (no
  test interval triggers the overlap predicate against it) is disjoint from
  every test interval.
* `lt_or_lt_of_not_overlapsTest`: for nonempty spans, surviving purging means the
  two spans are strictly separated.
* `IsSpanLabel.indepFun_of_le`, `indepFun_of_purged`: labels determined by
  the increments of a pre-Brownian motion over separated spans are independent; after
  purging, every test label is independent of every surviving training label.
* `indep_iSup_of_purged`: after purging, `σ(surviving training labels)` is independent of
  `σ(test labels)`.
* `uniqueness_pooled_eq_of_purged`: purging keeps test labels out of a surviving training
  label's uniqueness.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.1
* [López de Prado, *Advances in Financial Machine Learning*][LopezDePrado2018], ch. 7, §7.4

## Tags

purged cross-validation, overlapping labels, information leakage, weak Markov property,
López de Prado, time series validation, MSC 60J65, MSC 62M10, JEL C58
-/

@[expose] public section

namespace MathFinLib

variable {ι κ T : Type*} [LinearOrder T]

/-- The purge-trigger predicate: training interval `i` starts inside, ends
inside, or envelops test interval `j`. -/
def overlapsTest (lo hi : ι → T) (lo' hi' : κ → T) (i : ι) (j : κ) : Prop :=
  (lo' j ≤ lo i ∧ lo i ≤ hi' j) ∨ (lo' j ≤ hi i ∧ hi i ≤ hi' j) ∨ (lo i ≤ lo' j ∧ hi' j ≤ hi i)

/-- If a point lies in both intervals, the overlap predicate holds between
them: comparing `lo' j` with `lo i`, and then `hi i` with `hi' j`, picks which
of the three overlap cases applies. -/
theorem overlapsTest_of_mem_of_mem (lo hi : ι → T) (lo' hi' : κ → T) {i : ι} {j : κ} {t : T}
    (ht : t ∈ Set.Icc (lo i) (hi i)) (ht' : t ∈ Set.Icc (lo' j) (hi' j)) :
    overlapsTest lo hi lo' hi' i j := by
  obtain ⟨hlo, hhi⟩ := ht
  obtain ⟨hlo', hhi'⟩ := ht'
  rcases le_total (lo' j) (lo i) with h1 | h1
  · exact Or.inl ⟨h1, hlo.trans hhi'⟩
  · rcases le_total (hi i) (hi' j) with h2 | h2
    · exact Or.inr (Or.inl ⟨hlo'.trans hhi, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- The disjointness invariant: a training interval `i` that no test interval
`j` triggers the purge predicate on is disjoint from every test interval. -/
theorem purged_disjoint (lo hi : ι → T) (lo' hi' : κ → T) {i : ι}
    (hret : ∀ j, ¬ overlapsTest lo hi lo' hi' i j) (j : κ) :
    Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo' j) (hi' j)) := by
  rw [Set.disjoint_left]
  intro t ht ht'
  exact hret j (overlapsTest_of_mem_of_mem lo hi lo' hi' ht ht')

/-- **Surviving purging separates the spans strictly**: if training span `[lo i, hi i]` and
test span `[lo' j, hi' j]` are nonempty and do not trigger the overlap predicate, one ends
strictly before the other starts. (Otherwise `max (lo i) (lo' j)` lies in both.) -/
theorem lt_or_lt_of_not_overlapsTest {lo hi : ι → T} {lo' hi' : κ → T} {i : ι} {j : κ}
    (hspan : lo i ≤ hi i) (hspan' : lo' j ≤ hi' j) (h : ¬ overlapsTest lo hi lo' hi' i j) :
    hi i < lo' j ∨ hi' j < lo i := by
  by_contra! hc
  exact h (overlapsTest_of_mem_of_mem lo hi lo' hi' (t := max (lo i) (lo' j))
    ⟨le_max_left _ _, max_le hspan hc.1⟩ ⟨le_max_right _ _, max_le hc.2 hspan'⟩)

/-- **Purging keeps test labels out of a surviving training label's uniqueness.** If training
label `i` survives purging against every test label, then at every time `t` of its span no test
label is active, so its uniqueness computed on the pooled sample (training ⊕ test) equals its
uniqueness computed on the training sample alone. -/
theorem uniqueness_pooled_eq_of_purged [Fintype ι] [Fintype κ] (lo hi : ι → ℝ)
    (lo' hi' : κ → ℝ) {i : ι} (hret : ∀ j, ¬ overlapsTest lo hi lo' hi' i j) {t : ℝ}
    (ht : t ∈ Set.Icc (lo i) (hi i)) :
    labelUniqueness (Sum.elim lo lo') (Sum.elim hi hi') t (Sum.inl i)
      = labelUniqueness lo hi t i := by
  have h0 : concurrency lo' hi' t = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      ite_eq_right fun ht' ↦ hret j (overlapsTest_of_mem_of_mem lo hi lo' hi' ht ht')
  unfold labelUniqueness
  rw [concurrency_sumElim, h0, add_zero]
  rfl

section Brownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω E E' : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace E] [MeasurableSpace E']

/-- A label **determined by the increments of `X` over its span `[a, b]`**: a measurable
function of the increment family `(X u - X s)_{s, u ∈ [a, b]}`. For instance, with `X` the
log-price, López de Prado's fixed-horizon label (the sign of the return `X b - X a` over the
span) is of this form. -/
def IsSpanLabel (X : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (L : Ω → E) : Prop :=
  ∃ F : (Set.Icc a b × Set.Icc a b → ℝ) → E, Measurable F ∧
    L = fun ω ↦ F fun p ↦ X p.2 ω - X p.1 ω

/-- **Labels on ordered spans of a pre-Brownian motion are independent.** If `L` is determined
by the increments of `B` over `[a, b]`, `L'` by those over `[c, d]`, and `b ≤ c`, then `L` and
`L'` are independent: `L` is a measurable function of the path up to time `c`, `L'` of the
increments after `c`, and these are independent by the weak Markov property
`IsPreBrownianReal.indepFun_shift`. -/
theorem IsSpanLabel.indepFun_of_le {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {a b c d : ℝ≥0} (hbc : b ≤ c) {L : Ω → E} {L' : Ω → E'}
    (hL : IsSpanLabel B a b L) (hL' : IsSpanLabel B c d L') :
    IndepFun L L' P := by
  obtain ⟨F, hF, rfl⟩ := hL
  obtain ⟨G, hG, rfl⟩ := hL'
  have hφ : Measurable fun x : Set.Iic c → ℝ ↦
      F fun p : Set.Icc a b × Set.Icc a b ↦
        x ⟨p.2, p.2.2.2.trans hbc⟩ - x ⟨p.1, p.1.2.2.trans hbc⟩ :=
    hF.comp (.of_eval fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hψ : Measurable fun y : ℝ≥0 → ℝ ↦
      G fun p : Set.Icc c d × Set.Icc c d ↦ y (p.2 - c) - y (p.1 - c) :=
    hG.comp (.of_eval fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
  refine ((hB.indepFun_shift c).symm.comp hφ hψ).congr (ae_of_all _ fun ω ↦ rfl)
    (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_apply]
  congr 1
  funext p
  rw [add_tsub_cancel_of_le p.2.2.1, add_tsub_cancel_of_le p.1.2.1]
  abel

/-- **After purging, test labels are independent of surviving training labels.** Let every
label be determined by the increments of a pre-Brownian motion `B` over its own nonempty span
(`IsSpanLabel`). If training label `i` survives purging — no test span triggers the overlap
predicate against it — then it is independent of every test label `j`. The spans are strictly
separated (`lt_or_lt_of_not_overlapsTest`), and `IsSpanLabel.indepFun_of_le` applies in
whichever order they come. -/
theorem indepFun_of_purged {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {lo hi : ι → ℝ≥0} {lo' hi' : κ → ℝ≥0} (hspan : ∀ i, lo i ≤ hi i)
    (hspan' : ∀ j, lo' j ≤ hi' j) {L : ι → Ω → E} {L' : κ → Ω → E'}
    (hL : ∀ i, IsSpanLabel B (lo i) (hi i) (L i))
    (hL' : ∀ j, IsSpanLabel B (lo' j) (hi' j) (L' j)) {i : ι}
    (hret : ∀ j, ¬ overlapsTest lo hi lo' hi' i j) (j : κ) :
    IndepFun (L i) (L' j) P := by
  rcases lt_or_lt_of_not_overlapsTest (hspan i) (hspan' j) (hret j) with h | h
  · exact (hL i).indepFun_of_le hB h.le (hL' j)
  · exact ((hL' j).indepFun_of_le hB h.le (hL i)).symm

/-- **After purging, the σ-algebra of the surviving training labels is independent of that of the
test labels.** Let every label be determined by the increments of a pre-Brownian motion `B`
over its own nonempty span (`IsSpanLabel`), and let `S` be a set of training labels that
survive purging against every test label. Then `σ(Lᵢ, i ∈ S)` is independent of `σ(L'ⱼ, j)`.

Test spans may lie on both sides of a surviving training span, and different training spans on
different sides of the same test span, so the weak Markov property at one time does not suffice.
Instead all the increments inside the surviving training spans and all those inside the test
spans form one Gaussian family, and increments over disjoint windows are uncorrelated
(`min u u' − min u s' − min s u' + min s s' = 0` for separated windows), so the two groups
are independent (`IsGaussianProcess.indepFun_of_covariance_eq_zero`). `indepFun_of_purged` is
the pairwise instance. The training side is stated over the set `S` of survivors, whatever its
cardinality. -/
theorem indep_iSup_of_purged {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {lo hi : ι → ℝ≥0} {lo' hi' : κ → ℝ≥0} (hspan : ∀ i, lo i ≤ hi i)
    (hspan' : ∀ j, lo' j ≤ hi' j) {L : ι → Ω → E} {L' : κ → Ω → E'}
    (hL : ∀ i, IsSpanLabel B (lo i) (hi i) (L i))
    (hL' : ∀ j, IsSpanLabel B (lo' j) (hi' j) (L' j)) {S : Set ι}
    (hS : ∀ i ∈ S, ∀ j, ¬ overlapsTest lo hi lo' hi' i j) :
    Indep (⨆ i ∈ S, MeasurableSpace.comap (L i) ‹MeasurableSpace E›)
      (⨆ j, MeasurableSpace.comap (L' j) ‹MeasurableSpace E'›) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let X : (Σ i : S, Set.Icc (lo i) (hi i) × Set.Icc (lo i) (hi i)) → Ω → ℝ :=
    fun p ω ↦ B p.2.2 ω - B p.2.1 ω
  let Y : (Σ j : κ, Set.Icc (lo' j) (hi' j) × Set.Icc (lo' j) (hi' j)) → Ω → ℝ :=
    fun q ω ↦ B q.2.2 ω - B q.2.1 ω
  have hm (t : ℝ≥0) : MemLp (B t) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hinc (u v : ℝ≥0) : ∃ I : Finset ℝ≥0, ∃ f : (I → ℝ) →L[ℝ] ℝ,
      ∀ ω, B u ω - B v ω = f (I.restrict (B · ω)) :=
    ⟨{u, v}, { toFun x := x ⟨u, by simp⟩ - x ⟨v, by simp⟩
               map_add' x y := by simp; abel
               map_smul' c x := by simp; ring }, by simp⟩
  have hG : IsGaussianProcess (Sum.elim X Y) P :=
    hB.isGaussianProcess.of_isGaussianProcess (by rintro (p | q) <;> exact hinc _ _)
  have hcov (p : Σ i : S, Set.Icc (lo i) (hi i) × Set.Icc (lo i) (hi i))
      (q : Σ j : κ, Set.Icc (lo' j) (hi' j) × Set.Icc (lo' j) (hi' j)) : cov[X p, Y q; P] = 0 := by
    obtain ⟨⟨i, hiS⟩, ⟨s, hs⟩, ⟨u, hu⟩⟩ := p
    obtain ⟨j, ⟨s', hs'⟩, ⟨u', hu'⟩⟩ := q
    change cov[fun ω ↦ B u ω - B s ω, fun ω ↦ B u' ω - B s' ω; P] = 0
    rw [covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _), hB.covariance_eval,
      hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
    have hl (a b : ℝ≥0) (h : a ≤ b) : min (a : ℝ) b = a := min_eq_left (NNReal.coe_le_coe.2 h)
    have hr (a b : ℝ≥0) (h : b ≤ a) : min (a : ℝ) b = b := min_eq_right (NNReal.coe_le_coe.2 h)
    try push_cast
    rcases lt_or_lt_of_not_overlapsTest (hspan i) (hspan' j) (hS i hiS j) with h | h
    · have hu_ := hu.2.trans_lt h
      have hs_ := hs.2.trans_lt h
      simp only [hl _ _ (hu_.le.trans hu'.1), hl _ _ (hu_.le.trans hs'.1),
        hl _ _ (hs_.le.trans hu'.1), hl _ _ (hs_.le.trans hs'.1)]
      ring
    · have hu_ := hu'.2.trans_lt h
      have hs_ := hs'.2.trans_lt h
      simp only [hr _ _ (hu_.le.trans hu.1), hr _ _ (hu_.le.trans hs.1),
        hr _ _ (hs_.le.trans hu.1), hr _ _ (hs_.le.trans hs.1)]
      ring
  have hind : IndepFun (fun ω p ↦ X p ω) (fun ω q ↦ Y q ω) P :=
    hG.indepFun_of_covariance_eq_zero (fun _ ↦ (hB.aemeasurable _).sub (hB.aemeasurable _))
      (fun _ ↦ (hB.aemeasurable _).sub (hB.aemeasurable _)) hcov
  rw [IndepFun_iff_Indep] at hind
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
  · refine iSup₂_le fun i hiS ↦ ?_
    obtain ⟨F, hF, hLi⟩ := hL i
    let G : ((Σ i : S, Set.Icc (lo i) (hi i) × Set.Icc (lo i) (hi i)) → ℝ) → E :=
      fun x ↦ F fun p ↦ x ⟨⟨i, hiS⟩, p⟩
    have hGm : Measurable G := hF.comp (.of_eval fun p ↦ measurable_pi_apply _)
    have : L i = G ∘ fun ω p ↦ X p ω := hLi
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hGm.comap_le
  · refine iSup_le fun j ↦ ?_
    obtain ⟨F, hF, hLj⟩ := hL' j
    let G : ((Σ j : κ, Set.Icc (lo' j) (hi' j) × Set.Icc (lo' j) (hi' j)) → ℝ) → E' :=
      fun x ↦ F fun p ↦ x ⟨j, p⟩
    have hGm : Measurable G := hF.comp (.of_eval fun p ↦ measurable_pi_apply _)
    have : L' j = G ∘ fun ω q ↦ Y q ω := hLj
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hGm.comap_le

end Brownian

end MathFinLib
