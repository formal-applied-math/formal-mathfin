/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# A process with independent increments from a convolution semigroup

A family of laws `μ : ℝ≥0 → Measure ℝ` with `μ 0 = δ₀` and `μ s ∗ μ t = μ (s + t)` is a convolution
semigroup (`IsConvolutionSemigroup`). The Kolmogorov extension theorem builds from it a process
`X` on the path space `ℝ≥0 → ℝ` whose increment `X_t − X_s` has the law `μ (t − s)` and which has
independent increments in Mathlib's sense (`exists_hasIndepIncrements`): a Lévy process in law.

The construction is the one `BrownianMotion` uses for pre-Brownian motion, with the covariance
`min s t` replaced by the semigroup. The finite-dimensional law at a finite set `I` of times is
`levyFDD μ I`, the image of the product of independent increments `μ (levyGap I s)`, one for each
`s ∈ I` with `levyGap I s` the distance from `s` to the previous point of `I` (or to `0`), under the
cumulative sum. A law on a finite-dimensional space is determined by its characteristic function;
`charFunDual_levyFDD` computes that of `levyFDD μ I` as a product, and the two facts the extension
needs follow from one cell lemma on products of the semigroup's characteristic functions
(`prod_charFun_cells`) together with the telescoping `∑ levyGap = b − a` over a cell:

* the family is projective (`map_restrict_levyFDD`), since the increments of a subset of times are
  sums of those of the larger set over disjoint cells, and the laws convolve to the semigroup's;
* the coordinate increments over a monotone sequence of times are independent with the laws
  `μ (tᵢ₊₁ − tᵢ)` (`charFunDual_map_increments`).

## Main definitions

* `IsConvolutionSemigroup μ`: probability laws with `μ 0 = δ₀` and `μ s ∗ μ t = μ (s + t)`.
* `levyGap I s`: the distance from `s` to the previous point of `I`, or to `0`.
* `levyFDD μ I`: the law of the values at the times `I` of a process with independent increments
  of laws `μ`.

## Main results

* `exists_hasIndepIncrements`: a convolution semigroup `μ` is the law of the increments of a
  process, vanishing at `0`, with independent increments in Mathlib's sense.
* `map_restrict_levyFDD`: the finite-dimensional laws are projective.

## References

* [K. Sato, *Lévy Processes and Infinitely Divisible Distributions*][Sato1999], Ch. 1
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004], Ch. 3

## Tags

convolution semigroup, Lévy process, independent increments, Kolmogorov extension, characteristic
function, MSC 60G51, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-- A **convolution semigroup** of laws on `ℝ`: probability measures `μ t` with `μ 0 = δ₀` and
`μ s ∗ μ t = μ (s + t)`. The laws of the increments `X_{s+t} − X_s` of a Lévy process form one. -/
structure IsConvolutionSemigroup (μ : ℝ≥0 → Measure ℝ) : Prop where
  /-- Each `μ t` is a probability measure. -/
  isProbabilityMeasure : ∀ t, IsProbabilityMeasure (μ t)
  /-- At time `0` the law is the point mass at `0`. -/
  zero : μ 0 = Measure.dirac 0
  /-- The laws convolve to the law at the summed time. -/
  conv : ∀ s t, μ s ∗ μ t = μ (s + t)

namespace IsConvolutionSemigroup

variable {μ : ℝ≥0 → Measure ℝ}

/-- The characteristic function of a convolution semigroup is multiplicative in time. -/
lemma charFun_add (h : IsConvolutionSemigroup μ) (s t : ℝ≥0) (x : ℝ) :
    charFun (μ (s + t)) x = charFun (μ s) x * charFun (μ t) x := by
  haveI := h.isProbabilityMeasure s
  haveI := h.isProbabilityMeasure t
  rw [← h.conv, charFun_conv]

/-- At time `0` the characteristic function is `1`. -/
lemma charFun_zero_time (h : IsConvolutionSemigroup μ) (x : ℝ) : charFun (μ 0) x = 1 := by
  rw [h.zero, charFun_dirac]
  simp

/-- At the point `0` the characteristic function is `1`. -/
lemma charFun_apply_zero (h : IsConvolutionSemigroup μ) (t : ℝ≥0) : charFun (μ t) 0 = 1 := by
  haveI := h.isProbabilityMeasure t
  simp [charFun_zero]

/-- A product of characteristic functions at one point is the characteristic function at the
summed time. -/
lemma prod_charFun (h : IsConvolutionSemigroup μ) {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0)
    (x : ℝ) : ∏ i ∈ s, charFun (μ (f i)) x = charFun (μ (∑ i ∈ s, f i)) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [h.charFun_zero_time]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, h.charFun_add, ih]

end IsConvolutionSemigroup

/-! ### Gaps between times -/

/-- The point of `I` just below `s`, or `0` if there is none. -/
noncomputable def levyPred (I : Finset ℝ≥0) (s : ℝ≥0) : ℝ≥0 := (I.filter (· < s)).sup id

/-- The distance from `s` to the previous point of `I`, or to `0` if there is none: the length of
the increment of a Lévy process that ends at the time `s` of `I`. -/
noncomputable def levyGap (I : Finset ℝ≥0) (s : ℝ≥0) : ℝ≥0 := s - levyPred I s

lemma levyPred_le (I : Finset ℝ≥0) (s : ℝ≥0) : levyPred I s ≤ s :=
  Finset.sup_le fun _ hx ↦ (mem_filter.1 hx).2.le

lemma le_levyPred {I : Finset ℝ≥0} {s x : ℝ≥0} (hx : x ∈ I) (hxs : x < s) : x ≤ levyPred I s :=
  Finset.le_sup (f := id) (mem_filter.2 ⟨hx, hxs⟩)

lemma levyPred_eq_zero_or (I : Finset ℝ≥0) (s : ℝ≥0) :
    levyPred I s = 0 ∨ levyPred I s ∈ I ∧ levyPred I s < s := by
  by_cases h : (I.filter (· < s)).Nonempty
  · obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup _ h id
    have : levyPred I s = x := hx'
    rw [this]
    exact Or.inr ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  · rw [not_nonempty_iff_eq_empty] at h
    exact Or.inl (by simp [levyPred, h])

/-- The gaps of a finite set of times add up to its largest element. -/
lemma sum_levyGap (K : Finset ℝ≥0) : ∑ s ∈ K, levyGap K s = K.sup id := by
  refine Finset.induction_on_max K (by simp) fun a s hs ih ↦ ?_
  · have ha : a ∉ s := fun h ↦ lt_irrefl _ (hs a h)
    have hle : s.sup id ≤ a := Finset.sup_le fun x hx ↦ (hs x hx).le
    have h1 : levyGap (insert a s) a = a - s.sup id := by
      have : (insert a s).filter (· < a) = s := by
        ext x
        simp only [mem_filter, mem_insert]
        exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa.ne, fun hx ↦ ⟨Or.inr hx, hs x hx⟩⟩
      unfold levyGap levyPred
      rw [this]
    have h2 : ∀ x ∈ s, levyGap (insert a s) x = levyGap s x := by
      intro x hx
      have : (insert a s).filter (· < x) = s.filter (· < x) := by
        ext y
        simp only [mem_filter, mem_insert]
        refine ⟨fun ⟨hy, hyx⟩ ↦ ⟨hy.resolve_left ?_, hyx⟩, fun ⟨hy, hyx⟩ ↦ ⟨Or.inr hy, hyx⟩⟩
        rintro rfl
        exact absurd (hs x hx) (not_lt.2 hyx.le)
      unfold levyGap levyPred
      rw [this]
    have h3 : (insert a s).sup id = a := by
      rw [Finset.sup_insert]
      exact sup_eq_left.2 hle
    rw [sum_insert ha, sum_congr rfl h2, ih, h1, h3]
    exact tsub_add_cancel_of_le hle

/-- The gaps of the points of `I` up to `b` add up to the largest of them. -/
lemma sum_levyGap_filter_le (I : Finset ℝ≥0) (b : ℝ≥0) :
    ∑ s ∈ I.filter (· ≤ b), levyGap I s = (I.filter (· ≤ b)).sup id := by
  rw [← sum_levyGap]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsb := (mem_filter.1 hs).2
  have : (I.filter (· ≤ b)).filter (· < s) = I.filter (· < s) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun ⟨⟨hy, _⟩, h⟩ ↦ ⟨hy, h⟩, fun ⟨hy, h⟩ ↦ ⟨⟨hy, h.le.trans hsb⟩, h⟩⟩
  unfold levyGap levyPred
  rw [this]

/-- **Telescoping over a cell**: the gaps of the points of `I` in `(a, b]` add up to `b - a`,
when `b ∈ I` and `a ∈ I` or `a = 0`. -/
lemma sum_levyGap_Ioc (I : Finset ℝ≥0) {a b : ℝ≥0} (ha : a = 0 ∨ a ∈ I) (hb : b ∈ I)
    (hab : a ≤ b) : ∑ s ∈ I.filter (fun s ↦ a < s ∧ s ≤ b), levyGap I s = b - a := by
  have hsplit : I.filter (· ≤ b) =
      I.filter (· ≤ a) ∪ I.filter (fun s ↦ a < s ∧ s ≤ b) := by
    ext s
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hs, hsb⟩
      by_cases hsa : s ≤ a
      · exact Or.inl ⟨hs, hsa⟩
      · exact Or.inr ⟨hs, not_le.1 hsa, hsb⟩
    · rintro (⟨hs, h⟩ | ⟨hs, _, h⟩)
      · exact ⟨hs, h.trans hab⟩
      · exact ⟨hs, h⟩
  have hdisj : Disjoint (I.filter (· ≤ a)) (I.filter (fun s ↦ a < s ∧ s ≤ b)) :=
    disjoint_left.2 fun s hs hs' ↦ absurd (mem_filter.1 hs).2 (not_le.2 (mem_filter.1 hs').2.1)
  have hb' : (I.filter (· ≤ b)).sup id = b :=
    le_antisymm (Finset.sup_le fun x hx ↦ (mem_filter.1 hx).2)
      (Finset.le_sup (f := id) (mem_filter.2 ⟨hb, le_rfl⟩))
  have ha' : (I.filter (· ≤ a)).sup id = a := by
    rcases ha with rfl | ha
    · exact le_antisymm (Finset.sup_le fun x hx ↦ (mem_filter.1 hx).2) bot_le
    · exact le_antisymm (Finset.sup_le fun x hx ↦ (mem_filter.1 hx).2)
        (Finset.le_sup (f := id) (mem_filter.2 ⟨ha, le_rfl⟩))
  have h1 := sum_levyGap_filter_le I b
  have h2 := sum_levyGap_filter_le I a
  rw [hb'] at h1
  rw [hsplit, sum_union hdisj, h2, ha'] at h1
  exact eq_tsub_of_add_eq ((add_comm _ _).trans h1)

/-! ### The cell lemma -/

/-- **Products of characteristic functions over a partition into cells.** If the points of `I` in
disjoint cells `(a i, b i]` carry the argument `ζ i`, and the points outside the cells carry `0`
(or are `0`), then the product of the characteristic functions `μ (levyGap I s)` at the points of
`I` is the product over the cells of those of the cell lengths `b i - a i`: the gaps in a cell add
up to its length (`sum_levyGap_Ioc`) and the characteristic functions multiply
(`IsConvolutionSemigroup.prod_charFun`). -/
lemma prod_charFun_cells {μ : ℝ≥0 → Measure ℝ} (h : IsConvolutionSemigroup μ) {κ : Type*}
    (I : Finset ℝ≥0) (K : Finset κ) (a b : κ → ℝ≥0) (ha : ∀ i ∈ K, a i = 0 ∨ a i ∈ I)
    (hb : ∀ i ∈ K, b i ∈ I) (hab : ∀ i ∈ K, a i ≤ b i)
    (hdisj : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ∀ s, a i < s → s ≤ b i → ¬(a j < s ∧ s ≤ b j))
    (ζ : κ → ℝ) (η : ℝ≥0 → ℝ)
    (hη : ∀ i ∈ K, ∀ s ∈ I, a i < s → s ≤ b i → η s = ζ i)
    (h0 : ∀ s ∈ I, (∀ i ∈ K, ¬(a i < s ∧ s ≤ b i)) → η s = 0 ∨ s = 0) :
    ∏ s ∈ I, charFun (μ (levyGap I s)) (η s) = ∏ i ∈ K, charFun (μ (b i - a i)) (ζ i) := by
  classical
  have hsub : K.biUnion (fun i ↦ I.filter (fun s ↦ a i < s ∧ s ≤ b i)) ⊆ I :=
    biUnion_subset.2 fun i _ ↦ filter_subset _ _
  have hpd : (K : Set κ).PairwiseDisjoint (fun i ↦ I.filter (fun s ↦ a i < s ∧ s ≤ b i)) := by
    intro i hi j hj hij
    refine disjoint_left.2 fun s hs hs' ↦ ?_
    have hs1 := (mem_filter.1 hs).2
    exact hdisj i hi j hj hij s hs1.1 hs1.2 (mem_filter.1 hs').2
  rw [← prod_sdiff hsub, prod_biUnion hpd]
  have hrest : ∏ s ∈ I \ K.biUnion (fun i ↦ I.filter (fun s ↦ a i < s ∧ s ≤ b i)),
      charFun (μ (levyGap I s)) (η s) = 1 := by
    refine prod_eq_one fun s hs ↦ ?_
    obtain ⟨hsI, hsK⟩ := mem_sdiff.1 hs
    rcases h0 s hsI fun i hi hc ↦ hsK (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hsI, hc⟩⟩) with
      h' | rfl
    · rw [h', h.charFun_apply_zero]
    · rw [levyGap, zero_tsub, h.charFun_zero_time]
  rw [hrest, one_mul]
  refine prod_congr rfl fun i hi ↦ ?_
  have hc : ∀ s ∈ I.filter (fun s ↦ a i < s ∧ s ≤ b i),
      charFun (μ (levyGap I s)) (η s) = charFun (μ (levyGap I s)) (ζ i) := fun s hs ↦ by
    rw [hη i hi s (mem_filter.1 hs).1 (mem_filter.1 hs).2.1 (mem_filter.1 hs).2.2]
  rw [prod_congr rfl hc, h.prod_charFun, sum_levyGap_Ioc I (ha i hi) (hb i hi) (hab i hi)]

/-! ### The finite-dimensional laws -/

/-- The independent increments over the finite set `I` of times: the product of the laws
`μ (levyGap I s)`, one for each `s ∈ I`. -/
noncomputable def levyIncrements (μ : ℝ≥0 → Measure ℝ) (I : Finset ℝ≥0) : Measure (I → ℝ) :=
  Measure.pi fun s : I ↦ μ (levyGap I s)

/-- The cumulative sum, which turns the increments at the times `I` into the values: the value at
`t` is the sum of the increments at the times `s ≤ t`. -/
noncomputable def levyCumsum (I : Finset ℝ≥0) : (I → ℝ) →L[ℝ] (I → ℝ) where
  toFun δ t := ∑ s ∈ univ.filter (· ≤ t), δ s
  map_add' x y := by
    funext t
    simp [sum_add_distrib]
  map_smul' c x := by
    funext t
    simp [mul_sum]
  cont := by fun_prop

lemma levyCumsum_apply (I : Finset ℝ≥0) (δ : I → ℝ) (t : I) :
    levyCumsum I δ t = ∑ s ∈ univ.filter (· ≤ t), δ s := rfl

/-- The **finite-dimensional law** at the finite set `I` of times of a process with independent
increments of laws `μ`: the image of the independent increments `levyIncrements μ I` under the
cumulative sum. -/
noncomputable def levyFDD (μ : ℝ≥0 → Measure ℝ) (I : Finset ℝ≥0) : Measure (I → ℝ) :=
  (levyIncrements μ I).map (levyCumsum I)

/-- The indicator of the times of `I` from `s` on: the cumulative sum of the increment at `s`. -/
noncomputable def levyTail (I : Finset ℝ≥0) (s : ℝ≥0) : I → ℝ := fun t ↦ if s ≤ t then 1 else 0

lemma levyCumsum_single (I : Finset ℝ≥0) (s : I) :
    levyCumsum I (Pi.single s 1) = levyTail I s := by
  funext t
  simp [levyCumsum_apply, levyTail, Finset.sum_pi_single']

lemma charFunDual_real (ν : Measure ℝ) (K : StrongDual ℝ ℝ) :
    charFunDual ν K = charFun ν (K 1) := by
  have hK (x : ℝ) : K x = K 1 * x := by
    have := K.map_smul x (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at this
    rw [this, mul_comm]
  rw [charFunDual_apply, charFun_apply_real]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  show Complex.exp (↑(K x) * Complex.I) = Complex.exp (↑(K 1) * ↑x * Complex.I)
  rw [hK x]
  push_cast
  ring_nf

lemma IsConvolutionSemigroup.isProbabilityMeasure_levyFDD {μ : ℝ≥0 → Measure ℝ}
    (h : IsConvolutionSemigroup μ) (I : Finset ℝ≥0) : IsProbabilityMeasure (levyFDD μ I) := by
  haveI : ∀ s : I, IsProbabilityMeasure (μ (levyGap I s)) := fun s ↦ h.isProbabilityMeasure _
  unfold levyFDD levyIncrements
  refine ⟨?_⟩
  rw [Measure.map_apply (levyCumsum I).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- **The characteristic function of the finite-dimensional law**: for `L` a continuous linear
functional of the values at the times `I`, `charFunDual (levyFDD μ I) L` is the product over
`s ∈ I` of the characteristic function of `μ (levyGap I s)` at the value of `L` on the indicator
of the times from `s` on. -/
lemma charFunDual_levyFDD {μ : ℝ≥0 → Measure ℝ} (h : IsConvolutionSemigroup μ) (I : Finset ℝ≥0)
    (L : StrongDual ℝ (I → ℝ)) :
    charFunDual (levyFDD μ I) L =
      ∏ s ∈ I, charFun (μ (levyGap I s)) (L (levyTail I s)) := by
  haveI : ∀ s : I, IsProbabilityMeasure (μ (levyGap I s)) := fun s ↦ h.isProbabilityMeasure _
  rw [levyFDD, charFunDual_map, levyIncrements, charFunDual_pi]
  refine Eq.trans ?_ (Finset.prod_coe_sort I fun s ↦
    charFun (μ (levyGap I s)) (L (levyTail I s)))
  refine prod_congr rfl fun s _ ↦ ?_
  rw [charFunDual_real]
  congr 1
  simp [levyCumsum_single]

/-! ### Projectivity -/

/-- The restriction of the values at the times `I` to those at the times `J ⊆ I`. -/
noncomputable def levyRestrict {I J : Finset ℝ≥0} (hJI : J ⊆ I) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j : J ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨j.1, hJI j.2⟩

lemma levyRestrict_levyTail {I J : Finset ℝ≥0} (hJI : J ⊆ I) (s : ℝ≥0) :
    levyRestrict hJI (levyTail I s) = levyTail J s := rfl

/-- **The finite-dimensional laws are projective**: the values of the process at the times of
`J ⊆ I` have the law `levyFDD μ J`. The increments of `J` are sums of those of `I` over disjoint
cells, and their laws convolve to those of `J` by the semigroup property. -/
theorem map_restrict_levyFDD {μ : ℝ≥0 → Measure ℝ} (h : IsConvolutionSemigroup μ)
    {I J : Finset ℝ≥0} (hJI : J ⊆ I) :
    (levyFDD μ I).map (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI) = levyFDD μ J := by
  haveI := h.isProbabilityMeasure_levyFDD I
  haveI := h.isProbabilityMeasure_levyFDD J
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hR : (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI : (I → ℝ) → (J → ℝ)) = ⇑(levyRestrict hJI) :=
    rfl
  rw [hR, charFunDual_map, charFunDual_levyFDD h, charFunDual_levyFDD h]
  simp only [ContinuousLinearMap.comp_apply, levyRestrict_levyTail]
  refine prod_charFun_cells h I J (levyPred J) id ?_ (fun v hv ↦ hJI hv) ?_ ?_
    (fun v ↦ L (levyTail J v)) (fun s ↦ L (levyTail J s)) ?_ ?_
  · exact fun v _ ↦ (levyPred_eq_zero_or J v).imp_right fun hp ↦ hJI hp.1
  · exact fun v _ ↦ levyPred_le J v
  · intro v hv w hw hvw s hvs hsv hws
    rcases lt_or_gt_of_ne hvw with hlt | hlt
    · exact absurd (lt_of_le_of_lt (le_levyPred hv hlt) hws.1) (not_lt.2 hsv)
    · exact absurd (lt_of_le_of_lt (le_levyPred hw hlt) hvs) (not_lt.2 hws.2)
  · intro v hv s _ hvs hsv
    show L (levyTail J s) = L (levyTail J v)
    congr 1
    funext j
    have : s ≤ j ↔ v ≤ j := by
      refine ⟨fun hsj ↦ ?_, fun hvj ↦ hsv.trans hvj⟩
      by_contra hvj
      exact absurd (hvs.trans_le hsj) (not_lt.2 (le_levyPred j.2 (not_le.1 hvj)))
    simp only [levyTail, this]
  · intro s _ hcov
    by_cases hs0 : s = 0
    · exact Or.inr hs0
    refine Or.inl ?_
    show L (levyTail J s) = 0
    have hnone : ∀ j ∈ J, ¬s ≤ j := by
      intro j hj hsj
      have hT : (J.filter (s ≤ ·)).Nonempty := ⟨j, mem_filter.2 ⟨hj, hsj⟩⟩
      set v := (J.filter (s ≤ ·)).min' hT
      have hvT : v ∈ J.filter (s ≤ ·) := min'_mem _ hT
      have hvJ := (mem_filter.1 hvT).1
      have hsv := (mem_filter.1 hvT).2
      refine hcov v hvJ ⟨?_, hsv⟩
      rcases levyPred_eq_zero_or J v with hp | ⟨hpJ, hpv⟩
      · rw [hp]
        exact pos_iff_ne_zero.2 hs0
      · by_contra hps
        exact absurd (min'_le _ _ (mem_filter.2 ⟨hpJ, not_lt.1 hps⟩)) (not_le.2 hpv)
    have : levyTail J s = 0 := by
      funext j
      simp [levyTail, hnone j j.2]
    rw [this, map_zero]

/-- The finite-dimensional laws form a projective family. -/
lemma IsConvolutionSemigroup.isProjectiveMeasureFamily {μ : ℝ≥0 → Measure ℝ}
    (h : IsConvolutionSemigroup μ) :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ ℝ) (levyFDD μ) :=
  fun _ _ hJI ↦ (map_restrict_levyFDD h hJI).symm

/-! ### The increments of the process -/

section Increments

variable {μ : ℝ≥0 → Measure ℝ} {P : Measure (ℝ≥0 → ℝ)}

/-- The values of the coordinate process at the times of a sequence, differenced. -/
def pathIncrements {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (ω : ℝ≥0 → ℝ) : Fin n → ℝ :=
  fun i ↦ ω (t i.succ) - ω (t i.castSucc)

lemma measurable_pathIncrements {n : ℕ} (t : Fin (n + 1) → ℝ≥0) :
    Measurable (pathIncrements t) :=
  measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- The indicator, as a real, of a cell `(a, b]`: for `a ≤ b` the difference of the indicators of
`s ≤ b` and `s ≤ a`. -/
lemma indicator_Ioc_real {a b : ℝ≥0} (hab : a ≤ b) (s : ℝ≥0) :
    ((if s ≤ b then (1 : ℝ) else 0) - if s ≤ a then 1 else 0)
      = if a < s ∧ s ≤ b then 1 else 0 := by
  by_cases h1 : s ≤ b <;> by_cases h2 : s ≤ a
  · simp [h1, h2, not_lt.2 h2]
  · simp [h1, h2, not_le.1 h2]
  · exact absurd (h2.trans hab) h1
  · simp [h1, h2]

/-- **The characteristic function of the increments of the process**: if the finite-dimensional
laws of `P` are `levyFDD μ`, the vector of increments over a monotone sequence of times has the
characteristic function `L ↦ ∏ᵢ φ_{μ (tᵢ₊₁ − tᵢ)}(L eᵢ)`. -/
lemma charFunDual_map_increments (h : IsConvolutionSemigroup μ)
    (hP : IsProjectiveLimit P (levyFDD μ)) {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    (L : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual (P.map (pathIncrements t)) L =
      ∏ i, charFun (μ (t i.succ - t i.castSucc)) (L (Pi.single i 1)) := by
  classical
  set I : Finset ℝ≥0 := univ.image t
  have hsucc : ∀ i : Fin n, t i.succ ∈ I := fun i ↦ mem_image_of_mem _ (mem_univ _)
  have hcast : ∀ i : Fin n, t i.castSucc ∈ I := fun i ↦ mem_image_of_mem _ (mem_univ _)
  let D' : (I → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨t i.succ, hsucc i⟩
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨t i.castSucc, hcast i⟩
  have hD : pathIncrements t = D' ∘ I.restrict := rfl
  rw [hD, ← Measure.map_map D'.continuous.measurable I.measurable_restrict, hP I,
    charFunDual_map, charFunDual_levyFDD h]
  have hDt : ∀ (s : ℝ≥0) (j : Fin n), D' (levyTail I s) j =
      if t j.castSucc < s ∧ s ≤ t j.succ then 1 else 0 := fun s j ↦
    indicator_Ioc_real (ht (Fin.castSucc_le_succ j)) s
  have hcell : ∀ (i j : Fin n) (s : ℝ≥0), t i.castSucc < s → s ≤ t i.succ → i ≠ j →
      ¬(t j.castSucc < s ∧ s ≤ t j.succ) := by
    intro i j s his hsi hij hjs
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : t i.succ ≤ t j.castSucc :=
        ht (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hlt)
      exact absurd (hsi.trans this) (not_le.2 hjs.1)
    · have : t j.succ ≤ t i.castSucc :=
        ht (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hlt)
      exact absurd (hjs.2.trans this) (not_le.2 his)
  refine Eq.trans ?_ (prod_charFun_cells h I univ (fun i ↦ t i.castSucc) (fun i ↦ t i.succ)
    (fun i _ ↦ Or.inr (hcast i)) (fun i _ ↦ hsucc i)
    (fun i _ ↦ ht (Fin.castSucc_le_succ i))
    (fun i _ j _ hij s his hsi ↦ hcell i j s his hsi hij)
    (fun i ↦ L (Pi.single i 1)) (fun s ↦ L (D' (levyTail I s))) ?_ ?_)
  · rfl
  · intro i _ s _ his hsi
    show L (D' (levyTail I s)) = L (Pi.single i 1)
    congr 1
    funext j
    rw [hDt]
    by_cases hij : j = i
    · subst hij
      simp [his, hsi]
    · simp [hij, hcell i j s his hsi (Ne.symm hij)]
  · intro s _ hno
    refine Or.inl ?_
    show L (D' (levyTail I s)) = 0
    have : D' (levyTail I s) = 0 := by
      funext j
      rw [hDt]
      simp [hno j (mem_univ _)]
    rw [this, map_zero]

/-- The characteristic function of one increment of the process. -/
lemma charFunDual_map_increment (h : IsConvolutionSemigroup μ)
    (hP : IsProjectiveLimit P (levyFDD μ)) {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    (i : Fin n) (K : StrongDual ℝ ℝ) :
    charFunDual (P.map fun ω ↦ ω (t i.succ) - ω (t i.castSucc)) K
      = charFun (μ (t i.succ - t i.castSucc)) (K 1) := by
  classical
  have hD : (fun ω : ℝ≥0 → ℝ ↦ ω (t i.succ) - ω (t i.castSucc))
      = ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) ∘ pathIncrements t := rfl
  rw [hD, ← Measure.map_map (ContinuousLinearMap.proj i).continuous.measurable
    (measurable_pathIncrements t), charFunDual_map, charFunDual_map_increments h hP ht,
    prod_eq_single i]
  · simp
  · intro j _ hji
    have : (K.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))
        (Pi.single j 1) = 0 := by
      simp [Pi.single_apply, hji.symm]
    rw [this, h.charFun_apply_zero]
  · simp

/-- **The law of an increment of the process** is `μ (t − s)`. -/
lemma map_increment (h : IsConvolutionSemigroup μ) [IsProbabilityMeasure P]
    (hP : IsProjectiveLimit P (levyFDD μ)) {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    (i : Fin n) :
    P.map (fun ω ↦ ω (t i.succ) - ω (t i.castSucc)) = μ (t i.succ - t i.castSucc) := by
  haveI := h.isProbabilityMeasure (t i.succ - t i.castSucc)
  refine Measure.ext_of_charFun (funext fun x ↦ ?_)
  have h1 := charFunDual_map_increment h hP ht i (x • ContinuousLinearMap.id ℝ ℝ)
  rw [charFunDual_real] at h1
  simpa using h1

/-- **The increments of the process over a monotone sequence of times are independent.** -/
lemma iIndepFun_increments (h : IsConvolutionSemigroup μ) [IsProbabilityMeasure P]
    (hP : IsProjectiveLimit P (levyFDD μ)) {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) (ω : ℝ≥0 → ℝ) ↦ ω (t i.succ) - ω (t i.castSucc)) P := by
  have hX : ∀ i : Fin n, AEMeasurable
      (fun ω : ℝ≥0 → ℝ ↦ ω (t i.succ) - ω (t i.castSucc)) P := fun i ↦
    (by fun_prop : Measurable fun ω : ℝ≥0 → ℝ ↦ ω (t i.succ) - ω (t i.castSucc)).aemeasurable
  refine (iIndepFun_iff_charFunDual_pi hX).2 fun L ↦ ?_
  refine (charFunDual_map_increments h hP ht L).trans (prod_congr rfl fun i _ ↦ ?_)
  refine Eq.trans ?_ (charFunDual_map_increment h hP ht i _).symm
  simp

end Increments

/-- **A convolution semigroup is the law of the increments of a process with independent
increments** (a Lévy process in law). On the path space `ℝ≥0 → ℝ` there is a probability measure
under which the coordinate process, started at `0` by subtracting its value at `0`, has independent
increments in Mathlib's sense, and whose increment over `[s, t]` has the law `μ (t - s)`. It is the
Kolmogorov extension of the finite-dimensional laws `levyFDD μ`, as for pre-Brownian motion in
`BrownianMotion`. -/
theorem exists_hasIndepIncrements {μ : ℝ≥0 → Measure ℝ} (h : IsConvolutionSemigroup μ) :
    ∃ P : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure P ∧
      HasIndepIncrements (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) ↦ ω t - ω 0) P ∧
      ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω : ℝ≥0 → ℝ ↦ ω t - ω s) (μ (t - s)) P := by
  haveI : ∀ I, IsProbabilityMeasure (levyFDD μ I) := fun I ↦ h.isProbabilityMeasure_levyFDD I
  obtain ⟨P, hPprob, hP⟩ : ∃ P : Measure (ℝ≥0 → ℝ),
      IsProbabilityMeasure P ∧ IsProjectiveLimit P (levyFDD μ) :=
    ⟨_, inferInstance, isProjectiveLimit_projectiveLimit h.isProjectiveMeasureFamily⟩
  refine ⟨P, hPprob, fun n t ht ↦ ?_, fun s t hst ↦ ?_⟩
  · have e : (fun (i : Fin n) (ω : ℝ≥0 → ℝ) ↦ (ω (t i.succ) - ω 0) - (ω (t i.castSucc) - ω 0))
        = fun i ω ↦ ω (t i.succ) - ω (t i.castSucc) := by
      funext i ω
      ring
    show iIndepFun (fun (i : Fin n) (ω : ℝ≥0 → ℝ) ↦
      (ω (t i.succ) - ω 0) - (ω (t i.castSucc) - ω 0)) P
    rw [e]
    exact iIndepFun_increments h hP ht
  · have hm : Monotone (![s, t] : Fin 2 → ℝ≥0) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]
    exact ⟨(by fun_prop : Measurable fun ω : ℝ≥0 → ℝ ↦ ω t - ω s).aemeasurable,
      map_increment h hP hm (0 : Fin 1)⟩

end MathFinLib
