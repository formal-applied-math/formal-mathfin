/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.AnalyticSelection
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import BrownianMotion.Choquet.Capacity

/-!
# Upper semianalytic functions, partial suprema and ε-optimal selections

The value function of a dynamic programme is a supremum `x ↦ sup {f (x, y) | (x, y) ∈ A}`. It need
not be Borel measurable if `f` and `A` are. It is *upper semianalytic*: the set where it exceeds a
level `c` is a projection, so it is analytic. The upper semianalytic functions are closed under all
operations of the programme, they are universally measurable, and the supremum has universally
measurable `ε`-optimal selections.

The definition is stated for functions with values in any ordered type, so it covers `EReal`,
`ℝ≥0∞` and `ℝ`. The domain `X` is any measurable space. The space `Y` over which the supremum is
taken is a standard Borel space.

Most closure properties have one proof. The hypograph `{(x, r) | r ≤ f x}` of an upper semianalytic
`f` is analytic. If `Φ x r` is monotone in `r`, then `Φ x (f x) > c` says that some `r ≤ f x` has
`Φ x r > c`, and this is a projection of an analytic set.

## Main definitions

* `IsUpperSemianalytic f`: the set `{f > c}` is analytic for every `c`.
* `IsUpperSemianalyticOn f A`: the set `{x ∈ A | f x > c}` is analytic for every `c`.
* `IsLowerSemianalytic f`: the set `{f < c}` is analytic for every `c`.
* `sectionSup f A x`: the supremum of `f (x, y)` over the `y` with `(x, y) ∈ A`.

## Main results

* `IsUpperSemianalytic.map`, `IsUpperSemianalytic.map₂`: monotone operations.
* `IsUpperSemianalytic.iSup`, `iInf`, `max`, `min`, `add`, `measurable_mul`, `comp_measurable`:
  closure properties.
* `IsUpperSemianalytic.measurable_universalCompletion`: universal measurability.
* `IsUpperSemianalyticOn.isUpperSemianalytic_sectionSup`: the partial supremum is upper
  semianalytic.
* `IsUpperSemianalyticOn.exists_selection_sectionSup`: a universally measurable `ε`-optimal
  selection, exact wherever the supremum is attained.
* `IsUpperSemianalyticOn.exists_selection_ge`: a selection above any universally measurable level.

## References

* [D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time
  Case*][BertsekasShreve1978], Lemma 7.30, Propositions 7.47 and 7.50. The book treats lower
  semianalytic functions and infima.

## Tags

semianalytic function, dynamic programming, value function, measurable selection, analytic set,
MSC 28B20, MSC 49L20
-/

@[expose] public section

open Set MathFinLib Filter
open scoped ENNReal

namespace MeasureTheory

variable {X X' Y R R' R₁ R₂ : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]

/-! ### Definition -/

/-- A function `f` is *upper semianalytic* if the set `{f > c}` is analytic for every `c`. -/
def IsUpperSemianalytic [LT R] (f : X → R) : Prop :=
  ∀ c, IsMeasurableAnalytic {x | c < f x}

/-- A function `f` is *upper semianalytic on* `A` if the set `{x ∈ A | f x > c}` is analytic for
every `c`. The values of `f` outside `A` do not matter. -/
def IsUpperSemianalyticOn [LT R] (f : X → R) (A : Set X) : Prop :=
  ∀ c, IsMeasurableAnalytic {x | x ∈ A ∧ c < f x}

@[simp]
theorem isUpperSemianalyticOn_univ [LT R] {f : X → R} :
    IsUpperSemianalyticOn f univ ↔ IsUpperSemianalytic f := by
  simp [IsUpperSemianalyticOn, IsUpperSemianalytic]

/-- An upper semianalytic function is upper semianalytic on every analytic set. -/
theorem IsUpperSemianalytic.isUpperSemianalyticOn [LT R] {f : X → R} (hf : IsUpperSemianalytic f)
    {A : Set X} (hA : IsMeasurableAnalytic A) : IsUpperSemianalyticOn f A :=
  fun c ↦ hA.inter (hf c)

/-- The restriction to a set, composed with a measurable map. -/
theorem IsUpperSemianalyticOn.comp_measurable [LT R] {f : X → R} {A : Set X}
    (hf : IsUpperSemianalyticOn f A) {φ : X' → X} (hφ : Measurable φ) :
    IsUpperSemianalyticOn (fun x ↦ f (φ x)) (φ ⁻¹' A) :=
  fun c ↦ (hf c).preimage hφ

/-- An upper semianalytic function composed with a measurable map is upper semianalytic. -/
theorem IsUpperSemianalytic.comp_measurable [LT R] {f : X → R} (hf : IsUpperSemianalytic f)
    {φ : X' → X} (hφ : Measurable φ) : IsUpperSemianalytic fun x ↦ f (φ x) :=
  fun c ↦ (hf c).preimage hφ

/-- A measurable function is upper semianalytic. -/
theorem _root_.Measurable.isUpperSemianalytic [LinearOrder R] [TopologicalSpace R]
    [OrderClosedTopology R] [MeasurableSpace R] [OpensMeasurableSpace R] {f : X → R}
    (hf : Measurable f) : IsUpperSemianalytic f :=
  fun _ ↦ (hf measurableSet_Ioi).isMeasurableAnalytic

/-- The indicator of an analytic set is upper semianalytic. -/
theorem IsMeasurableAnalytic.isUpperSemianalytic_indicator {A : Set X}
    (hA : IsMeasurableAnalytic A) : IsUpperSemianalytic (A.indicator (1 : X → ℝ≥0∞)) := by
  intro c
  rcases lt_or_ge c 1 with hc | hc
  · convert hA using 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx, hc]
  · convert MeasurableSet.empty.isMeasurableAnalytic using 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx, hc]

/-! ### Hypographs and monotone operations -/

section Hypograph

variable [LinearOrder R] [DenselyOrdered R] [TopologicalSpace R] [OrderTopology R] [PolishSpace R]
  [MeasurableSpace R] [BorelSpace R]

/-- The hypograph of an upper semianalytic function is analytic. -/
theorem IsUpperSemianalyticOn.isMeasurableAnalytic_hypograph {f : X → R} {A : Set X}
    (hA : IsMeasurableAnalytic A) (hf : IsUpperSemianalyticOn f A) :
    IsMeasurableAnalytic {p : X × R | p.1 ∈ A ∧ p.2 ≤ f p.1} := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense R
  have := hDc.to_subtype
  have h1 : {p : X × R | p.1 ∈ A ∧ p.2 ≤ f p.1} = Prod.fst ⁻¹' A ∩ ⋂ d : D,
      Prod.snd ⁻¹' Iic d.1 ∪ Prod.fst ⁻¹' {x | x ∈ A ∧ d.1 < f x} := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_union, mem_Iic]
    refine and_congr_right fun hx ↦ ⟨fun h d ↦ ?_, fun h ↦ ?_⟩
    · exact (le_or_gt r d).imp_right fun hd ↦ ⟨hx, hd.trans_le h⟩
    · by_contra! hlt
      obtain ⟨d, hdD, hfd, hdr⟩ := hD.exists_between hlt
      rcases h ⟨d, hdD⟩ with h2 | h2
      · exact h2.not_gt hdr
      · exact h2.2.not_gt hfd
  rw [h1]
  exact (hA.preimage measurable_fst).inter (.iInter fun d ↦
    (measurable_snd measurableSet_Iic).isMeasurableAnalytic.union ((hf d).preimage measurable_fst))

theorem IsUpperSemianalytic.isMeasurableAnalytic_hypograph {f : X → R}
    (hf : IsUpperSemianalytic f) : IsMeasurableAnalytic {p : X × R | p.2 ≤ f p.1} := by
  simpa using (isUpperSemianalyticOn_univ.2 hf).isMeasurableAnalytic_hypograph
    MeasurableSet.univ.isMeasurableAnalytic

variable [LinearOrder R'] [TopologicalSpace R'] [OrderClosedTopology R'] [MeasurableSpace R']
  [OpensMeasurableSpace R']

/-- If `Φ x r` is jointly measurable and monotone in `r`, then `x ↦ Φ x (f x)` is upper semianalytic
for every upper semianalytic `f`. -/
theorem IsUpperSemianalytic.map {f : X → R} (hf : IsUpperSemianalytic f) {Φ : X → R → R'}
    (hΦ : Measurable (Function.uncurry Φ)) (hmono : ∀ x, Monotone (Φ x)) :
    IsUpperSemianalytic fun x ↦ Φ x (f x) := by
  intro c
  convert (hf.isMeasurableAnalytic_hypograph.inter
    (hΦ (measurableSet_Ioi (a := c))).isMeasurableAnalytic).setOf_exists using 1
  ext x
  exact ⟨fun h ↦ ⟨f x, le_rfl, h⟩, fun ⟨r, hr, h⟩ ↦ lt_of_lt_of_le h (hmono x hr)⟩

theorem IsUpperSemianalytic.comp_monotone {f : X → R} (hf : IsUpperSemianalytic f) {φ : R → R'}
    (hφ : Monotone φ) (hφm : Measurable φ) : IsUpperSemianalytic fun x ↦ φ (f x) :=
  hf.map (Φ := fun _ ↦ φ) (hφm.comp measurable_snd) fun _ ↦ hφ

end Hypograph

section Map₂

variable [LinearOrder R₁] [DenselyOrdered R₁] [TopologicalSpace R₁] [OrderTopology R₁]
  [PolishSpace R₁] [MeasurableSpace R₁] [BorelSpace R₁]
  [LinearOrder R₂] [DenselyOrdered R₂] [TopologicalSpace R₂] [OrderTopology R₂]
  [PolishSpace R₂] [MeasurableSpace R₂] [BorelSpace R₂]
  [LinearOrder R'] [TopologicalSpace R'] [OrderClosedTopology R'] [MeasurableSpace R']
  [OpensMeasurableSpace R']

/-- A measurable operation that is monotone in both arguments preserves upper semianalytic
functions. -/
theorem IsUpperSemianalytic.map₂ {f : X → R₁} {g : X → R₂} (hf : IsUpperSemianalytic f)
    (hg : IsUpperSemianalytic g) {Φ : R₁ → R₂ → R'} (hΦ : Measurable (Function.uncurry Φ))
    (hmono : ∀ ⦃a a' b b'⦄, a ≤ a' → b ≤ b' → Φ a b ≤ Φ a' b') :
    IsUpperSemianalytic fun x ↦ Φ (f x) (g x) := by
  intro c
  have hF := hf.isMeasurableAnalytic_hypograph.preimage
    (f := fun p : X × (R₁ × R₂) ↦ (p.1, p.2.1)) (by fun_prop)
  have hG := hg.isMeasurableAnalytic_hypograph.preimage
    (f := fun p : X × (R₁ × R₂) ↦ (p.1, p.2.2)) (by fun_prop)
  convert ((hF.inter hG).inter (measurable_snd
    (hΦ (measurableSet_Ioi (a := c)))).isMeasurableAnalytic).setOf_exists using 1
  ext x
  exact ⟨fun h ↦ ⟨(f x, g x), ⟨le_rfl, le_rfl⟩, h⟩,
    fun ⟨r, ⟨h1, h2⟩, h⟩ ↦ lt_of_lt_of_le h (hmono h1 h2)⟩

end Map₂

/-! ### Closure properties -/

section Closure

variable {ι : Sort*} [Countable ι]

/-- A countable supremum of upper semianalytic functions is upper semianalytic. -/
theorem IsUpperSemianalytic.iSup [CompleteLinearOrder R] {f : ι → X → R}
    (hf : ∀ i, IsUpperSemianalytic (f i)) : IsUpperSemianalytic fun x ↦ ⨆ i, f i x := by
  intro c
  convert IsMeasurableAnalytic.iUnion fun i ↦ hf i c using 1
  ext x
  simp [lt_iSup_iff]

/-- A countable infimum of upper semianalytic functions is upper semianalytic. -/
theorem IsUpperSemianalytic.iInf [CompleteLinearOrder R] [DenselyOrdered R] [TopologicalSpace R]
    [OrderTopology R] [PolishSpace R] [MeasurableSpace R] [BorelSpace R] {f : ι → X → R}
    (hf : ∀ i, IsUpperSemianalytic (f i)) : IsUpperSemianalytic fun x ↦ ⨅ i, f i x := by
  intro c
  convert ((measurable_snd (measurableSet_Ioi (a := c))).isMeasurableAnalytic.inter
    (IsMeasurableAnalytic.iInter fun i ↦ (hf i).isMeasurableAnalytic_hypograph)).setOf_exists
      using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, mem_iInter]
  exact ⟨fun h ↦ ⟨_, h, iInf_le _⟩, fun ⟨r, hr, h⟩ ↦ hr.trans_le (le_iInf h)⟩

variable [LinearOrder R] [DenselyOrdered R] [TopologicalSpace R] [OrderTopology R] [PolishSpace R]
  [MeasurableSpace R] [BorelSpace R] {f g : X → R}

/-- The sum of two upper semianalytic functions is upper semianalytic. In `EReal` the sum
`⊥ + ⊤` is `⊥`, and no condition is needed. -/
theorem IsUpperSemianalytic.add [Add R] [AddLeftMono R] [AddRightMono R] [MeasurableAdd₂ R]
    (hf : IsUpperSemianalytic f) (hg : IsUpperSemianalytic g) :
    IsUpperSemianalytic fun x ↦ f x + g x :=
  hf.map₂ hg (measurable_fst.add measurable_snd) fun _ _ _ _ ↦ add_le_add

/-- An upper semianalytic function times a nonnegative measurable function is upper
semianalytic. -/
theorem IsUpperSemianalytic.measurable_mul [Mul R] [Zero R] [PosMulMono R] [MeasurableMul₂ R]
    {h : X → R} (hf : IsUpperSemianalytic f) (hh : Measurable h) (hh0 : ∀ x, 0 ≤ h x) :
    IsUpperSemianalytic fun x ↦ h x * f x :=
  hf.map (Φ := fun x r ↦ h x * r) ((hh.comp measurable_fst).mul measurable_snd)
    fun x _ _ hab ↦ mul_le_mul_of_nonneg_left hab (hh0 x)

end Closure

/-! ### Lower semianalytic functions -/

/-- A function `f` is *lower semianalytic* if the set `{f < c}` is analytic for every `c`. -/
def IsLowerSemianalytic [LT R] (f : X → R) : Prop :=
  ∀ c, IsMeasurableAnalytic {x | f x < c}

theorem isLowerSemianalytic_neg_iff {f : X → EReal} :
    IsLowerSemianalytic (fun x ↦ -f x) ↔ IsUpperSemianalytic f := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · simpa using h (-c)
  · simpa [EReal.neg_lt_comm] using h (-c)

theorem isUpperSemianalytic_neg_iff {f : X → EReal} :
    IsUpperSemianalytic (fun x ↦ -f x) ↔ IsLowerSemianalytic f := by
  simpa using (isLowerSemianalytic_neg_iff (f := fun x ↦ -f x)).symm

/-- A measurable antitone function of an upper semianalytic function is lower semianalytic. -/
theorem IsUpperSemianalytic.comp_antitone [LinearOrder R] [DenselyOrdered R] [TopologicalSpace R]
    [OrderTopology R] [PolishSpace R] [MeasurableSpace R] [BorelSpace R] [LinearOrder R']
    [TopologicalSpace R'] [OrderClosedTopology R'] [MeasurableSpace R'] [OpensMeasurableSpace R']
    {f : X → R} (hf : IsUpperSemianalytic f) {φ : R → R'} (hφ : Antitone φ) (hφm : Measurable φ) :
    IsLowerSemianalytic fun x ↦ φ (f x) := by
  intro c
  convert (hf.isMeasurableAnalytic_hypograph.inter
    ((hφm.comp measurable_snd) (measurableSet_Iio (a := c))).isMeasurableAnalytic).setOf_exists
      using 1
  ext x
  exact ⟨fun h ↦ ⟨f x, le_rfl, h⟩, fun ⟨r, hr, h⟩ ↦ lt_of_le_of_lt (hφ hr) h⟩

theorem IsLowerSemianalytic.coe_ennreal {f : X → ℝ≥0∞} (hf : IsLowerSemianalytic f) :
    IsLowerSemianalytic fun x ↦ (f x : EReal) := by
  intro c
  rcases le_or_gt c 0 with hc | hc
  · convert MeasurableSet.empty.isMeasurableAnalytic using 1
    ext x
    simpa using hc.trans (EReal.coe_ennreal_nonneg _)
  · lift c to ℝ≥0∞ using hc.le
    simpa using hf c

/-! ### Universal measurability -/

section Measurability

variable [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] {f : X → R}

/-- An upper semianalytic function is universally measurable. -/
theorem IsUpperSemianalytic.measurable_universalCompletion (hf : IsUpperSemianalytic f) :
    Measurable[universalCompletion X] f := by
  have h := fun c ↦ (hf c).measurableSet_universalCompletion
  let := universalCompletion X
  exact measurable_of_Ioi h

/-- An upper semianalytic function is measurable up to a null set, for every s-finite measure. -/
theorem IsUpperSemianalytic.aemeasurable_of_sFinite (hf : IsUpperSemianalytic f) (μ : Measure X)
    [SFinite μ] : AEMeasurable f μ := by
  have h := fun c ↦ IsMeasurableAnalytic.nullMeasurableSet (hf c) μ
  have h' : Measurable (α := NullMeasurableSpace X μ) f :=
    measurable_of_Ioi (δ := NullMeasurableSpace X μ) h
  exact NullMeasurable.aemeasurable h'

end Measurability

/-! ### Partial suprema -/

section Sup

variable [CompleteLinearOrder R]

/-- The partial supremum `sup {f (x, y) | (x, y) ∈ A}` over the section of `A` at `x`. It is `⊥` if
the section is empty. -/
noncomputable def sectionSup {X Y : Type*} (f : X × Y → R) (A : Set (X × Y)) (x : X) : R :=
  ⨆ (y) (_ : (x, y) ∈ A), f (x, y)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem lt_sectionSup_iff {f : X × Y → R} {A : Set (X × Y)} {x : X} {c : R} :
    c < sectionSup f A x ↔ ∃ y, (x, y) ∈ A ∧ c < f (x, y) := by
  simp [sectionSup, lt_iSup_iff]

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem le_sectionSup {f : X × Y → R} {A : Set (X × Y)} {x : X} {y : Y} (h : (x, y) ∈ A) :
    f (x, y) ≤ sectionSup f A x := le_iSup₂_of_le y h le_rfl

variable [StandardBorelSpace Y]

/-- **Partial supremum.** If `f` is upper semianalytic on `A ⊆ X × Y`, then
`x ↦ sup {f (x, y) | (x, y) ∈ A}` is upper semianalytic. -/
theorem IsUpperSemianalyticOn.isUpperSemianalytic_sectionSup {f : X × Y → R} {A : Set (X × Y)}
    (hf : IsUpperSemianalyticOn f A) : IsUpperSemianalytic (sectionSup f A) := by
  intro c
  convert (hf c).setOf_exists using 1
  ext x
  exact lt_sectionSup_iff

end Sup

/-! ### Selections -/

section Selection

/-- The graph map of a universally measurable function is universally measurable. -/
theorem measurable_prodMk_universalCompletion {R : Type*} [MeasurableSpace R]
    [MeasurableSpace.CountablyGenerated R] {b : X → R} (hb : Measurable[universalCompletion X] b) :
    Measurable[universalCompletion X, universalCompletion (X × R)] fun x ↦ (x, b x) :=
  measurable_universalCompletion_of_aemeasurable fun P hP ↦
    aemeasurable_id.prodMk (measurable_universalCompletion_iff.1 hb P hP)

variable [StandardBorelSpace Y]

section Ge

variable [LinearOrder R] [DenselyOrdered R] [TopologicalSpace R] [OrderTopology R] [PolishSpace R]
  [MeasurableSpace R] [BorelSpace R] {f : X × Y → R} {A : Set (X × Y)} {b : X → R}

omit [StandardBorelSpace Y] in
private theorem isMeasurableAnalytic_ge (hA : IsMeasurableAnalytic A)
    (hf : IsUpperSemianalyticOn f A) :
    IsMeasurableAnalytic {q : (X × R) × Y | (q.1.1, q.2) ∈ A ∧ q.1.2 ≤ f (q.1.1, q.2)} :=
  (hf.isMeasurableAnalytic_hypograph hA).preimage
    (f := fun q : (X × R) × Y ↦ ((q.1.1, q.2), q.1.2)) (by fun_prop)

/-- The set of the `x` for which `f (x, ·)` reaches the level `b x` on the section of `A` is
universally measurable. -/
theorem IsUpperSemianalyticOn.measurableSet_setOf_exists_ge (hA : IsMeasurableAnalytic A)
    (hf : IsUpperSemianalyticOn f A) (hb : Measurable[universalCompletion X] b) :
    MeasurableSet[universalCompletion X] {x | ∃ y, (x, y) ∈ A ∧ b x ≤ f (x, y)} :=
  measurable_prodMk_universalCompletion hb
    (isMeasurableAnalytic_ge hA hf).setOf_exists.measurableSet_universalCompletion

/-- **Selection above a universally measurable level.** One universally measurable selection of `A`
satisfies `f (x, g x) ≥ b x` at every `x` at which this is possible. -/
theorem IsUpperSemianalyticOn.exists_selection_ge [Nonempty Y] (hA : IsMeasurableAnalytic A)
    (hf : IsUpperSemianalyticOn f A) (hb : Measurable[universalCompletion X] b) :
    ∃ g : X → Y, Measurable[universalCompletion X] g ∧ (∀ x ∈ Prod.fst '' A, (x, g x) ∈ A) ∧
      ∀ x, (∃ y, (x, y) ∈ A ∧ b x ≤ f (x, y)) → b x ≤ f (x, g x) := by
  classical
  obtain ⟨φ, hφ, hφA⟩ := (isMeasurableAnalytic_ge hA hf).exists_selection
  obtain ⟨ψ, hψ, hψA⟩ := hA.exists_selection
  have hI := hf.measurableSet_setOf_exists_ge hA hb
  have key : ∀ x, (∃ y, (x, y) ∈ A ∧ b x ≤ f (x, y)) →
      (x, φ (x, b x)) ∈ A ∧ b x ≤ f (x, φ (x, b x)) := fun x ⟨y, hy⟩ ↦
    hφA (x, b x) ⟨((x, b x), y), hy, rfl⟩
  refine ⟨{x | ∃ y, (x, y) ∈ A ∧ b x ≤ f (x, y)}.piecewise (fun x ↦ φ (x, b x)) ψ,
    .piecewise hI (hφ.comp (measurable_prodMk_universalCompletion hb)) hψ,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases h : ∃ y, (x, y) ∈ A ∧ b x ≤ f (x, y)
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact (key x h).1
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact hψA x hx
  · rw [piecewise_eq_of_mem _ _ _ (show x ∈ {x | ∃ y, (x, y) ∈ A ∧ b x ≤ f (x, y)} from hx)]
    exact (key x hx).2

end Ge

/-- **`ε`-optimal selection.** Let `A ⊆ X × Y` be analytic, let `f` be upper semianalytic on `A`,
and let `S x = sup {f (x, y) | (x, y) ∈ A}`. For every `ε > 0` there is a universally measurable
selection `g` of `A` over its projection with these properties: it attains `S x` whenever the
supremum is attained, `f (x, g x) ≥ S x - ε` if `S x < ∞`, and `f (x, g x) > 1 / ε` if
`S x = ∞`. -/
theorem IsUpperSemianalyticOn.exists_selection_sectionSup [Nonempty Y] {f : X × Y → EReal}
    {A : Set (X × Y)} (hA : IsMeasurableAnalytic A) (hf : IsUpperSemianalyticOn f A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : X → Y, Measurable[universalCompletion X] g ∧ ∀ x ∈ Prod.fst '' A,
      (x, g x) ∈ A ∧
      ((∃ y, (x, y) ∈ A ∧ f (x, y) = sectionSup f A x) → f (x, g x) = sectionSup f A x) ∧
      (sectionSup f A x ≠ ⊤ → sectionSup f A x ≤ f (x, g x) + ε) ∧
      (sectionSup f A x = ⊤ → ((ε⁻¹ : ℝ) : EReal) < f (x, g x)) := by
  classical
  set S : X → EReal := sectionSup f A with hSdef
  have hle : ∀ x y, (x, y) ∈ A → f (x, y) ≤ S x := fun _ _ ↦ le_sectionSup
  have hS : Measurable[universalCompletion X] S :=
    hf.isUpperSemianalytic_sectionSup.measurable_universalCompletion
  have hI := hf.measurableSet_setOf_exists_ge hA hS
  have htop : MeasurableSet[universalCompletion X] (S ⁻¹' {⊤}) := hS (measurableSet_singleton _)
  let b : X → EReal := {x | ∃ y, (x, y) ∈ A ∧ S x ≤ f (x, y)}.piecewise S
    ((S ⁻¹' {⊤}).piecewise (fun _ ↦ ((ε⁻¹ + 1 : ℝ) : EReal)) fun x ↦ S x + ((-ε : ℝ) : EReal))
  have hb : Measurable[universalCompletion X] b :=
    .piecewise hI hS (.piecewise htop measurable_const (hS.add_const _))
  have hb1 : ∀ x, (∃ y, (x, y) ∈ A ∧ S x ≤ f (x, y)) → b x = S x := fun x hx ↦
    piecewise_eq_of_mem _ _ _ (show x ∈ {x | ∃ y, (x, y) ∈ A ∧ S x ≤ f (x, y)} from hx)
  have hb2 : ∀ x, (¬ ∃ y, (x, y) ∈ A ∧ S x ≤ f (x, y)) → S x = ⊤ →
      b x = ((ε⁻¹ + 1 : ℝ) : EReal) := fun x hx h ↦ by
    simp only [b]
    rw [piecewise_eq_of_notMem _ _ _ (by exact hx), piecewise_eq_of_mem _ _ _ (by exact h)]
  have hb3 : ∀ x, (¬ ∃ y, (x, y) ∈ A ∧ S x ≤ f (x, y)) → S x ≠ ⊤ →
      b x = S x + ((-ε : ℝ) : EReal) := fun x hx h ↦ by
    simp only [b]
    rw [piecewise_eq_of_notMem _ _ _ (by exact hx), piecewise_eq_of_notMem _ _ _ (by exact h)]
  obtain ⟨g, hg, hgA, hgb⟩ := hf.exists_selection_ge hA hb
  refine ⟨g, hg, fun x hx ↦ ?_⟩
  have hgx := hgA x hx
  obtain ⟨y₀, hy₀⟩ : ∃ y, (x, y) ∈ A := by simpa using hx
  have hex : ∀ c < S x, ∃ y, (x, y) ∈ A ∧ c ≤ f (x, y) := fun c hc ↦ by
    obtain ⟨y, hy, hc⟩ := lt_sectionSup_iff.1 hc
    exact ⟨y, hy, hc.le⟩
  refine ⟨hgx, ?_⟩
  by_cases h : ∃ y, (x, y) ∈ A ∧ S x ≤ f (x, y)
  · have h1 : f (x, g x) = S x := (hle x _ hgx).antisymm (by
      have := hgb x (by rwa [hb1 x h])
      rwa [hb1 x h] at this)
    refine ⟨fun _ ↦ h1, fun _ ↦ ?_, fun h2 ↦ ?_⟩
    · rw [h1]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.2 hε.le)
    · rw [h1, h2]
      exact EReal.coe_lt_top _
  refine ⟨fun ⟨y, hy, hy'⟩ ↦ absurd ⟨y, hy, hy'.ge⟩ h, fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · have h3 : S x ≠ ⊥ := fun h3 ↦ h ⟨y₀, hy₀, h3 ▸ bot_le⟩
    have h4 := hgb x
    rw [hb3 x h h2] at h4
    lift S x to ℝ using ⟨h2, h3⟩ with s hs
    have h5 := h4 (hex _ (by rw [← EReal.coe_add]; exact EReal.coe_lt_coe_iff.2 (by linarith)))
    calc (s : EReal) = (s : EReal) + ((-ε : ℝ) : EReal) + ε := by
          rw [← EReal.coe_add, ← EReal.coe_add]
          simp
      _ ≤ _ := add_le_add_left h5 _
  · have h4 := hgb x
    rw [hb2 x h h2] at h4
    exact (EReal.coe_lt_coe_iff.2 (lt_add_one _)).trans_le
      (h4 (hex _ (by rw [h2]; exact EReal.coe_lt_top _)))

end Selection

end MeasureTheory
