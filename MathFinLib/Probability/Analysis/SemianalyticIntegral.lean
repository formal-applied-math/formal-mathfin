/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.LawsStandardBorel
public import MathFinLib.Probability.Analysis.UpperSemianalytic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import BrownianMotion.Choquet.Capacity
import BrownianMotion.Choquet.MeasurableSection
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Integrals of semianalytic functions

Let `f` be an upper semianalytic function on `X × Y`. The integral `∫ f (x, y) ν(dy)` is an upper
semianalytic function of the point `x` and the law `ν` together. This is what keeps a dynamic
programme inside the class of upper semianalytic functions: one step takes an expectation, and the
next takes a supremum over laws. For a Borel function `f` the integral is Borel.

The proof writes the integral as a supremum over a set of laws. For `f ≥ 0`, the inequality
`∫ f (x, y) ν(dy) > c` holds exactly when some law `ρ` on `Y × [0, ∞]` has marginal `ν`, is carried
by the pairs `(y, t)` with `t ≤ f (x, y)`, and has `∫ t dρ > c`. The set of these `(x, ν, ρ)` is
analytic, because the hypograph of `f` is, and because the laws carried by an analytic set form an
analytic set. The latter follows from the selection theorem: a law carried by a projection is the
marginal of a law carried by the set above.

## Main definitions

* `erealIntegral μ f`: the integral `∫ f⁺ dμ - ∫ f⁻ dμ` in `EReal`, with `∞ - ∞ = -∞`.
* `upperExpectation 𝒟 f x`: the supremum of the integrals of `f (x, ·)` over the laws allowed at
  `x`.

## Main results

* `exists_selection_upperExpectation`: one step of a robust dynamic programme. The upper expectation
  is upper semianalytic (`IsUpperSemianalytic.upperExpectation`), and one universally measurable
  choice of laws is `ε`-optimal at every point.
* `IsUpperSemianalytic.lintegral`: the integral of an upper semianalytic `f ≥ 0`.
* `IsUpperSemianalytic.erealIntegral`: the integral of an upper semianalytic `f` of both signs.
* `IsUpperSemianalytic.integral_of_abs_le`: the Bochner integral of a bounded real `f`.
* `IsUpperSemianalytic.lintegral_kernel`, `IsUpperSemianalytic.erealIntegral_kernel`: integrals
  against a Markov kernel.
* `IsMeasurableAnalytic.setOf_ae_mem`: the laws carried by an analytic set.
* `IsMeasurableAnalytic.isUpperSemianalytic_measure_section`: the mass of the section of an
  analytic set.
* `Measurable.lintegral_probabilityMeasure`, `StronglyMeasurable.integral_probabilityMeasure`: the
  Borel case.
* `erealIntegral_le_of_monotone`: monotone convergence for the integral in `EReal`.
* `erealIntegral_const`, `erealIntegral_add_measure`, `erealIntegral_smul_measure`,
  `erealIntegral_const_mul`, `le_erealIntegral_add`: the integral in `EReal` of a constant, and that
  it is additive and homogeneous in the measure, homogeneous in the function, and superadditive in
  the function.
* `erealIntegral_nonneg`: the integral in `EReal` of a nonnegative function.

## References

* [D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time
  Case*][BertsekasShreve1978], Propositions 7.43, 7.47, 7.48 and 7.50. The book treats lower
  semianalytic functions and infima.

## Tags

semianalytic function, integral, Markov kernel, dynamic programming, upper expectation, analytic
set, MSC 28A33, MSC 28B20, MSC 49L20
-/

@[expose] public section

open Set MathFinLib Filter ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-! ### Borel integrands -/

/-- The kernel from `X × Prob(Y)` to `Y` that returns the law in the second coordinate. -/
private noncomputable def lawKernel (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    Kernel (X × ProbabilityMeasure Y) Y :=
  ⟨fun p ↦ p.2, measurable_subtype_coe.comp measurable_snd⟩

private instance : IsMarkovKernel (lawKernel X Y) := ⟨fun p ↦ p.2.2⟩

/-- For a measurable `f ≥ 0`, the integral `∫ f (x, y) ν(dy)` is measurable in `(x, ν)`. -/
theorem _root_.Measurable.lintegral_probabilityMeasure {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : X × ProbabilityMeasure Y ↦ ∫⁻ y, f (p.1, y) ∂(p.2 : Measure Y) :=
  Measurable.lintegral_kernel_prod_right (κ := lawKernel X Y) (f := fun p y ↦ f (p.1, y))
    (hf.comp (by fun_prop))

/-- For a strongly measurable `f` with values in a normed space, the Bochner integral
`∫ f (x, y) ν(dy)` is strongly measurable in `(x, ν)`. -/
theorem StronglyMeasurable.integral_probabilityMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X × Y → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun p : X × ProbabilityMeasure Y ↦ ∫ y, f (p.1, y) ∂(p.2 : Measure Y) :=
  StronglyMeasurable.integral_kernel_prod_right (κ := lawKernel X Y) (f := fun p y ↦ f (p.1, y))
    (hf.comp_measurable (g := fun q : (X × ProbabilityMeasure Y) × Y ↦ (q.1.1, q.2))
      (by fun_prop))

/-- For a measurable set `B ⊆ X × Y`, the set of the `(x, ν)` for which `ν` is carried by the
section of `B` at `x` is measurable. -/
theorem _root_.MeasurableSet.setOf_ae_mem {B : Set (X × Y)} (hB : MeasurableSet B) :
    MeasurableSet {p : X × ProbabilityMeasure Y | ∀ᵐ y ∂(p.2 : Measure Y), (p.1, y) ∈ B} := by
  have h := (measurable_one.indicator hB.compl).lintegral_probabilityMeasure (Y := Y)
    (measurableSet_singleton 0)
  convert h using 1
  ext p
  have h1 : MeasurableSet {y | (p.1, y) ∈ Bᶜ} := measurable_prodMk_left hB.compl
  have h2 : ∀ y, Bᶜ.indicator (1 : X × Y → ℝ≥0∞) (p.1, y) =
      {y | (p.1, y) ∈ Bᶜ}.indicator 1 y := fun y ↦ rfl
  simp only [mem_preimage, mem_singleton_iff, h2, lintegral_indicator_one h1]
  rfl

/-! ### Laws carried by an analytic set -/

/-- The sections of an analytic set are analytic. -/
theorem IsMeasurableAnalytic.section_right {A : Set (X × Y)} (hA : IsMeasurableAnalytic A)
    (x : X) : IsMeasurableAnalytic {y | (x, y) ∈ A} :=
  hA.preimage measurable_prodMk_left

/-- The graph of the marginal map, with a parameter, is measurable. -/
theorem measurableSet_map_fst_eq [StandardBorelSpace Y] :
    MeasurableSet {q : (X × ProbabilityMeasure Y) × ProbabilityMeasure (Y × Z) |
      q.2.map Prod.fst = q.1.2} :=
  measurableSet_eq_fun ((ProbabilityMeasure.measurable_map measurable_fst).comp measurable_snd)
    (measurable_snd.comp measurable_fst)

/-- **Laws carried by an analytic set.** For an analytic set `A ⊆ X × Y`, the set of the `(x, ν)`
for which `ν` is carried by the section of `A` at `x` is analytic. -/
theorem IsMeasurableAnalytic.setOf_ae_mem [StandardBorelSpace Y] {A : Set (X × Y)}
    (hA : IsMeasurableAnalytic A) :
    IsMeasurableAnalytic
      {p : X × ProbabilityMeasure Y | ∀ᵐ y ∂(p.2 : Measure Y), (p.1, y) ∈ A} := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_measurableSet
  have hB' : MeasurableSet {q : X × (Y × ℝ) | ((q.1, q.2.1), q.2.2) ∈ B} :=
    hB.preimage (by fun_prop)
  have hC := (measurableSet_map_fst_eq (X := X) (Y := Y) (Z := ℝ)).inter
    (hB'.setOf_ae_mem.preimage (f := fun q : (X × ProbabilityMeasure Y) ×
      ProbabilityMeasure (Y × ℝ) ↦ (q.1.1, q.2)) (by fun_prop))
  convert IsMeasurableAnalytic.of_exists hC using 1
  ext ⟨x, ν⟩
  constructor
  · intro h
    have hBx : MeasurableSet {w : Y × ℝ | ((x, w.1), w.2) ∈ B} := hB.preimage (by fun_prop)
    obtain ⟨g, D, hg, -, hgB, hD⟩ := hBx.exists_measurable_section_right (ν : Measure Y)
    have hφ : Measurable fun y ↦ (y, g y) := measurable_id.prodMk hg
    refine ⟨ν.map fun y ↦ (y, g y), Subtype.ext ?_, ?_⟩
    · change ((ν : Measure Y).map _).map _ = (ν : Measure Y)
      rw [Measure.map_map measurable_fst hφ]
      exact Measure.map_id
    · refine (ae_map_iff hφ.aemeasurable hBx).2 ?_
      filter_upwards [h, hD] with y hy hyD
      have hy2 : ∃ k, ((x, y), k) ∈ B := by rwa [hAB] at hy
      exact hgB y (hyD.mpr (by simpa using hy2))
  · rintro ⟨ρ, hρ, h⟩
    change ρ.map Prod.fst = ν at hρ
    subst hρ
    refine (Measure.map_apply₀ measurable_fst.aemeasurable
      ((hA.section_right x).nullMeasurableSet _).compl).trans
        ((ae_iff (p := fun w : Y × ℝ ↦ (x, w.1) ∈ A)).1 ?_)
    filter_upwards [h] with w hw
    rw [hAB]
    exact ⟨_, hw⟩

/-! ### Integrals of semianalytic functions -/

section Integral

variable [StandardBorelSpace Y]

/-- Let `H` be analytic and `S` measurable. The pairs `(x, ν)` for which some law on `Y × [0, ∞]`
has first marginal `ν`, is carried by the section of `H` at `x`, and has the mean of its second
coordinate in `S`, form an analytic set. -/
theorem IsMeasurableAnalytic.setOf_exists_lift {H : Set (X × (Y × ℝ≥0∞))}
    (hH : IsMeasurableAnalytic H) {S : Set ℝ≥0∞} (hS : MeasurableSet S) :
    IsMeasurableAnalytic {p : X × ProbabilityMeasure Y | ∃ ρ : ProbabilityMeasure (Y × ℝ≥0∞),
      ρ.map Prod.fst = p.2 ∧ (∀ᵐ w ∂(ρ : Measure (Y × ℝ≥0∞)), (p.1, w) ∈ H) ∧
        ∫⁻ w, w.2 ∂(ρ : Measure (Y × ℝ≥0∞)) ∈ S} := by
  have h1 := (measurableSet_map_fst_eq (X := X) (Y := Y) (Z := ℝ≥0∞)).isMeasurableAnalytic
  have h2 := hH.setOf_ae_mem.preimage (f := fun q : (X × ProbabilityMeasure Y) ×
    ProbabilityMeasure (Y × ℝ≥0∞) ↦ (q.1.1, q.2)) (by fun_prop)
  have h3 : Measurable fun q : (X × ProbabilityMeasure Y) × ProbabilityMeasure (Y × ℝ≥0∞) ↦
      ∫⁻ w, w.2 ∂(q.2 : Measure (Y × ℝ≥0∞)) :=
    (Measure.measurable_lintegral measurable_snd).comp (measurable_subtype_coe.comp measurable_snd)
  exact (h1.inter (h2.inter (h3 hS).isMeasurableAnalytic)).setOf_exists

omit [StandardBorelSpace Y] in
/-- A function `g` whose graph lies in an analytic set `H` gives a law as in
`IsMeasurableAnalytic.setOf_exists_lift`: it is carried by `H`, and the mean of its second
coordinate is the integral of `g`. -/
theorem IsMeasurableAnalytic.exists_lift {H : Set (Y × ℝ≥0∞)} (hH : IsMeasurableAnalytic H)
    {g : Y → ℝ≥0∞} (ν : ProbabilityMeasure Y) (hg : AEMeasurable g (ν : Measure Y))
    (hgH : ∀ y, (y, g y) ∈ H) :
    ∃ ρ : ProbabilityMeasure (Y × ℝ≥0∞), ρ.map Prod.fst = ν ∧
      (∀ᵐ w ∂(ρ : Measure (Y × ℝ≥0∞)), w ∈ H) ∧
        ∫⁻ w, w.2 ∂(ρ : Measure (Y × ℝ≥0∞)) = ∫⁻ y, g y ∂(ν : Measure Y) := by
  have hφ : Measurable fun y ↦ (y, hg.mk g y) := measurable_id.prodMk hg.measurable_mk
  refine ⟨ν.map fun y ↦ (y, hg.mk g y), Subtype.ext ?_, ?_, ?_⟩
  · change ((ν : Measure Y).map _).map _ = (ν : Measure Y)
    rw [Measure.map_map measurable_fst hφ]
    exact Measure.map_id
  · refine (Measure.map_apply₀ hφ.aemeasurable (hH.nullMeasurableSet _).compl).trans
      ((ae_iff (p := fun y ↦ (y, hg.mk g y) ∈ H)).1 ?_)
    filter_upwards [hg.ae_eq_mk] with y hy
    exact hy ▸ hgH y
  · rw [ProbabilityMeasure.toMeasure_map, lintegral_map measurable_snd hφ]
    exact lintegral_congr_ae hg.ae_eq_mk.symm

/-- **Integrals of upper semianalytic functions.** For an upper semianalytic `f ≥ 0`, the integral
`∫ f (x, y) ν(dy)` is upper semianalytic in `(x, ν)`. -/
theorem IsUpperSemianalytic.lintegral {f : X × Y → ℝ≥0∞} (hf : IsUpperSemianalytic f) :
    IsUpperSemianalytic fun p : X × ProbabilityMeasure Y ↦
      ∫⁻ y, f (p.1, y) ∂(p.2 : Measure Y) := by
  intro c
  have hH : IsMeasurableAnalytic {q : X × (Y × ℝ≥0∞) | q.2.2 ≤ f (q.1, q.2.1)} :=
    hf.isMeasurableAnalytic_hypograph.preimage
      (f := fun q : X × (Y × ℝ≥0∞) ↦ ((q.1, q.2.1), q.2.2)) (by fun_prop)
  convert hH.setOf_exists_lift (measurableSet_Ioi (a := c)) using 1
  ext ⟨x, ν⟩
  have hg : AEMeasurable (fun y ↦ f (x, y)) (ν : Measure Y) :=
    (hf.comp_measurable measurable_prodMk_left).aemeasurable_of_sFinite _
  constructor
  · intro h
    obtain ⟨ρ, h1, h2, h3⟩ := (hH.section_right x).exists_lift ν hg fun y ↦ le_refl (f (x, y))
    exact ⟨ρ, h1, h2, h3 ▸ h⟩
  · rintro ⟨ρ, rfl, h2, h3⟩
    exact lt_of_lt_of_le h3 ((lintegral_mono_ae h2).trans_eq
      (lintegral_map' hg measurable_fst.aemeasurable).symm)

/-- For a lower semianalytic `f ≥ 0`, the integral `∫ f (x, y) ν(dy)` is lower semianalytic in
`(x, ν)`. -/
theorem IsLowerSemianalytic.lintegral {f : X × Y → ℝ≥0∞} (hf : IsLowerSemianalytic f) :
    IsLowerSemianalytic fun p : X × ProbabilityMeasure Y ↦
      ∫⁻ y, f (p.1, y) ∂(p.2 : Measure Y) := by
  intro c
  have hf' := isUpperSemianalytic_neg_iff.2 hf.coe_ennreal
  have hH : IsMeasurableAnalytic {q : X × (Y × ℝ≥0∞) | f (q.1, q.2.1) ≤ q.2.2} := by
    simpa using hf'.isMeasurableAnalytic_hypograph.preimage
      (f := fun q : X × (Y × ℝ≥0∞) ↦ ((q.1, q.2.1), -(q.2.2 : EReal))) (by fun_prop)
  convert hH.setOf_exists_lift (measurableSet_Iio (a := c)) using 1
  ext ⟨x, ν⟩
  have hg : AEMeasurable (fun y ↦ f (x, y)) (ν : Measure Y) := by
    simpa using ((hf'.comp_measurable (φ := fun y ↦ (x, y))
      measurable_prodMk_left).aemeasurable_of_sFinite (ν : Measure Y)).neg.ereal_toENNReal
  constructor
  · intro h
    obtain ⟨ρ, h1, h2, h3⟩ := (hH.section_right x).exists_lift ν hg fun y ↦ le_refl (f (x, y))
    exact ⟨ρ, h1, h2, h3 ▸ h⟩
  · rintro ⟨ρ, rfl, h2, h3⟩
    exact lt_of_le_of_lt ((lintegral_map' hg measurable_fst.aemeasurable).trans_le
      (lintegral_mono_ae h2)) h3

/-- For an analytic set `A ⊆ X × Y`, the mass that `ν` gives to the section of `A` at `x` is upper
semianalytic in `(x, ν)`. -/
theorem IsMeasurableAnalytic.isUpperSemianalytic_measure_section {A : Set (X × Y)}
    (hA : IsMeasurableAnalytic A) :
    IsUpperSemianalytic fun p : X × ProbabilityMeasure Y ↦
      (p.2 : Measure Y) {y | (p.1, y) ∈ A} := by
  convert hA.isUpperSemianalytic_indicator.lintegral using 2 with p
  exact (lintegral_indicator_one₀ ((hA.section_right p.1).nullMeasurableSet _)).symm

/-- **Integrals against a kernel.** For an upper semianalytic `f ≥ 0` and a Markov kernel `κ`, the
function `x ↦ ∫ f (x, y) κ(x, dy)` is upper semianalytic. -/
theorem IsUpperSemianalytic.lintegral_kernel {f : X × Y → ℝ≥0∞} (hf : IsUpperSemianalytic f)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsUpperSemianalytic fun x ↦ ∫⁻ y, f (x, y) ∂κ x :=
  hf.lintegral.comp_measurable (φ := fun x ↦ (x, ⟨κ x, inferInstance⟩))
    (measurable_id.prodMk κ.measurable.subtype_mk)

end Integral

/-! ### Integrals of functions of both signs -/

/-- The integral `∫ f⁺ dμ - ∫ f⁻ dμ` of a function with values in `[-∞, ∞]`. It is `-∞` if both
parts have an infinite integral, since `⊤ - ⊤ = ⊥` in `EReal`. -/
noncomputable def erealIntegral (μ : Measure Y) (f : Y → EReal) : EReal :=
  ((∫⁻ y, (f y).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ y, (-f y).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- For an integrable real `f` the integral in `EReal` is the Bochner integral. -/
theorem erealIntegral_coe {μ : Measure Y} {f : Y → ℝ} (hf : Integrable f μ) :
    erealIntegral μ (fun y ↦ (f y : EReal)) = ((∫ y, f y ∂μ : ℝ) : EReal) := by
  have h1 : ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≠ ∞ := hf.lintegral_lt_top.ne
  have h2 : ∫⁻ y, ENNReal.ofReal (-f y) ∂μ ≠ ∞ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]
  rfl

/-- The integral in `EReal` is monotone. No measurability is needed. -/
theorem erealIntegral_mono {μ : Measure Y} {f g : Y → EReal} (h : f ≤ᵐ[μ] g) :
    erealIntegral μ f ≤ erealIntegral μ g :=
  EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (h.mono fun _ ↦ EReal.toENNReal_le_toENNReal)))
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae
      (h.mono fun _ hy ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hy))))

/-- A function with a finite integral in `EReal` is almost everywhere an integrable real one. -/
theorem exists_integrable_of_erealIntegral {μ : Measure Y} {f : Y → EReal} (hf : AEMeasurable f μ)
    (hb : erealIntegral μ f ≠ ⊥) (ht : erealIntegral μ f ≠ ⊤) :
    ∃ φ : Y → ℝ, Integrable φ μ ∧ f =ᵐ[μ] fun y ↦ (φ y : EReal) := by
  have h1 : AEMeasurable (fun y ↦ (f y).toENNReal) μ := hf.ereal_toENNReal
  have h2 : AEMeasurable (fun y ↦ (-f y).toENNReal) μ := hf.neg.ereal_toENNReal
  unfold erealIntegral at hb ht
  have hn : ∫⁻ y, (-f y).toENNReal ∂μ ≠ ∞ := fun h ↦ hb (by
    rw [h, EReal.coe_ennreal_top, EReal.sub_top])
  have hp : ∫⁻ y, (f y).toENNReal ∂μ ≠ ∞ := fun h ↦ ht (by
    rw [h, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hn, EReal.top_sub_coe])
  refine ⟨fun y ↦ (f y).toENNReal.toReal - (-f y).toENNReal.toReal,
    (integrable_toReal_of_lintegral_ne_top h1 hp).sub
      (integrable_toReal_of_lintegral_ne_top h2 hn), ?_⟩
  filter_upwards [ae_lt_top' h1 hp, ae_lt_top' h2 hn] with y h3 h4
  induction hy : f y with
  | bot => simp [hy] at h4
  | top => simp [hy] at h3
  | coe r =>
    rw [EReal.coe_eq_coe_iff, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    rcases le_total r 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

/-- The integral in `EReal` of `-f` is minus the integral of `f` if the positive part of `f` has a
finite integral. If both parts have an infinite integral, both integrals are `-∞`. -/
theorem erealIntegral_neg {μ : Measure Y} {f : Y → EReal} (h : ∫⁻ y, (f y).toENNReal ∂μ ≠ ∞) :
    erealIntegral μ (fun y ↦ -f y) = -erealIntegral μ f := by
  simp only [erealIntegral, neg_neg]
  rw [EReal.neg_sub (.inl (EReal.coe_ennreal_ne_bot _)) (.inl (by simpa using h))]
  exact (sub_eq_add_neg _ _).trans (add_comm _ _)

/-- The integral in `EReal` of `-f` is at most minus the integral of `f`. -/
theorem erealIntegral_neg_le (μ : Measure Y) (f : Y → EReal) :
    erealIntegral μ (fun y ↦ -f y) ≤ -erealIntegral μ f := by
  by_cases h : ∫⁻ y, (f y).toENNReal ∂μ = ∞
  · simp [erealIntegral, h]
  · exact (erealIntegral_neg h).le

/-- The integral in `EReal` does not see a null set. -/
theorem erealIntegral_congr {μ : Measure Y} {f g : Y → EReal} (h : f =ᵐ[μ] g) :
    erealIntegral μ f = erealIntegral μ g :=
  (erealIntegral_mono h.le).antisymm (erealIntegral_mono h.symm.le)

/-- The integral in `EReal` of a nonnegative function is nonnegative. -/
theorem erealIntegral_nonneg {μ : Measure Y} {f : Y → EReal} (hf : 0 ≤ᵐ[μ] f) :
    0 ≤ erealIntegral μ f := by
  simpa [erealIntegral] using erealIntegral_mono hf

/-- The integral in `EReal` of a constant against a probability measure. -/
@[simp]
theorem erealIntegral_const {μ : Measure Y} [IsProbabilityMeasure μ] (c : EReal) :
    erealIntegral μ (fun _ ↦ c) = c := by
  induction c with
  | bot => simp [erealIntegral]
  | top => simp [erealIntegral]
  | coe r => simpa using erealIntegral_coe (integrable_const (μ := μ) r)

/-- The integral in `EReal` is additive in the measure, also where it is infinite. -/
theorem erealIntegral_add_measure (μ ν : Measure Y) (f : Y → EReal) :
    erealIntegral (μ + ν) f = erealIntegral μ f + erealIntegral ν f := by
  simp only [erealIntegral, lintegral_add_measure, EReal.coe_ennreal_add]
  exact EReal.add_sub_add_comm (.inl (EReal.coe_ennreal_ne_bot _))
    (.inr (EReal.coe_ennreal_ne_bot _))

/-- The integral in `EReal` is homogeneous in the measure. -/
theorem erealIntegral_smul_measure {c : ℝ≥0∞} (hc : c ≠ ∞) (μ : Measure Y) (f : Y → EReal) :
    erealIntegral (c • μ) f = c * erealIntegral μ f := by
  simp only [erealIntegral, lintegral_smul_measure, smul_eq_mul, EReal.coe_ennreal_mul,
    sub_eq_add_neg]
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg c) (by simpa using hc),
    mul_neg]

/-- A nonnegative real factor comes out of the integral in `EReal`. No measurability is needed. -/
theorem erealIntegral_const_mul (μ : Measure Y) (f : Y → EReal) {c : ℝ} (hc : 0 ≤ c) :
    erealIntegral μ (fun y ↦ c * f y) = c * erealIntegral μ f := by
  have h (x : EReal) : (c * x).toENNReal = ENNReal.ofReal c * x.toENNReal := by
    rw [EReal.toENNReal_mul (EReal.coe_nonneg.2 hc), EReal.real_coe_toENNReal]
  simp only [erealIntegral, ← mul_neg, h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc]
  rw [sub_eq_add_neg, sub_eq_add_neg,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc) (EReal.coe_ne_top c), mul_neg]

/-- The integral in `EReal` is superadditive. -/
theorem le_erealIntegral_add {μ : Measure Y} {f g : Y → EReal} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) :
    erealIntegral μ f + erealIntegral μ g ≤ erealIntegral μ fun y ↦ f y + g y := by
  have key (a b : EReal) : a.toENNReal + (b.toENNReal + (-(a + b)).toENNReal) ≤
      (a + b).toENNReal + ((-a).toENNReal + (-b).toENNReal) := by
    induction a with
    | bot => simp
    | top => induction b with
      | bot => simp
      | top => simp
      | coe b => simp
    | coe a => induction b with
      | bot => simp
      | top => simp
      | coe b =>
        rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg]
        simp only [EReal.real_coe_toENNReal]
        rw [← EReal.coe_ennreal_le_coe_ennreal_iff]
        simp only [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, ← EReal.coe_add]
        refine EReal.coe_le_coe_iff.2 (le_of_eq ?_)
        have h (x : ℝ) : max x 0 = max (-x) 0 + x := by
          rcases le_total x 0 with h | h
          · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
          · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
        linarith [h a, h b, h (a + b)]
  have hf' : AEMeasurable (fun y ↦ (-f y).toENNReal) μ := hf.neg.ereal_toENNReal
  have hg' : AEMeasurable (fun y ↦ (-g y).toENNReal) μ := hg.neg.ereal_toENNReal
  have h1 := lintegral_mono (μ := μ) fun y ↦ key (f y) (g y)
  rw [lintegral_add_left' hf.ereal_toENNReal, lintegral_add_left' hg.ereal_toENNReal,
    lintegral_add_right' _ (hf'.fun_add hg'), lintegral_add_left' hf'] at h1
  have h2 : ∫⁻ y, (-(f y + g y)).toENNReal ∂μ ≤
      ∫⁻ y, (-f y).toENNReal ∂μ + ∫⁻ y, (-g y).toENNReal ∂μ := by
    rw [← lintegral_add_left' hf']
    refine lintegral_mono fun y ↦ ?_
    induction hx : f y with
    | bot => simp
    | top => induction hy : g y with
      | bot => simp
      | top => simp
      | coe b => simp
    | coe a =>
      rw [EReal.neg_add (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a)), sub_eq_add_neg]
      exact EReal.toENNReal_add_le
  unfold erealIntegral
  rw [← EReal.add_sub_add_comm (.inl (EReal.coe_ennreal_ne_bot _))
    (.inr (EReal.coe_ennreal_ne_bot _)), ← EReal.coe_ennreal_add, ← EReal.coe_ennreal_add]
  generalize ∫⁻ y, (-f y).toENNReal ∂μ + ∫⁻ y, (-g y).toENNReal ∂μ = B at *
  generalize ∫⁻ y, (-(f y + g y)).toENNReal ∂μ = N at *
  rcases eq_or_ne B ∞ with rfl | hB
  · simp
  have hN := ne_top_of_le_ne_top hB h2
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ennreal_ne_bot _)) (.inl (by simpa using hN)),
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ennreal_ne_bot _)) (.inl (by simpa using hB))]
  rw [← add_assoc] at h1
  exact_mod_cast h1

/-- **Monotone convergence** for the integral in `EReal`: if the means of an increasing sequence of
integrable functions are at most `l`, so is the integral of every function below its limit. -/
theorem erealIntegral_le_of_monotone {μ : Measure Y} {W : ℕ → Y → ℝ}
    (hi : ∀ n, Integrable (W n) μ) (hmono : ∀ᵐ y ∂μ, Monotone fun n ↦ W n y) {l : ℝ}
    (hle : ∀ n, ∫ y, W n y ∂μ ≤ l) {f : Y → EReal}
    (hf : ∀ᵐ y ∂μ, ∀ c : ℝ, (∀ n, W n y ≤ c) → f y ≤ c) : erealIntegral μ f ≤ l := by
  have hdi (n) : Integrable (fun y ↦ W n y - W 0 y) μ := (hi n).sub (hi 0)
  set F : Y → ℝ≥0∞ := fun y ↦ ⨆ n, ENNReal.ofReal (W n y - W 0 y) with hF
  have hFm : AEMeasurable F μ := .iSup fun n ↦ (hdi n).aemeasurable.ennreal_ofReal
  have hFi : ∫⁻ y, F y ∂μ ≤ ENNReal.ofReal (l - ∫ y, W 0 y ∂μ) := by
    rw [lintegral_iSup' (fun n ↦ (hdi n).aemeasurable.ennreal_ofReal) (hmono.mono fun y h m n hmn ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_right (h hmn) _))]
    refine iSup_le fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hdi n)
      (hmono.mono fun y h ↦ sub_nonneg.2 (h n.zero_le)), integral_sub (hi n) (hi 0)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hle n) _)
  have hFtop : ∫⁻ y, F y ∂μ ≠ ∞ := (hFi.trans_lt ENNReal.ofReal_lt_top).ne
  have hFt := integrable_toReal_of_lintegral_ne_top hFm hFtop
  calc erealIntegral μ f ≤ erealIntegral μ fun y ↦ (((F y).toReal + W 0 y : ℝ) : EReal) := by
        refine erealIntegral_mono ?_
        filter_upwards [ae_lt_top' hFm hFtop, hf] with y hy h
        refine h _ fun n ↦ ?_
        have h1 := (ENNReal.ofReal_le_iff_le_toReal hy.ne).1
          (le_iSup (fun n ↦ ENNReal.ofReal (W n y - W 0 y)) n)
        linarith
    _ = ((∫ y, (F y).toReal ∂μ + ∫ y, W 0 y ∂μ : ℝ) : EReal) := by
        rw [erealIntegral_coe (f := fun y ↦ (F y).toReal + W 0 y) (hFt.add (hi 0)),
          integral_add hFt (hi 0)]
    _ ≤ l := by
        refine EReal.coe_le_coe_iff.2 ?_
        rw [integral_toReal hFm (ae_lt_top' hFm hFtop)]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFi
        rw [ENNReal.toReal_ofReal (sub_nonneg.2 (hle 0))] at h1
        linarith

/-- For a measurable `f`, the integral `∫ f (x, y) ν(dy)` in `EReal` is measurable in `(x, ν)`. -/
theorem _root_.Measurable.erealIntegral {f : X × Y → EReal} (hf : Measurable f) :
    Measurable fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) fun y ↦ f (p.1, y) :=
  (hf.ereal_toENNReal.lintegral_probabilityMeasure.coe_ereal_ennreal).sub
    hf.neg.ereal_toENNReal.lintegral_probabilityMeasure.coe_ereal_ennreal

variable [StandardBorelSpace Y]

/-- **Integrals of upper semianalytic functions of both signs.** For an upper semianalytic `f`, the
integral `∫ f (x, y) ν(dy)` with `∞ - ∞ = -∞` is upper semianalytic in `(x, ν)`. -/
theorem IsUpperSemianalytic.erealIntegral {f : X × Y → EReal} (hf : IsUpperSemianalytic f) :
    IsUpperSemianalytic fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) fun y ↦ f (p.1, y) := by
  have h1 : IsUpperSemianalytic fun q ↦ (f q).toENNReal :=
    hf.comp_monotone (fun _ _ ↦ EReal.toENNReal_le_toENNReal) measurable_id.ereal_toENNReal
  have h2 : IsLowerSemianalytic fun q ↦ (-f q).toENNReal :=
    hf.comp_antitone (φ := fun r ↦ (-r).toENNReal)
      (fun _ _ h ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h))
      measurable_id.neg.ereal_toENNReal
  exact (h1.lintegral.comp_monotone (φ := fun r : ℝ≥0∞ ↦ (r : EReal))
    (fun _ _ ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2) measurable_id.coe_ereal_ennreal).add
      (isUpperSemianalytic_neg_iff.2 h2.lintegral.coe_ennreal)

/-- For an upper semianalytic `f` and a Markov kernel `κ`, the function `x ↦ ∫ f (x, y) κ(x, dy)`,
with `∞ - ∞ = -∞`, is upper semianalytic. -/
theorem IsUpperSemianalytic.erealIntegral_kernel {f : X × Y → EReal} (hf : IsUpperSemianalytic f)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsUpperSemianalytic fun x ↦ MeasureTheory.erealIntegral (κ x) fun y ↦ f (x, y) :=
  hf.erealIntegral.comp_measurable (φ := fun x ↦ (x, ⟨κ x, inferInstance⟩))
    (measurable_id.prodMk κ.measurable.subtype_mk)

/-- For a real upper semianalytic `f` with `|f (x, y)| ≤ C x`, the Bochner integral
`∫ f (x, y) ν(dy)` is upper semianalytic in `(x, ν)`. -/
theorem IsUpperSemianalytic.integral_of_abs_le {f : X × Y → ℝ} (hf : IsUpperSemianalytic f)
    {C : X → ℝ} (hC : ∀ x y, |f (x, y)| ≤ C x) :
    IsUpperSemianalytic fun p : X × ProbabilityMeasure Y ↦
      ∫ y, f (p.1, y) ∂(p.2 : Measure Y) := by
  intro c
  convert (hf.comp_monotone (φ := Real.toEReal) EReal.coe_strictMono.monotone
    measurable_id.coe_real_ereal).erealIntegral c using 1
  ext ⟨x, ν⟩
  have h : Integrable (fun y ↦ f (x, y)) (ν : Measure Y) :=
    .of_bound ((hf.comp_measurable
      measurable_prodMk_left).aemeasurable_of_sFinite _).aestronglyMeasurable (C x)
      (ae_of_all _ fun y ↦ hC x y)
  simp only [mem_ofPred_eq, erealIntegral_coe h, EReal.coe_lt_coe_iff]

/-! ### One step of a dynamic programme -/

/-- The *upper expectation* of `f (x, ·)`: the supremum of `∫ f (x, y) ν(dy)` over the laws `ν` that
`𝒟` allows at `x`, that is `(x, ν) ∈ 𝒟`. It is `-∞` if `𝒟` allows no law at `x`. -/
noncomputable def upperExpectation {X Y : Type*} [MeasurableSpace Y]
    (𝒟 : Set (X × ProbabilityMeasure Y)) (f : X × Y → EReal) : X → EReal :=
  sectionSup (fun p : X × ProbabilityMeasure Y ↦ erealIntegral p.2 fun y ↦ f (p.1, y)) 𝒟

variable {𝒟 : Set (X × ProbabilityMeasure Y)} {f : X × Y → EReal}

omit [MeasurableSpace X] [StandardBorelSpace Y] in
/-- An allowed law gives at most the upper expectation. -/
theorem erealIntegral_le_upperExpectation {x : X} {μ : ProbabilityMeasure Y} (h : (x, μ) ∈ 𝒟) :
    erealIntegral μ (fun y ↦ f (x, y)) ≤ upperExpectation 𝒟 f x :=
  le_sectionSup (f := fun p : X × ProbabilityMeasure Y ↦ erealIntegral p.2 fun y ↦ f (p.1, y)) h

/-- The upper expectation of an upper semianalytic function over an analytic set of laws is upper
semianalytic. So the step can be repeated. -/
theorem IsUpperSemianalytic.upperExpectation (h𝒟 : IsMeasurableAnalytic 𝒟)
    (hf : IsUpperSemianalytic f) : IsUpperSemianalytic (upperExpectation 𝒟 f) :=
  (hf.erealIntegral.isUpperSemianalyticOn h𝒟).isUpperSemianalytic_sectionSup

/-- **One step of a robust dynamic programme.** Let `𝒟 ⊆ X × Prob(Y)` be analytic and let `f` be
upper semianalytic. For every `ε > 0` one universally measurable map `x ↦ ν x` chooses at every `x`
a law that `𝒟` allows, if there is one. The expectation of `f (x, ·)` under this law equals the
upper expectation `J x` if some allowed law attains it. It is at least `J x - ε` if `J x < ∞`, and
it exceeds `1 / ε` if `J x = ∞`. -/
theorem exists_selection_upperExpectation [Nonempty Y] (h𝒟 : IsMeasurableAnalytic 𝒟)
    (hf : IsUpperSemianalytic f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : X → ProbabilityMeasure Y, Measurable[universalCompletion X] ν ∧
      ∀ x ∈ Prod.fst '' 𝒟, (x, ν x) ∈ 𝒟 ∧
        ((∃ μ : ProbabilityMeasure Y, (x, μ) ∈ 𝒟 ∧
          erealIntegral μ (fun y ↦ f (x, y)) = upperExpectation 𝒟 f x) →
            erealIntegral (ν x) (fun y ↦ f (x, y)) = upperExpectation 𝒟 f x) ∧
        (upperExpectation 𝒟 f x ≠ ⊤ →
          upperExpectation 𝒟 f x ≤ erealIntegral (ν x) (fun y ↦ f (x, y)) + ε) ∧
        (upperExpectation 𝒟 f x = ⊤ →
          ((ε⁻¹ : ℝ) : EReal) < erealIntegral (ν x) fun y ↦ f (x, y)) :=
  have : Nonempty (ProbabilityMeasure Y) := ⟨⟨Measure.dirac (Classical.arbitrary Y), inferInstance⟩⟩
  (hf.erealIntegral.isUpperSemianalyticOn h𝒟).exists_selection_sectionSup h𝒟 hε

end MeasureTheory
