/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.PoissonCompensatedMartingale

/-!
# Truncating a marked simple integrand to a time slab

The integral over a time window `(a, c]` of a marked simple integrand `V = ∑_b φ_b · 𝟙_{box b}` is
the integral of the integrand `V · 𝟙_{(a,c] × E}`, which is again marked simple: each box
`(s_b, t_b] × A_b` is cut to `(s_b ⊔ a, t_b ⊓ c] × A_b`, with the same coefficient `φ_b`, adapted
at `s_b ≤ s_b ⊔ a`. This is the linear map `clipSimple N a c`, and on the integrand side it is
multiplication by the indicator of the slab, so it does not increase the `L²(P ⊗ ν̂)` norm.

## Main definitions

* `clipIdx`: the box index cut to the slab `(a, c]`.
* `clipSimple`: truncation to `(a, c]` as a linear endomorphism of `levySimpleModule N`.

## Main results

* `indexBox_clipIdx`: the cut box is the box intersected with the slab.
* `embFun_clipSimple`: the integrand of the truncation is the integrand times the slab indicator.
* `intSum_clipSimple`: the integral of the truncation is `∑_b φ_b · Ñ(box b ∩ slab)`.
* `norm_intAssembly_clipSimple_le`: `‖∫ clip V dÑ‖ ≤ ‖emb V‖`.

## References

* [Applebaum (2009)][Applebaum2009], Thm 4.2.3

## Tags

compensated Poisson integral, marked simple integrands, time truncation, stopped integral,
Lévy stochastic integral, MSC 60G51, MSC 60H05, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- The box index `b = (s, t, A)` cut to the time slab `(a, c]`: `(s ⊔ a, t ⊓ c, A)`. -/
def clipIdx (a c : ℝ) (b : ℝ × ℝ × Set E) : ℝ × ℝ × Set E := (b.1 ⊔ a, b.2.1 ⊓ c, b.2.2)

omit [MeasurableSpace E] in
/-- The cut box is the box intersected with the slab `(a, c] × E`. -/
lemma indexBox_clipIdx (a c : ℝ) (b : ℝ × ℝ × Set E) :
    indexBox (clipIdx a c b) = indexBox b ∩ (Set.Ioc a c ×ˢ Set.univ) := by
  ext ⟨x, y⟩
  simp only [indexBox, clipIdx, Set.mem_prod, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_univ,
    and_true, sup_lt_iff, le_inf_iff]
  tauto

/-- The indicator of an intersection is the product of the indicators. -/
lemma indicator_inter_one {α : Type*} (s t : Set α) (x : α) :
    (s ∩ t).indicator (fun _ ↦ (1 : ℝ)) x
      = t.indicator (fun _ ↦ (1 : ℝ)) x * s.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [hs, ht]

/-- A single-box `Finsupp` is a marked simple integrand when its coefficient is adapted at the
box's start, bounded, and the mark is measurable of finite intensity. -/
lemma isLevySimple_single (N : PoissonRandomMeasure P ν) (c : ℝ × ℝ × Set E) {φ : Ω → ℝ}
    (hφ : Measurable[N.pastFiltration c.1] φ) (hm : MeasurableSet c.2.2) (hfin : ν c.2.2 ≠ ⊤)
    {C : ℝ} (hC : ∀ ω, |φ ω| ≤ C) : IsLevySimple N (Finsupp.single c φ) := by
  have hb (b : ℝ × ℝ × Set E) (h : b ∈ (Finsupp.single c φ).support) : b = c :=
    Finset.mem_singleton.1 (Finsupp.support_single_subset h)
  refine ⟨fun b h ↦ ?_, fun b h ↦ ?_, fun b h ↦ ?_, C, fun b h ω ↦ ?_⟩
  · obtain rfl := hb b h; simpa using hφ
  · obtain rfl := hb b h; exact hm
  · obtain rfl := hb b h; exact hfin
  · obtain rfl := hb b h; simpa using hC ω

/-- **Truncation of a marked simple integrand to the time slab `(a, c]`**, as a linear
endomorphism of the marked simple integrands: every box is cut to `clipIdx a c`, with the same
coefficient. -/
noncomputable def clipSimple (N : PoissonRandomMeasure P ν) (a c : ℝ) :
    levySimpleModule N →ₗ[ℝ] levySimpleModule N :=
  ((Finsupp.lmapDomain (Ω → ℝ) ℝ (clipIdx a c)).comp (levySimpleModule N).subtype).codRestrict
    (levySimpleModule N) fun V ↦ by
      show Finsupp.mapDomain (clipIdx a c) V.1 ∈ levySimpleModule N
      unfold Finsupp.mapDomain Finsupp.sum
      refine Submodule.sum_mem _ fun b hb ↦ ?_
      obtain ⟨C, _, hC⟩ := V.2.bound_coe
      exact isLevySimple_single N (clipIdx a c b)
        ((V.2.measurable_coe b).mono (N.pastFiltration.mono le_sup_left) le_rfl)
        (V.2.markMeasurable b hb) (V.2.markFinite b hb) (hC b)

lemma clipSimple_coe (N : PoissonRandomMeasure P ν) (a c : ℝ) (V : levySimpleModule N) :
    (clipSimple N a c V).1 = Finsupp.mapDomain (clipIdx a c) V.1 := rfl

/-- Every box of a truncation starts at or after the left end of the slab. -/
lemma clipSimple_support_start (N : PoissonRandomMeasure P ν) (a c : ℝ) (V : levySimpleModule N) :
    ∀ b ∈ (clipSimple N a c V).1.support, a ≤ b.1 := by
  intro b hb
  rw [clipSimple_coe] at hb
  obtain ⟨b', _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
  exact le_sup_right

/-- **The integrand of the truncation** is the integrand times the slab indicator. -/
lemma embFun_clipSimple (N : PoissonRandomMeasure P ν) (a c : ℝ) (V : levySimpleModule N)
    (p : Ω × (ℝ × E)) :
    embFun N (clipSimple N a c V) p
      = (Set.Ioc a c ×ˢ Set.univ).indicator (fun _ ↦ (1 : ℝ)) p.2 * embFun N V p := by
  unfold embFun
  rw [clipSimple_coe, Finsupp.sum_mapDomain_index (fun b ↦ by funext q; simp)
    (fun b φ ψ ↦ by funext q; simp [add_mul])]
  simp only [Finsupp.sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [indexBox_clipIdx, indicator_inter_one]
  ring

/-- **The integral of the truncation** is `∑_b φ_b · Ñ(box b ∩ slab)`, pointwise. -/
lemma intSum_clipSimple (N : PoissonRandomMeasure P ν) (a c : ℝ) (V : levySimpleModule N) :
    intSum N (clipSimple N a c V)
      = fun ω ↦ ∑ b ∈ V.1.support, V.1 b ω * N.compensated (indexBox (clipIdx a c b)) ω := by
  unfold intSum
  rw [clipSimple_coe, Finsupp.sum_mapDomain_index (fun b ↦ by funext ω; simp)
    (fun b φ ψ ↦ by funext ω; simp [add_mul])]
  funext ω
  simp only [Finsupp.sum, Finset.sum_apply]

/-- The squared norm of the integrand embedding is the integral of the squared integrand. -/
lemma norm_emb_sq (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) :
    ‖emb N V‖ ^ 2 = ∫ p, (embFun N V p) ^ 2 ∂(P.prod (referenceIntensity ν)) := by
  change ‖(embLp N V : Lp ℝ 2 (P.prod (referenceIntensity ν)))‖ ^ 2 = _
  rw [lp_two_norm_sq]
  exact integral_congr_ae (by
    filter_upwards [(memLp_embFun N V).coeFn_toLp] with p hp; simp only [embLp]; rw [hp])

/-- The square of an indicator is at most one. -/
lemma indicator_sq_le_one {α : Type*} (s : Set α) (x : α) :
    (s.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ≤ 1 := by
  by_cases h : x ∈ s <;> simp [h]

/-- **Truncation does not increase the norm**: `‖∫ clip V dÑ‖ ≤ ‖emb V‖`. By the isometry the
left side is `‖emb (clip V)‖`, the `L²(P ⊗ ν̂)` norm of the integrand times a slab indicator. -/
lemma norm_intAssembly_clipSimple_le (N : PoissonRandomMeasure P ν) (a c : ℝ)
    (V : levySimpleModule N) : ‖intAssembly N (clipSimple N a c V)‖ ≤ ‖emb N V‖ := by
  rw [assembly_isometry]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_emb_sq, norm_emb_sq]
  refine integral_mono (memLp_embFun N _).integrable_sq (memLp_embFun N V).integrable_sq
    fun p ↦ ?_
  beta_reduce
  rw [embFun_clipSimple, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (indicator_sq_le_one _ _)

end MathFinLib
