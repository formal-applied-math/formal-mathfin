/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.Strassen
public import MathFinLib.Probability.Martingales.MarkovMartingale
public import MathFinLib.Probability.Martingales.Kellerer.Pasting
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.Probability.ProductMeasure

/-!
# The martingale laws with prescribed marginals

Fix the law `μ t` of a price vector at every date `t`. The laws of processes with these marginals
that are martingales for their raw filtration form a set, `martingaleLaws μ`. It has the four
properties that the selection of a Markov law needs: it is compact, it is nonempty when `μ` is a
peacock, it is stable under pasting at a date, and on `[0, 1]` a weakly continuous peacock gives all
its members one modulus of continuity in probability.

All proofs but the last test the martingale property on finitely many past values. A law with
marginals `μ` is a martingale law exactly when every position held from `s` to `t` has mean zero
against each product of bounded continuous functions of values at dates up to `s`. These tests are
closed conditions, a martingale kernel adds one date at a time without breaking them, and a product
splits at the pasting date into a past factor and a future factor.

The last proof reads time on the clock `c t = ∫ √(1 + ‖x‖²) dμ_t`. The gap between
`√(1 + ‖x‖²)` and its tangents bounds the squared distance, so a martingale moves little between
two dates at which the clock reads nearly the same. The clock is continuous because, by convex
order, the last law has the largest tails.

## Main definitions

* `ProcessLaw.martingaleLaws μ`: the laws of martingales, for their raw filtration, with
  marginals `μ`.

## Main results

* `ProcessLaw.isCompact_martingaleLaws`: with integrable marginals the martingale laws form a
  compact set.
* `ProcessLaw.nonempty_martingaleLaws`: every peacock is mimicked by a martingale, on any linearly
  ordered set of dates.
* `ProcessLaw.paste_mem_martingaleLaws`: pasting two martingale laws gives a martingale law.
* `ProcessLaw.equicontinuousInProbability_martingaleLaws`: the martingales that mimic a weakly
  continuous peacock on `[0, 1]` share a modulus of continuity in probability.

## References

* [Z. Liu, *A multidimensional Kellerer theorem for the raw natural
  filtration*][Liu2026Kellerer]

## Tags

martingale, peacock, convex order, mimicking, pasting, compactness, equicontinuity in probability,
Kellerer theorem, MSC 60G44, MSC 60B10, MSC 60E15
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal unitInterval

namespace MathFinLib

namespace ProcessLaw

/-- The laws of martingales, for their raw filtration, with marginals `μ`. -/
def martingaleLaws {T E : Type*} [Preorder T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : T → ProbabilityMeasure E) :
    Set (ProcessLaw T E) :=
  {P | P ∈ withMarginals μ ∧ Martingale (fun t (ω : T → E) ↦ ω t) Filtration.piLE P.toMeasure}

/-! ### Testing the martingale property on finitely many past values -/

section Cylinder

variable {T E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- A product of bounded continuous functions of one coordinate times an integrable payoff is
integrable. -/
lemma integrable_prod_mul [OpensMeasurableSpace E] {P : Measure (T → E)} (F : Finset T)
    (g : T → E →ᵇ ℝ) {Y : (T → E) → ℝ} (hY : Integrable Y P) :
    Integrable (fun ω ↦ (∏ i ∈ F, g i (ω i)) * Y ω) P := by
  exact hY.bdd_mul ((measurable_prod_cylinderEvents (subset_univ _) g).mono cylinderEvents_le_pi
    le_rfl).aestronglyMeasurable (ae_of_all _ (abs_prod_le F g))

end Cylinder

section Tests

variable {T E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- A payoff that is orthogonal to the products of bounded continuous functions of values in `S`
has mean zero on every event of `S`. -/
private lemma setIntegral_eq_zero_of_forall_prod {P : Measure (T → E)} {S : Set T}
    {Y : (T → E) → ℝ} (hY : Integrable Y P)
    (h : ∀ (F : Finset T) (g : T → E →ᵇ ℝ), (F : Set T) ⊆ S →
      ∫ ω, (∏ i ∈ F, g i (ω i)) * Y ω ∂P = 0)
    {A : Set (T → E)} (hA : MeasurableSet[cylinderEvents S] A) : ∫ ω in A, Y ω ∂P = 0 := by
  rw [cylinderEvents_eq_comap_domRestrict] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have hS : Measurable (S.domRestrict : (T → E) → S → E) := Set.measurable_restrict S
  set ν := P.withDensity fun ω ↦ ENNReal.ofReal (Y ω)
  set ν' := P.withDensity fun ω ↦ ENNReal.ofReal (-Y ω)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hY.2
  have hY' : Integrable (fun ω ↦ -Y ω) P := hY.neg
  have : IsFiniteMeasure ν' := isFiniteMeasure_withDensity_ofReal hY'.2
  have key : ν.map S.domRestrict = ν'.map S.domRestrict := by
    refine IsProjectiveLimit.unique (P := fun J ↦ (ν'.map S.domRestrict).map J.restrict)
      (fun J ↦ ?_) fun _ ↦ rfl
    refine ext_of_integral_prod_boundedContinuousFunction fun g ↦ ?_
    classical
    set F := J.map (Function.Embedding.subtype _)
    let g' : T → E →ᵇ ℝ := fun i ↦
      if hi : ∃ hS : i ∈ S, ⟨i, hS⟩ ∈ J then g ⟨⟨i, hi.1⟩, hi.2⟩ else 0
    have hg (ω : T → E) : ∏ i, g i (J.restrict (S.domRestrict ω) i) = ∏ i ∈ F, g' i (ω i) := by
      rw [Finset.prod_map, ← Finset.prod_coe_sort J]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [g']
    have hm : StronglyMeasurable fun x : J → E ↦ ∏ i, g i (x i) :=
      (by fun_prop : Measurable _).stronglyMeasurable
    have h0 := h F g' (by simp [F])
    have hp := integrable_prod_mul F g' hY.pos_part
    have hn := integrable_prod_mul F g' hY.neg_part
    simp_rw [Measure.map_map (Finset.measurable_restrict J) hS]
    rw [integral_map (by fun_prop) hm.aestronglyMeasurable,
      integral_map (by fun_prop) hm.aestronglyMeasurable]
    simp_rw [Function.comp_apply, hg]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hY.aemeasurable.ennreal_ofReal (by simp),
      integral_withDensity_eq_integral_toReal_smul₀ hY'.aemeasurable.ennreal_ofReal (by simp),
      ← sub_eq_zero, ← h0]
    simp_rw [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm (max _ _)]
    rw [← integral_sub hp hn]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [← mul_sub, max_zero_sub_eq_self]
  have hB' := congrArg (fun ρ ↦ ρ B) key
  simp only [Measure.map_apply hS hB, ν, ν', withDensity_apply _ (hS hB)] at hB'
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hY.integrableOn, hB', sub_self]

end Tests

section Characterisation

variable {T E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

omit [NormedAddCommGroup E] in
/-- Under a law with marginals `μ`, the value at `t` has law `μ t`. -/
private lemma measurePreserving_eval {μ : T → ProbabilityMeasure E} {P : ProcessLaw T E}
    (hP : P ∈ withMarginals μ) (t : T) :
    MeasurePreserving (fun ω : T → E ↦ ω t) P.toMeasure (μ t) :=
  ⟨measurable_pi_apply t, congrArg Subtype.val (hP t)⟩

omit [NormedAddCommGroup E] in
private lemma integrable_eval {μ : T → ProbabilityMeasure E} {P : ProcessLaw T E}
    (hP : P ∈ withMarginals μ) (t : T) {G : Type*} [NormedAddCommGroup G] {f : E → G}
    (hf : Integrable f (μ t : Measure E)) : Integrable (fun ω ↦ f (ω t)) P.toMeasure :=
  (measurePreserving_eval hP t).integrable_comp_of_integrable hf

omit [NormedAddCommGroup E] in
private lemma integral_eval {μ : T → ProbabilityMeasure E} {P : ProcessLaw T E}
    (hP : P ∈ withMarginals μ) (t : T) {f : E → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω t) ∂P.toMeasure = ∫ x, f x ∂(μ t : Measure E) := by
  have h := measurePreserving_eval hP t
  rw [← h.map_eq, integral_map h.aemeasurable hf.aestronglyMeasurable]

variable [NormedSpace ℝ E]

/-- Given the values at the dates in `F`, holding any position from `s` to `t` has mean zero. -/
private def IsFair (P : ProcessLaw T E) (F : Finset T) (s t : T) : Prop :=
  ∀ (g : T → E →ᵇ ℝ) (l : E →L[ℝ] ℝ),
    ∫ ω, (∏ i ∈ F, g i (ω i)) * l (ω t) ∂P.toMeasure =
      ∫ ω, (∏ i ∈ F, g i (ω i)) * l (ω s) ∂P.toMeasure

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : T → ProbabilityMeasure E}
  {P : ProcessLaw T E}

omit [BorelSpace E] in
/-- Under a martingale law, holding from `s` to `t` any bounded position known at `s` has mean
zero. -/
private lemma integral_mul_eq_of_martingale [Preorder T]
    (h : Martingale (fun t (ω : T → E) ↦ ω t) Filtration.piLE P.toMeasure) {s t : T}
    (hst : s ≤ t) {G : (T → E) → ℝ} (hG : Measurable[cylinderEvents (Iic s)] G)
    {C : ℝ} (hb : ∀ ω, |G ω| ≤ C) (l : E →L[ℝ] ℝ) :
    ∫ ω, G ω * l (ω t) ∂P.toMeasure = ∫ ω, G ω * l (ω s) ∂P.toMeasure := by
  rw [← integral_mul_condExp cylinderEvents_le_pi (l.integrable_comp (h.integrable t)) hG hb]
  refine integral_congr_ae ?_
  filter_upwards [l.comp_condExp_comm (m := cylinderEvents (Iic s)) (h.integrable t),
    piLE_eq_cylinderEvents (E := E) s ▸ h.condExp_ae_eq hst] with ω h₁ h₂
  exact congrArg _ (h₁.symm.trans (congrArg l h₂))

/-- **A martingale law is one under which every position is fair given finitely many past
values.** -/
private lemma mem_martingaleLaws_iff [Preorder T] (hμ : ∀ t, Integrable id (μ t : Measure E)) :
    P ∈ martingaleLaws μ ↔ P ∈ withMarginals μ ∧
      ∀ ⦃s t : T⦄, s ≤ t → ∀ F : Finset T, (F : Set T) ⊆ Iic s → IsFair P F s t := by
  refine and_congr_right fun hP ↦ ?_
  have hi (t : T) : Integrable (fun ω : T → E ↦ ω t) P.toMeasure := integrable_eval hP t (hμ t)
  refine ⟨fun h s t hst F hF g l ↦
    integral_mul_eq_of_martingale h hst (measurable_prod_cylinderEvents hF g) (abs_prod_le F g) l,
    fun h ↦ ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩⟩
  · rw [piLE_eq_cylinderEvents]
    exact (measurable_cylinderEvent_apply self_mem_Iic).stronglyMeasurable
  · rw [piLE_eq_cylinderEvents]
    refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi (hi t)
      (fun _ _ _ ↦ (hi s).integrableOn) (fun A hA _ ↦ ?_)
      (measurable_cylinderEvent_apply self_mem_Iic).stronglyMeasurable.aestronglyMeasurable).symm
    rw [← sub_eq_zero, ← integral_sub (hi s).integrableOn (hi t).integrableOn]
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l ↦ ?_
    have hd : Integrable (fun ω : T → E ↦ ω s - ω t) P.toMeasure := (hi s).sub (hi t)
    rw [← l.integral_comp_comm hd.integrableOn]
    refine setIntegral_eq_zero_of_forall_prod (l.integrable_comp hd) (fun F g hF ↦ ?_) hA
    simp_rw [map_sub, mul_sub]
    rw [integral_sub (integrable_prod_mul F g (l.integrable_comp (hi s)))
      (integrable_prod_mul F g (l.integrable_comp (hi t))), h hst F hF g l, sub_self]

end Characterisation

/-! ### Compactness -/

section Compact

variable {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : T → ProbabilityMeasure E}

/-- With the marginals fixed, the expectation of an integrable function of one value times bounded
continuous functions of others is continuous in the law: truncate, uniformly over the family. -/
private lemma continuousOn_integral_prod_mul (F : Finset T) (g : T → E →ᵇ ℝ) (t : T) {f : E → ℝ}
    (hf : Measurable f) (hi : Integrable f (μ t : Measure E)) :
    ContinuousOn (fun P : ProcessLaw T E ↦ ∫ ω, (∏ i ∈ F, g i (ω i)) * f (ω t) ∂P.toMeasure)
      (withMarginals μ) := by
  set C := ∏ i ∈ F, ‖g i‖
  have hC : ∀ ω : T → E, |∏ i ∈ F, g i (ω i)| ≤ C := abs_prod_le F g
  let A (n : ℕ) : Set E := {x | |f x| ≤ n}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hf.norm measurable_const
  have hlim : Tendsto (fun n ↦ C * ∫ x, |f x - (A n).indicator f x| ∂(μ t : Measure E)) atTop
      (𝓝 0) := by
    simpa using (tendsto_integral_abs_sub_indicator hf hi).const_mul C
  refine TendstoUniformlyOn.continuousOn (p := atTop)
    (F := fun (n : ℕ) (P : ProcessLaw T E) ↦
      ∫ ω, (∏ i ∈ F, g i (ω i)) * (A n).indicator f (ω t) ∂P.toMeasure) ?_
    (Eventually.of_forall fun n ↦ ?_).frequently
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      ((tendsto_order.1 hlim).2 ε hε).mono fun n hn P hP ↦ lt_of_le_of_lt ?_ hn
    have h₁ := integrable_eval hP t hi
    have h₂ := integrable_eval hP t (hi.indicator (hA n))
    rw [dist_eq_norm, ← integral_sub (integrable_prod_mul F g h₁) (integrable_prod_mul F g h₂),
      ← integral_eval hP t (f := fun x ↦ |f x - (A n).indicator f x|)
        (hf.sub (hf.indicator (hA n))).norm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((h₁.sub h₂).abs.const_mul C) (ae_of_all _ fun ω ↦ ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)
  · have h := continuousOn_integral_cylinder_mul μ F
      (∏ i : F, (g i).compContinuous ⟨fun x ↦ x i, continuous_apply i⟩) t (hf.indicator (hA n))
      ⟨n, fun x ↦ by
        by_cases hx : x ∈ A n
        · rw [indicator_of_mem hx]
          exact hx
        · simp [hx]⟩
    refine h.congr fun P _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [← Finset.prod_coe_sort F]

/-- Fair positions are a closed condition on laws with fixed integrable marginals. -/
private lemma isClosed_setOf_isFair (hμ : ∀ t, Integrable id (μ t : Measure E))
    (D : Finset T → T → T → Prop) :
    IsClosed {P : ProcessLaw T E | P ∈ withMarginals μ ∧ ∀ F s t, D F s t → IsFair P F s t} := by
  have h (F : Finset T) (s t : T) (g : T → E →ᵇ ℝ) (l : E →L[ℝ] ℝ) :=
    ((continuousOn_integral_prod_mul F g t l.continuous.measurable
      (l.integrable_comp (hμ t))).sub (continuousOn_integral_prod_mul F g s l.continuous.measurable
      (l.integrable_comp (hμ s)))).preimage_isClosed_of_isClosed (isClosed_withMarginals μ)
      isClosed_singleton (t := {0})
  convert (isClosed_withMarginals μ).inter (isClosed_iInter fun F ↦ isClosed_iInter fun s ↦
    isClosed_iInter fun t ↦ isClosed_iInter fun _ : D F s t ↦ isClosed_iInter fun g ↦
    isClosed_iInter fun l ↦ h F s t g l) using 1
  ext P
  simp only [IsFair, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  exact and_congr_right fun hP ↦ by simp [hP, sub_eq_zero]

end Compact

section General

variable {T E : Type*} [LinearOrder T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : T → ProbabilityMeasure E}

/-- Martingale laws with integrable fixed marginals form a compact set. -/
theorem isCompact_martingaleLaws (hμ : ∀ t, Integrable id (μ t : Measure E)) :
    IsCompact (martingaleLaws μ) := by
  refine (isCompact_withMarginals μ).of_isClosed_subset ?_ fun P hP ↦ hP.1
  convert isClosed_setOf_isFair hμ fun F s t ↦ s ≤ t ∧ (F : Set T) ⊆ Iic s using 1
  ext P
  rw [mem_martingaleLaws_iff hμ]
  exact and_congr_right fun _ ↦
    ⟨fun h F s t hD ↦ h hD.1 F hD.2, fun h s t hst F hF ↦ h F s t ⟨hst, hF⟩⟩

/-! ### Existence -/

/-- The laws with marginals `μ` that are fair as far as the dates in `D` can tell. -/
private def fairOn (μ : T → ProbabilityMeasure E) (D : Finset T) : Set (ProcessLaw T E) :=
  {P | P ∈ withMarginals μ ∧ ∀ (F : Finset T) s t,
    s ≤ t ∧ (F : Set T) ⊆ Iic s ∧ F ⊆ D ∧ s ∈ D ∧ t ∈ D → IsFair P F s t}

/-- **One more date.** Move the value at the last date `s` of `D` by a martingale kernel from
`μ s` to `μ t` and write the result at the date `t`. -/
private lemma exists_mem_fairOn_insert [DecidableEq T] (hμ : IsPeacock μ) {D : Finset T} {s t : T}
    (hs : s ∈ D) (hD : ∀ u ∈ D, u ≤ s) (hst : s < t) {P : ProcessLaw T E} (hP : P ∈ fairOn μ D) :
    (fairOn μ (insert t D)).Nonempty := by
  obtain ⟨κ, hκ, hκμ, hκm⟩ := (hμ.convexOrder hst.le).exists_martingaleKernel
    (hμ.integrable_id s) (hμ.integrable_id t)
  have hes : Measurable fun ω : T → E ↦ ω s := measurable_pi_apply s
  let η := κ.comap (fun ω : T → E ↦ ω s) hes
  let ν := P.toMeasure ⊗ₘ η
  let φ (p : (T → E) × E) : T → E := Function.update p.1 t p.2
  have hφ : Measurable φ := measurable_update'
  let Q : ProcessLaw T E := ⟨ν.map φ⟩
  have hfst : ν.map Prod.fst = P.toMeasure := Measure.fst_compProd ..
  have hsnd : ν.map Prod.snd = μ t := by
    have h : η = κ ∘ₖ Kernel.deterministic (fun ω : T → E ↦ ω s) hes :=
      (Kernel.comp_deterministic_eq_comap κ hes).symm
    rw [← hκμ, ← (measurePreserving_eval hP.1 s).map_eq, ← Measure.deterministic_comp_eq_map hes,
      Measure.comp_assoc, ← h]
    exact Measure.snd_compProd ..
  have hQ : Q ∈ withMarginals μ := fun u ↦ Subtype.ext <| by
    change (ν.map φ).map (fun ω ↦ ω u) = μ u
    rw [Measure.map_map (measurable_pi_apply u) hφ]
    rcases eq_or_ne u t with rfl | hu
    · rw [← hsnd]
      congr 1
      ext p
      simp [φ]
    · rw [← (measurePreserving_eval hP.1 u).map_eq, ← hfst,
        Measure.map_map (measurable_pi_apply u) measurable_fst]
      congr 1
      ext p
      simp [φ, hu]
  refine ⟨Q, hQ, fun F u v ⟨huv, hF, hFD, hu, hv⟩ g l ↦ ?_⟩
  rcases huv.eq_or_lt with rfl | huv
  · rfl
  have hle (w : T) (hw : w ∈ insert t D) : w ≤ t := by
    rcases Finset.mem_insert.1 hw with rfl | hw
    exacts [le_rfl, (hD w hw).trans hst.le]
  have hut : u < t := huv.trans_le (hle v hv)
  have huD : u ∈ D := Finset.mem_of_mem_insert_of_ne hu hut.ne
  have hFt (i : T) (hi : i ∈ F) : i ≠ t := ((hF hi).trans_lt hut).ne
  have hFD' : F ⊆ D := fun i hi ↦ Finset.mem_of_mem_insert_of_ne (hFD hi) (hFt i hi)
  have hm (w : T) : Measurable fun ω : T → E ↦ (∏ i ∈ F, g i (ω i)) * l (ω w) := by fun_prop
  have hG (p : (T → E) × E) : ∏ i ∈ F, g i (φ p i) = ∏ i ∈ F, g i (p.1 i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [φ, hFt i hi]
  have hold (w : T) (hw : w ≠ t) : ∫ ω, (∏ i ∈ F, g i (ω i)) * l (ω w) ∂Q.toMeasure =
      ∫ ω, (∏ i ∈ F, g i (ω i)) * l (ω w) ∂P.toMeasure := by
    rw [← hfst, integral_map hφ.aemeasurable (hm w).aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable (hm w).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp only [hG]; simp [φ, hw])
  rcases eq_or_ne v t with rfl | hvt
  · rw [hold u hut.ne, ← hP.2 F u s ⟨hD u huD, hF, hFD', huD, hs⟩ g l]
    have hi := (integrable_map_measure (hm v).aestronglyMeasurable hφ.aemeasurable).1
      (integrable_prod_mul F g (integrable_eval hQ v (l.integrable_comp (hμ.integrable_id v))))
    have hφ' (p : (T → E) × E) : (∏ i ∈ F, g i (φ p i)) * l (φ p v) =
        (∏ i ∈ F, g i (p.1 i)) * l p.2 := by
      rw [hG]; simp [φ]
    simp only [Function.comp_def, hφ'] at hi
    rw [integral_map hφ.aemeasurable (hm v).aestronglyMeasurable]
    simp_rw [hφ']
    rw [Measure.integral_compProd hi]
    refine integral_congr_ae ?_
    filter_upwards [(measurePreserving_eval hP.1 s).quasiMeasurePreserving.ae hκm] with ω hω
    simp only [η, Kernel.comap_apply]
    rw [integral_const_mul]
    exact congrArg _ ((l.integral_comp_comm hω.1).trans (congrArg l hω.2))
  · rw [hold u hut.ne, hold v hvt]
    exact hP.2 F u v ⟨huv.le, hF, hFD', huD, Finset.mem_of_mem_insert_of_ne hv hvt⟩ g l

private lemma nonempty_fairOn (hμ : IsPeacock μ) (D : Finset T) : (fairOn μ D).Nonempty := by
  classical
  induction D using Finset.induction_on_max with
  | empty =>
    refine ⟨⟨Measure.infinitePi fun t ↦ (μ t : Measure E)⟩, fun t ↦ Subtype.ext ?_, ?_⟩
    · exact Measure.infinitePi_map_eval _ t
    · simp
  | insert t D hD ih =>
    obtain ⟨P, hP⟩ := ih
    rcases D.eq_empty_or_nonempty with rfl | hne
    · refine ⟨P, hP.1, fun F s u ⟨_, _, _, hs, hu⟩ ↦ ?_⟩
      obtain rfl : s = u := by simp_all
      exact fun _ _ ↦ rfl
    · exact exists_mem_fairOn_insert hμ (D.max'_mem hne) (fun u hu ↦ D.le_max' u hu)
        (hD _ (D.max'_mem hne)) hP

/-- **Every peacock is mimicked by a martingale**, on any linearly ordered set of dates. -/
theorem nonempty_martingaleLaws (hμ : IsPeacock μ) : (martingaleLaws μ).Nonempty := by
  classical
  have hcl (D : Finset T) : IsClosed (fairOn μ D) := isClosed_setOf_isFair hμ.integrable_id _
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fairOn μ)
    (fun D D' ↦ ⟨D ∪ D',
      fun P hP ↦ ⟨hP.1, fun F s t h ↦ hP.2 F s t ⟨h.1, h.2.1, h.2.2.1.trans D.subset_union_left,
        Finset.mem_union_left _ h.2.2.2.1, Finset.mem_union_left _ h.2.2.2.2⟩⟩,
      fun P hP ↦ ⟨hP.1, fun F s t h ↦ hP.2 F s t ⟨h.1, h.2.1, h.2.2.1.trans D.subset_union_right,
        Finset.mem_union_right _ h.2.2.2.1, Finset.mem_union_right _ h.2.2.2.2⟩⟩⟩)
    (nonempty_fairOn hμ)
    (fun D ↦ (isCompact_withMarginals μ).of_isClosed_subset (hcl D) fun P hP ↦ hP.1) hcl
  rw [mem_iInter] at hP
  refine ⟨P, (mem_martingaleLaws_iff hμ.integrable_id).2 ⟨(hP ∅).1, fun s t hst F hF ↦ ?_⟩⟩
  exact (hP (insert s (insert t F))).2 F s t ⟨hst, hF, fun i hi ↦ by simp [hi], by simp, by simp⟩

/-! ### Stability under pasting -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The Markov property of a pasting at `r` extends from bounded to integrable payoffs. -/
private lemma IsPasting.condExp_eq_of_integrable {r : T} {P Q R : ProcessLaw T E}
    (h : IsPasting r P Q R) {V : (T → E) → ℝ} (hV : Measurable[cylinderEvents (Ici r)] V)
    (hi : Integrable V R.toMeasure) :
    (R.toMeasure)[V | cylinderEvents (Iic r)] =ᵐ[R.toMeasure]
      (R.toMeasure)[V | cylinderEvents {r}] := by
  have hV' : Measurable V := hV.mono cylinderEvents_le_pi le_rfl
  let W (n : ℕ) : (T → E) → ℝ := {ω | |V ω| ≤ n}.indicator V
  have hWm (n : ℕ) : Measurable[cylinderEvents (Ici r)] (W n) :=
    hV.indicator (hV (measurableSet_le measurable_norm measurable_const :
      MeasurableSet {x : ℝ | ‖x‖ ≤ n}))
  have hWi (n : ℕ) : Integrable (W n) R.toMeasure :=
    hi.indicator (measurableSet_le hV'.norm measurable_const)
  have hle (n : ℕ) : ∫ ω, |(R.toMeasure)[V | cylinderEvents (Iic r)] ω -
      (R.toMeasure)[V | cylinderEvents {r}] ω| ∂R.toMeasure ≤
        2 * ∫ ω, |V ω - W n ω| ∂R.toMeasure := by
    have hW := h.condExp_eq (W n) (hWm n) ⟨n, fun ω ↦ by
      by_cases hω : |V ω| ≤ n <;> simp [W, hω]⟩
    calc _ = ∫ ω, |(R.toMeasure)[V - W n | cylinderEvents (Iic r)] ω -
          (R.toMeasure)[V - W n | cylinderEvents {r}] ω| ∂R.toMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hW, condExp_sub hi (hWi n) (cylinderEvents (Iic r)),
            condExp_sub hi (hWi n) (cylinderEvents {r})] with ω h₁ h₂ h₃
          simp only [h₂, h₃, Pi.sub_apply, h₁, sub_sub_sub_cancel_right]
      _ ≤ ∫ ω, (|(R.toMeasure)[V - W n | cylinderEvents (Iic r)] ω| +
          |(R.toMeasure)[V - W n | cylinderEvents {r}] ω|) ∂R.toMeasure :=
          integral_mono (integrable_condExp.sub integrable_condExp).abs
            (integrable_condExp.abs.add integrable_condExp.abs) fun ω ↦ abs_sub _ _
      _ ≤ _ := by
          rw [integral_add integrable_condExp.abs integrable_condExp.abs, two_mul]
          exact add_le_add (integral_abs_condExp_le _) (integral_abs_condExp_le _)
  have h0 := ge_of_tendsto' ((tendsto_integral_abs_sub_indicator hV' hi).const_mul 2) hle
  rw [mul_zero] at h0
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
    (integrable_condExp.sub integrable_condExp).abs).1 (h0.antisymm (integral_nonneg fun _ ↦
      abs_nonneg _))
  exact h1.mono fun ω hω ↦ sub_eq_zero.1 (abs_eq_zero.1 hω)

/-- Pasting two martingale laws gives a martingale law. -/
theorem paste_mem_martingaleLaws (hμ : ∀ t, Integrable id (μ t : Measure E))
    {P Q : ProcessLaw T E} (hP : P ∈ martingaleLaws μ) (hQ : Q ∈ martingaleLaws μ) (r : T) :
    paste r P Q ∈ martingaleLaws μ := by
  have hR := isPasting_paste ((hP.1 r).trans (hQ.1 r).symm)
  have hRm := paste_mem_withMarginals hP.1 hQ.1 r
  set R := paste r P Q
  have hl {S : Set T} {t : T} (ht : t ∈ S) (l : E →L[ℝ] ℝ) :
      Measurable[cylinderEvents S] fun ω : T → E ↦ l (ω t) :=
    l.continuous.measurable.comp (measurable_cylinderEvent_apply ht)
  have past {s t : T} (hst : s ≤ t) (ht : t ≤ r) {F : Finset T} (hF : (F : Set T) ⊆ Iic s) :
      IsFair R F s t := fun g l ↦ by
    have hF' : (F : Set T) ⊆ Iic r := hF.trans (Iic_subset_Iic.2 (hst.trans ht))
    have hRP {u : T} (hu : u ∈ Iic r) := integral_eq_of_agree cylinderEvents_le_pi
      hR.past ((measurable_prod_cylinderEvents hF' g).mul (hl hu l))
    exact (hRP ht).trans
      ((integral_mul_eq_of_martingale hP.2 hst (measurable_prod_cylinderEvents hF g)
      (abs_prod_le F g) l).trans (hRP (hst.trans ht)).symm)
  have future {s t : T} (hst : s ≤ t) (hs : r ≤ s) {F : Finset T} (hF : (F : Set T) ⊆ Iic s) :
      IsFair R F s t := fun g l ↦ by
    have hF₁ : ((F.filter (· ≤ r) : Finset T) : Set T) ⊆ Iic r := fun i hi ↦
      (Finset.mem_filter.1 hi).2
    have hF₂ : ((F.filter (¬ · ≤ r) : Finset T) : Set T) ⊆ Ici r := fun i hi ↦
      (not_le.1 (Finset.mem_filter.1 hi).2).le
    have hF₂' : ((F.filter (¬ · ≤ r) : Finset T) : Set T) ⊆ Iic s := fun i hi ↦
      hF (Finset.mem_filter.1 hi).1
    let G₂ (ω : T → E) : ℝ := ∏ i ∈ F.filter (¬ · ≤ r), g i (ω i)
    let V (ω : T → E) : ℝ := G₂ ω * (l (ω t) - l (ω s))
    have hi {R : ProcessLaw T E} (hR : R ∈ withMarginals μ) (u : T) :
        Integrable (fun ω : T → E ↦ l (ω u)) R.toMeasure :=
      integrable_eval hR u (l.integrable_comp (hμ u))
    have hVm : Measurable[cylinderEvents (Ici r)] V :=
      (measurable_prod_cylinderEvents hF₂ g).mul ((hl (hs.trans hst) l).sub (hl hs l))
    have hVi : Integrable V R.toMeasure :=
      integrable_prod_mul _ g ((hi hRm t).sub (hi hRm s))
    have hV0 : (R.toMeasure)[V | cylinderEvents {r}] =ᵐ[R.toMeasure] 0 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi hVi
        (fun _ _ _ ↦ integrableOn_zero) (fun B hB _ ↦ ?_) aestronglyMeasurable_zero).symm
      have hBr : MeasurableSet[cylinderEvents (Ici r)] B :=
        cylinderEvents_mono (singleton_subset_iff.2 self_mem_Ici) B hB
      have hBs : MeasurableSet[cylinderEvents (Iic s)] B :=
        cylinderEvents_mono (singleton_subset_iff.2 hs) B hB
      have hb (ω : T → E) : |B.indicator G₂ ω| ≤ ∏ i ∈ F with ¬ i ≤ r, ‖g i‖ :=
        (norm_indicator_le_norm_self G₂ ω).trans (abs_prod_le _ g ω)
      have hm : Measurable[cylinderEvents (Iic s)] (B.indicator G₂) :=
        (measurable_prod_cylinderEvents hF₂' g).indicator hBs
      have hQi (u : T) : Integrable (fun ω ↦ B.indicator G₂ ω * l (ω u)) Q.toMeasure :=
        (hi hQ.1 u).bdd_mul (hm.mono cylinderEvents_le_pi le_rfl).aestronglyMeasurable
          (ae_of_all _ hb)
      have hVB (ω : T → E) : B.indicator V ω =
          B.indicator G₂ ω * l (ω t) - B.indicator G₂ ω * l (ω s) := by
        by_cases hω : ω ∈ B <;> simp [V, hω, mul_sub]
      rw [← integral_indicator (f := V) (cylinderEvents_le_pi B hB),
        integral_eq_of_agree cylinderEvents_le_pi hR.future (hVm.indicator hBr)]
      simp_rw [hVB]
      rw [integral_sub (hQi t) (hQi s), integral_mul_eq_of_martingale hQ.2 hst hm hb l]
      simp
    have h0 : ∫ ω, (∏ i ∈ F.filter (· ≤ r), g i (ω i)) * V ω ∂R.toMeasure = 0 := by
      rw [← integral_mul_condExp cylinderEvents_le_pi hVi (measurable_prod_cylinderEvents hF₁ g)
        (abs_prod_le _ g)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hR.condExp_eq_of_integrable hVm hVi, hV0] with ω h₁ h₂
      simp [h₁, h₂]
    rw [← sub_eq_zero, ← integral_sub (integrable_prod_mul F g (hi hRm t))
      (integrable_prod_mul F g (hi hRm s)), ← h0]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [V, G₂]
    rw [← mul_sub, ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]
  refine (mem_martingaleLaws_iff hμ).2 ⟨hRm, fun s t hst F hF ↦ ?_⟩
  rcases le_total t r with ht | ht
  · exact past hst ht hF
  rcases le_total r s with hs | hs
  · exact future hst hs hF
  · exact fun g l ↦ (future ht le_rfl (hF.trans (Iic_subset_Iic.2 hs)) g l).trans
      (past hs le_rfl hF g l)

end General

/-! ### A common modulus of continuity -/

section Modulus

/-- The clock of a peacock: a strictly convex function of linear growth. -/
private noncomputable def clock {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ := √(1 + ‖x‖ ^ 2)

private lemma continuous_clock {E : Type*} [NormedAddCommGroup E] :
    Continuous (clock : E → ℝ) := by
  unfold clock; fun_prop

private lemma clock_sq {E : Type*} [NormedAddCommGroup E] (x : E) : clock x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma clock_pos {E : Type*} [NormedAddCommGroup E] (x : E) : 0 < clock x :=
  Real.sqrt_pos.2 (by positivity)

private lemma norm_le_clock {E : Type*} [NormedAddCommGroup E] (x : E) : ‖x‖ ≤ clock x :=
  Real.le_sqrt_of_sq_le (by linarith)

private lemma clock_le {E : Type*} [NormedAddCommGroup E] (x : E) : clock x ≤ 1 + ‖x‖ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg x]⟩

private lemma integrable_clock {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] (h : Integrable id ν) :
    Integrable clock ν :=
  ((integrable_const 1).add h.norm).mono' continuous_clock.measurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (clock_pos x)]
      exact clock_le x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The clock lies above its tangents, by an amount that controls the distance. -/
private lemma norm_sub_sq_le_clock (u v : E) :
    ‖v - u‖ ^ 2 ≤ 2 * clock u ^ 2 * clock v *
      (clock v - clock u - inner ℝ ((clock u)⁻¹ • u) (v - u)) := by
  have ha := clock_pos u
  have hb := clock_pos v
  have ha2 := clock_sq u
  have hb2 := clock_sq v
  have hcs : inner ℝ u v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  have hD : 2 * clock u ^ 2 * clock v *
      (clock v - clock u - inner ℝ ((clock u)⁻¹ • u) (v - u)) =
        2 * (clock u * clock v) * (clock u * clock v - (1 + inner ℝ u v)) := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
    field_simp
    linear_combination -ha2
  rw [hD, norm_sub_rev, norm_sub_sq_real]
  set a := clock u
  set b := clock v
  set p : ℝ := inner ℝ u v
  have hsq : (a * b) ^ 2 = (1 + ‖u‖ ^ 2) * (1 + ‖v‖ ^ 2) := by rw [mul_pow, ha2, hb2]
  have hab : 0 < a * b := mul_pos ha hb
  have hle : 1 + p ≤ a * b := by
    refine le_of_sq_le_sq ?_ hab.le
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), abs_real_inner_le_norm u v, le_abs_self p]
  nlinarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A martingale moves by more than `η` with a probability controlled by the clock. -/
private lemma measureReal_le_clock {T : Type*} [Preorder T] {μ : T → ProbabilityMeasure E}
    (hμ : ∀ t, Integrable id (μ t : Measure E)) {P : ProcessLaw T E} (hP : P ∈ martingaleLaws μ)
    {s t : T} (hst : s ≤ t) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    P.toMeasure.real {ω | η ≤ dist (ω s) (ω t)} ≤
      (∫ x, clock x ∂(μ s : Measure E) + ∫ x, clock x ∂(μ t : Measure E)) / ρ +
        2 * ρ ^ 3 / η ^ 2 *
          (∫ x, clock x ∂(μ t : Measure E) - ∫ x, clock x ∂(μ s : Measure E)) := by
  have hc (u : T) := integrable_eval hP.1 u (integrable_clock (hμ u))
  have hi (u : T) := hP.2.integrable u
  let h (ω : T → E) : E := (clock (ω s))⁻¹ • ω s
  have hh : StronglyMeasurable[cylinderEvents (Iic s)] h :=
    (((continuous_clock.inv₀ fun x : E ↦ (clock_pos x).ne').smul continuous_id).measurable.comp
      (measurable_cylinderEvent_apply self_mem_Iic)).stronglyMeasurable
  have hh1 (ω : T → E) : ‖h ω‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (clock_pos _).le, inv_mul_le_one₀ (clock_pos _)]
    exact norm_le_clock _
  have hhi : Integrable (fun ω ↦ inner ℝ (h ω) (ω t - ω s)) P.toMeasure :=
    ((hi t).sub (hi s)).norm.mono'
      ((hh.mono cylinderEvents_le_pi).aestronglyMeasurable.inner ((hi t).sub (hi s)).1)
      (ae_of_all _ fun ω ↦ (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hh1 ω)))
  have h0 : ∫ ω, inner ℝ (h ω) (ω t - ω s) ∂P.toMeasure = 0 := by
    rw [← integral_condExp (cylinderEvents_le_pi (Δ := Iic s))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ)
      (cylinderEvents_le_pi (Δ := Iic s)) hh ((hi t).sub (hi s)) 1 (ae_of_all _ hh1),
      condExp_sub (hi t) (hi s) (cylinderEvents (Iic s)),
      hP.2.condExp_ae_eq hst, hP.2.condExp_ae_eq (le_refl s)] with ω h₁ h₂ h₃ h₄
    refine h₁.trans ?_
    rw [h₂, Pi.sub_apply, ← piLE_eq_cylinderEvents, h₃, h₄, sub_self, map_zero, Pi.zero_apply]
  let D (ω : T → E) : ℝ := clock (ω t) - clock (ω s) - inner ℝ (h ω) (ω t - ω s)
  have hDi : Integrable D P.toMeasure := ((hc t).sub (hc s)).sub hhi
  have hDc : ∫ ω, D ω ∂P.toMeasure =
      ∫ ω, clock (ω t) ∂P.toMeasure - ∫ ω, clock (ω s) ∂P.toMeasure := by
    refine (integral_sub ((hc t).sub (hc s)) hhi).trans ?_
    rw [h0, sub_zero]
    exact integral_sub (hc t) (hc s)
  have hS : Integrable (fun ω : T → E ↦ (clock (ω s) + clock (ω t)) / ρ) P.toMeasure :=
    ((hc s).add (hc t)).div_const ρ
  have hD (ω : T → E) : ‖ω t - ω s‖ ^ 2 ≤ 2 * clock (ω s) ^ 2 * clock (ω t) * D ω :=
    norm_sub_sq_le_clock (ω s) (ω t)
  have hD0 (ω : T → E) : 0 ≤ D ω :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hD ω))
      (mul_pos (mul_pos two_pos (pow_pos (clock_pos _) 2)) (clock_pos _))
  have hA : MeasurableSet {ω : T → E | η ≤ dist (ω s) (ω t)} :=
    measurableSet_le measurable_const ((measurable_pi_apply s).dist (measurable_pi_apply t))
  have hpt (ω : T → E) : {ω : T → E | η ≤ dist (ω s) (ω t)}.indicator 1 ω ≤
      (clock (ω s) + clock (ω t)) / ρ + 2 * ρ ^ 3 / η ^ 2 * D ω := by
    have hs := clock_pos (ω s)
    have ht := clock_pos (ω t)
    have h₁ : 0 ≤ (clock (ω s) + clock (ω t)) / ρ := by positivity
    have h₂ : 0 ≤ 2 * ρ ^ 3 / η ^ 2 * D ω := mul_nonneg (by positivity) (hD0 ω)
    by_cases hω : η ≤ dist (ω s) (ω t)
    · rw [indicator_of_mem (by exact hω), Pi.one_apply]
      by_cases hρ' : ρ ≤ clock (ω s) + clock (ω t)
      · exact le_add_of_le_of_nonneg ((one_le_div hρ).2 hρ') h₂
      · refine le_add_of_nonneg_of_le h₁ ?_
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        rw [dist_comm, dist_eq_norm] at hω
        calc η ^ 2 ≤ ‖ω t - ω s‖ ^ 2 := pow_le_pow_left₀ hη.le hω 2
          _ ≤ 2 * clock (ω s) ^ 2 * clock (ω t) * D ω := hD ω
          _ ≤ 2 * ρ ^ 2 * ρ * D ω := by
            have := hD0 ω
            gcongr <;> linarith
          _ = 2 * ρ ^ 3 * D ω := by ring
    · rw [indicator_of_notMem (by exact hω)]
      exact add_nonneg h₁ h₂
  calc P.toMeasure.real {ω | η ≤ dist (ω s) (ω t)}
      = ∫ ω, {ω : T → E | η ≤ dist (ω s) (ω t)}.indicator 1 ω ∂P.toMeasure :=
        (integral_indicator_one hA).symm
    _ ≤ ∫ ω, ((clock (ω s) + clock (ω t)) / ρ + 2 * ρ ^ 3 / η ^ 2 * D ω) ∂P.toMeasure :=
        integral_mono ((integrable_const 1).indicator hA) (hS.add (hDi.const_mul _)) hpt
    _ = _ := by
        rw [integral_add hS (hDi.const_mul _), integral_div, integral_add (hc s) (hc t),
          integral_const_mul, hDc, integral_eval hP.1 s continuous_clock.measurable,
          integral_eval hP.1 t continuous_clock.measurable]

omit [FiniteDimensional ℝ E] in
/-- The clock of a weakly continuous peacock on `[0, 1]` runs continuously: the last law of a
peacock has the largest tails. -/
private lemma continuous_integral_clock {μ : I → ProbabilityMeasure E} (hμ : IsPeacock μ)
    (hc : Continuous μ) : Continuous fun t ↦ ∫ x, clock x ∂(μ t : Measure E) := by
  have hψ (n : ℕ) (t : I) : Integrable (fun x : E ↦ max (‖x‖ - n) 0) (μ t : Measure E) :=
    ((hμ.integrable_id t).norm.sub (integrable_const _)).pos_part
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, max (‖x‖ - n) 0 ∂(μ 1 : Measure E)) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n : ℕ ↦ ∫ x, max (‖x‖ - n) 0 ∂(μ 1 : Measure E)) atTop
        (𝓝 (∫ _, 0 ∂(μ 1 : Measure E))) by simpa using h
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖) (fun n ↦ (hψ n 1).1)
      (hμ.integrable_id 1).norm (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ n.cast_nonneg) (norm_nonneg x)
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      exact (max_eq_right (sub_nonpos.2 (hN.trans (Nat.cast_le.2 hn)))).symm
  refine TendstoUniformly.continuous (p := atTop)
    (F := fun (n : ℕ) t ↦ ∫ x, (clock x - max (‖x‖ - n) 0) ∂(μ t : Measure E)) ?_
    (Eventually.of_forall fun n ↦ ?_).frequently
  · refine Metric.tendstoUniformly_iff.2 fun ε hε ↦
      ((tendsto_order.1 hlim).2 ε hε).mono fun n hn t ↦ lt_of_le_of_lt ?_ hn
    have h0 : 0 ≤ ∫ x, max (‖x‖ - n) 0 ∂(μ t : Measure E) :=
      integral_nonneg fun _ ↦ le_max_right _ _
    rw [integral_sub (integrable_clock (hμ.integrable_id t)) (hψ n t), dist_eq_norm,
      sub_sub_cancel, Real.norm_of_nonneg h0]
    refine hμ.convexOrder unitInterval.le_one' ?_ (hψ n t) (hψ n 1)
    exact ((convexOn_norm convex_univ).add_const (-(n : ℝ))).sup (convexOn_const 0 convex_univ)
  · let f : E →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ clock x - max (‖x‖ - n) 0)
      (continuous_clock.sub (by fun_prop)) (1 + n) fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have h₁ := clock_le x
        have h₂ := norm_le_clock x
        have h₃ : (0 : ℝ) ≤ n := n.cast_nonneg
        rcases max_cases (‖x‖ - n) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          constructor <;> linarith [norm_nonneg x]
    exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 hc f

end Modulus

/-- The martingales that mimic a weakly continuous peacock share a modulus of continuity in
probability. -/
theorem equicontinuousInProbability_martingaleLaws {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : I → ProbabilityMeasure E} (hμ : IsPeacock μ) (hc : Continuous μ) :
    EquicontinuousInProbability (martingaleLaws μ) := by
  intro η hη ε hε
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have he : (0 : ℝ) < e := by exact_mod_cast he
  have hcont := continuous_integral_clock hμ hc
  set c := fun t ↦ ∫ x, clock x ∂(μ t : Measure E)
  obtain ⟨C, hC⟩ := (isCompact_range hcont).bddAbove
  have hC (t : I) : c t ≤ C := hC (mem_range_self t)
  have hC0 : 0 ≤ C := (integral_nonneg fun x ↦ (clock_pos x).le).trans (hC 0)
  let ρ : ℝ := 4 * C / e + 1
  have hρ : 0 < ρ := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hcont) (e / 2 / (2 * ρ ^ 3 / η ^ 2))
    (by positivity)
  have key {P : ProcessLaw I E} (hP : P ∈ martingaleLaws μ) {s t : I} (hst : s ≤ t)
      (hd : dist s t < δ) : P.toMeasure {ω | η ≤ dist (ω s) (ω t)} ≤ ε := by
    refine le_trans ?_ heε.le
    rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_le_clock hμ.integrable_id hP hst hη hρ).trans ?_)
    have h₁ : (c s + c t) / ρ ≤ e / 2 := by
      rw [div_le_iff₀ hρ]
      have : (e : ℝ) / 2 * ρ = 2 * C + e / 2 := by simp only [ρ]; field_simp; ring
      linarith [hC s, hC t]
    have h₂ : 2 * ρ ^ 3 / η ^ 2 * (c t - c s) ≤ e / 2 := by
      rw [← le_div_iff₀' (by positivity)]
      have := h hd
      rw [dist_comm, Real.dist_eq] at this
      exact (le_abs_self _).trans this.le
    exact (add_le_add h₁ h₂).trans_eq (add_halves _)
  refine ⟨δ, hδ, fun P hP s t hd ↦ ?_⟩
  rcases le_total s t with hst | hst
  · exact key hP hst hd
  · simpa only [dist_comm] using key hP hst (by rwa [dist_comm])

end ProcessLaw

end MathFinLib
