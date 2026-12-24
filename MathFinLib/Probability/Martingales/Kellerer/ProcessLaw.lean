/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.CylinderEvents
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# Laws of processes with the topology of finite-dimensional convergence

A law on the paths `T → E`, for any set `T` of dates and any Polish space `E`, with convergence
of all the finite-dimensional laws. The dates may be uncountable, so the product σ-algebra need
not be the Borel one, and the topology is defined through the finite-dimensional laws.

Sending a law to its finite-dimensional laws is a closed embedding into a product of spaces of
probability measures: its range is the set of consistent families, by Kolmogorov's extension
theorem. Prescribed one-dimensional marginals make every finite-dimensional law tight, so by
Prokhorov's and Tychonoff's theorems the laws with these marginals form a compact set.

## Main definitions

* `ProcessLaw T E`: the probability laws on `T → E`, with finite-dimensional convergence.
* `ProcessLaw.withMarginals μ`: the laws whose value at each date `t` has law `μ t`.
* `ProcessLaw.EquicontinuousInProbability M`: a modulus of continuity in probability shared by
  all the laws in `M` and all the dates.

## Main results

* `ProcessLaw.isCompact_withMarginals`: the laws with prescribed marginals form a compact set.
* `ProcessLaw.continuous_integral_cylinder`: the expectation of a bounded continuous function of
  finitely many values is continuous.
* `ProcessLaw.continuousOn_integral_cylinder_mul`: with the marginals fixed, one factor may be a
  bounded Borel function of one value.
* `ProcessLaw.tendsto_of_forall_prod`: with the marginals fixed, convergence can be tested on
  products of bounded continuous functions of single values.

## References

* [Z. Liu, *A multidimensional Kellerer theorem for the raw natural
  filtration*][Liu2026Kellerer]

## Tags

stochastic process, finite-dimensional laws, weak convergence, tightness, Prokhorov theorem,
Kolmogorov extension, natural filtration, MSC 60F05, MSC 60G07
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal

namespace MathFinLib

variable {T E : Type*}

/-! ### The space of laws -/

/-- A probability law on the paths `T → E`. -/
structure ProcessLaw (T E : Type*) [MeasurableSpace E] where
  /-- The measure on the product. -/
  toMeasure : Measure (T → E)
  /-- It has mass one. -/
  [isProbabilityMeasure : IsProbabilityMeasure toMeasure]

namespace ProcessLaw

attribute [instance] ProcessLaw.isProbabilityMeasure

section Measurable

variable [MeasurableSpace E]

/-- Two laws with the same measure are equal. -/
@[ext]
lemma ext {P Q : ProcessLaw T E} (h : P.toMeasure = Q.toMeasure) : P = Q := by
  cases P; cases Q; congr

/-- The law of the values at the finitely many dates in `F`. -/
noncomputable def fdLaw (P : ProcessLaw T E) (F : Finset T) : ProbabilityMeasure (F → E) :=
  ⟨P.toMeasure.map F.restrict, inferInstance⟩

/-- The law of the value at date `t`. -/
noncomputable def marginal (P : ProcessLaw T E) (t : T) : ProbabilityMeasure E :=
  ⟨P.toMeasure.map (fun ω ↦ ω t), inferInstance⟩

/-- The laws with prescribed one-dimensional marginals. -/
def withMarginals (μ : T → ProbabilityMeasure E) : Set (ProcessLaw T E) :=
  {P | ∀ t, P.marginal t = μ t}

end Measurable

variable [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Convergence of all the finite-dimensional laws. -/
noncomputable instance : TopologicalSpace (ProcessLaw T E) :=
  ⨅ F : Finset T, TopologicalSpace.induced (fun P ↦ P.fdLaw F) inferInstance

/-- The finite-dimensional laws depend continuously on the law. -/
lemma continuous_fdLaw (F : Finset T) : Continuous fun P : ProcessLaw T E ↦ P.fdLaw F :=
  continuous_iff_le_induced.2 (iInf_le _ F)

/-- Sending a law to the family of its finite-dimensional laws is an embedding. -/
private lemma isEmbedding_fdLaw :
    IsEmbedding fun (P : ProcessLaw T E) (F : Finset T) ↦ P.fdLaw F where
  eq_induced := by simp [instTopologicalSpace, Pi.topologicalSpace, induced_iInf, induced_compose,
    Function.comp_def]
  injective P Q h := ext <| IsProjectiveLimit.unique
    (α := fun _ ↦ E) (P := fun F ↦ (Q.fdLaw F).toMeasure)
    (fun F ↦ congrArg ProbabilityMeasure.toMeasure (congrFun h F)) fun _ ↦ rfl

/-- Limits of laws are unique, since the finite-dimensional laws determine a law. -/
instance : T2Space (ProcessLaw T E) := isEmbedding_fdLaw.t2Space

/-- The families of finite-dimensional laws of processes are the consistent ones (Kolmogorov), a
closed set. -/
private lemma isClosedEmbedding_fdLaw :
    IsClosedEmbedding fun (P : ProcessLaw T E) (F : Finset T) ↦ P.fdLaw F := by
  refine ⟨isEmbedding_fdLaw, ?_⟩
  have : range (fun (P : ProcessLaw T E) (F : Finset T) ↦ P.fdLaw F) =
      ⋂ (I : Finset T) (J : Finset T) (h : J ⊆ I),
        {p | p J = (p I).map (Finset.restrict₂ (π := fun _ ↦ E) h)} := by
    refine Subset.antisymm ?_ fun p hp ↦ ?_
    · rintro - ⟨P, rfl⟩
      simp only [mem_iInter]
      refine fun I J h ↦ Subtype.ext ?_
      exact (Measure.map_map (Finset.measurable_restrict₂ h) I.measurable_restrict).symm
    · simp only [mem_iInter] at hp
      have hP : IsProjectiveMeasureFamily (α := fun _ ↦ E) fun F ↦ (p F).toMeasure :=
        fun I J h ↦ congrArg ProbabilityMeasure.toMeasure (hp I J h)
      exact ⟨⟨projectiveLimit _ hP⟩, funext fun F ↦
        Subtype.ext (isProjectiveLimit_projectiveLimit hP F)⟩
  rw [this]
  exact isClosed_iInter fun I ↦ isClosed_iInter fun J ↦ isClosed_iInter fun h ↦
    isClosed_eq (continuous_apply J) <|
      (ProbabilityMeasure.continuous_map (Finset.continuous_restrict₂ (A := fun _ ↦ E) h)).comp
        (continuous_apply I)

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
/-- The law at a date is a marginal of every finite-dimensional law containing that date. -/
private lemma marginal_eq_map_fdLaw (P : ProcessLaw T E) {F : Finset T} (t : F) :
    P.marginal t = (P.fdLaw F).map (fun x ↦ x t) :=
  Subtype.ext (Measure.map_map (measurable_pi_apply t) F.measurable_restrict).symm

/-- The law of the value at a date depends continuously on the law of the process. -/
lemma continuous_marginal (t : T) : Continuous fun P : ProcessLaw T E ↦ P.marginal t := by
  simp_rw [marginal_eq_map_fdLaw _ (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset T))]
  exact (ProbabilityMeasure.continuous_map (continuous_apply _)).comp (continuous_fdLaw _)

/-- The laws with prescribed marginals form a closed set. -/
lemma isClosed_withMarginals (μ : T → ProbabilityMeasure E) :
    IsClosed (withMarginals μ) := by
  simp only [withMarginals, ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_eq (continuous_marginal t) continuous_const

/-- **Laws with prescribed marginals form a compact set.** -/
theorem isCompact_withMarginals (μ : T → ProbabilityMeasure E) :
    IsCompact (withMarginals μ) := by
  let S (F : Finset T) : Set (ProbabilityMeasure (F → E)) :=
    {p | ∀ t : F, p.map (fun x ↦ x t) = μ t}
  have hS (F : Finset T) : IsCompact (closure (S F)) := by
    refine isCompact_closure_of_isTightMeasureSet <| isTightMeasureSet_pi fun t ↦
      (isTightMeasureSet_singleton (μ := (μ t : Measure E))).subset ?_
    rintro - ⟨-, ⟨p, hp, rfl⟩, rfl⟩
    exact congrArg Subtype.val (hp t)
  refine (isClosedEmbedding_fdLaw.isCompact_preimage (isCompact_univ_pi hS)).of_isClosed_subset
    (isClosed_withMarginals μ) fun P hP F _ ↦ subset_closure fun t ↦ ?_
  rw [← marginal_eq_map_fdLaw, hP]

/-- An expectation under a finite-dimensional law, written on the paths. -/
private lemma integral_fdLaw (P : ProcessLaw T E) (F : Finset T) (g : (F → E) →ᵇ ℝ) :
    ∫ x, g x ∂(P.fdLaw F).toMeasure = ∫ ω, g (F.restrict ω) ∂P.toMeasure :=
  integral_map F.measurable_restrict.aemeasurable g.continuous.aestronglyMeasurable

/-- The expectation of a bounded continuous function of finitely many values is continuous. -/
theorem continuous_integral_cylinder (F : Finset T) (g : (F → E) →ᵇ ℝ) :
    Continuous fun P : ProcessLaw T E ↦ ∫ ω, g (F.restrict ω) ∂P.toMeasure := by
  simp_rw [← integral_fdLaw]
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
    (continuous_fdLaw F)

/-- With the marginals fixed, one of the factors may be a bounded Borel function of one value. -/
theorem continuousOn_integral_cylinder_mul (μ : T → ProbabilityMeasure E)
    (F : Finset T) (g : (F → E) →ᵇ ℝ) (t : T) {f : E → ℝ} (hf : Measurable f)
    (hb : ∃ C, ∀ x, |f x| ≤ C) :
    ContinuousOn (fun P : ProcessLaw T E ↦ ∫ ω, g (F.restrict ω) * f (ω t) ∂P.toMeasure)
      (withMarginals μ) := by
  classical
  obtain ⟨C, hC⟩ := hb
  have hfi (ν : Measure E) [IsFiniteMeasure ν] : Integrable f ν :=
    .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu ↦ ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨h, hh, -⟩ := (hfi (μ t)).exists_boundedContinuous_integral_sub_le
    (show 0 < ε / (‖g‖ + 1) by positivity)
  refine ⟨fun P ↦ ∫ ω, g (F.restrict ω) * h (ω t) ∂P.toMeasure,
    (continuous_integral_cylinder (insert t F)
      (g.compContinuous ⟨Finset.restrict₂ (π := fun _ ↦ E) (Finset.subset_insert t F),
        Finset.continuous_restrict₂ _⟩ *
        h.compContinuous ⟨fun x ↦ x ⟨t, Finset.mem_insert_self t F⟩, by fun_prop⟩)).continuousOn,
    fun P hP ↦ hu ?_⟩
  have hgm : AEStronglyMeasurable (fun ω ↦ g (F.restrict ω)) P.toMeasure :=
    (g.continuous.measurable.comp F.measurable_restrict).aestronglyMeasurable
  have hgb : ∀ᵐ ω ∂P.toMeasure, ‖g (F.restrict ω)‖ ≤ ‖g‖ := ae_of_all _ fun ω ↦ g.norm_coe_le_norm _
  have hmap : P.toMeasure.map (fun ω ↦ ω t) = μ t := congrArg Subtype.val (hP t)
  have hint {k : E → ℝ} (hk : Integrable k (μ t)) : Integrable (fun ω ↦ k (ω t)) P.toMeasure :=
    (hmap ▸ hk).comp_measurable (measurable_pi_apply t)
  have hd : Integrable (fun x ↦ f x - h x) (μ t) := (hfi _).sub (h.integrable _)
  rw [Real.dist_eq, ← integral_sub ((hint (hfi _)).bdd_mul hgm hgb)
    ((hint (h.integrable _)).bdd_mul hgm hgb)]
  calc |∫ ω, (g (F.restrict ω) * f (ω t) - g (F.restrict ω) * h (ω t)) ∂P.toMeasure|
      ≤ ∫ ω, ‖g‖ * ‖f (ω t) - h (ω t)‖ ∂P.toMeasure :=
        norm_integral_le_of_norm_le
          (f := fun ω ↦ g (F.restrict ω) * f (ω t) - g (F.restrict ω) * h (ω t))
          ((hint hd.norm).const_mul ‖g‖) <| hgb.mono fun ω hω ↦ by
            rw [← mul_sub, norm_mul]; gcongr
    _ = ‖g‖ * ∫ x, ‖f x - h x‖ ∂μ t := by
        rw [integral_const_mul, ← hmap, integral_map (measurable_pi_apply t).aemeasurable
          (hmap ▸ hd.norm.aestronglyMeasurable)]
    _ ≤ ‖g‖ * (ε / (‖g‖ + 1)) := by gcongr
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg g]

/-- The expectation of a product of bounded continuous functions of single values is continuous. -/
lemma continuous_integral_prod (F : Finset T) (g : T → E →ᵇ ℝ) :
    Continuous fun P : ProcessLaw T E ↦ ∫ ω, ∏ t ∈ F, g t (ω t) ∂P.toMeasure := by
  convert continuous_integral_cylinder F
    (∏ t : F, (g t).compContinuous ⟨fun x ↦ x t, continuous_apply t⟩) using 4 with P ω
  simp [Finset.prod_attach F fun t ↦ g t (ω t)]

/-- A law is determined by the expectations of products of bounded continuous functions of single
values. -/
theorem ext_of_forall_integral_prod {P Q : ProcessLaw T E}
    (h : ∀ (F : Finset T) (g : T → E →ᵇ ℝ),
      ∫ ω, ∏ t ∈ F, g t (ω t) ∂P.toMeasure = ∫ ω, ∏ t ∈ F, g t (ω t) ∂Q.toMeasure) :
    P = Q := by
  refine isEmbedding_fdLaw.injective <| funext fun F ↦
    ProbabilityMeasure.toMeasure_injective <|
      ext_of_integral_prod_boundedContinuousFunction fun f ↦ ?_
  have key (P : ProcessLaw T E) : ∫ x, ∏ i, f i (x i) ∂(P.fdLaw F).toMeasure =
      ∫ ω, ∏ t ∈ F, Function.extend Subtype.val f 0 t (ω t) ∂P.toMeasure := by
    convert integral_fdLaw P F (∏ t : F, (f t).compContinuous ⟨fun x ↦ x t, continuous_apply t⟩)
      using 3 with x ω
    · simp
    · rw [← Finset.prod_coe_sort]
      simp
  rw [key, key, h]

/-- With the marginals fixed, convergence can be tested on products of bounded continuous
functions of single values. -/
theorem tendsto_of_forall_prod {μ : T → ProbabilityMeasure E} {ι : Type*}
    {l : Filter ι} {P : ι → ProcessLaw T E} {R : ProcessLaw T E}
    (hP : ∀ᶠ i in l, P i ∈ withMarginals μ)
    (h : ∀ (F : Finset T) (g : T → E →ᵇ ℝ),
      Tendsto (fun i ↦ ∫ ω, ∏ t ∈ F, g t (ω t) ∂(P i).toMeasure) l
        (𝓝 (∫ ω, ∏ t ∈ F, g t (ω t) ∂R.toMeasure))) :
    Tendsto P l (𝓝 R) := by
  refine (isCompact_withMarginals μ).tendsto_nhds_of_unique_mapClusterPt hP fun Q _ hQ ↦
    ext_of_forall_integral_prod fun F g ↦ ?_
  exact eq_of_nhds_neBot <|
    (hQ.continuousAt_comp (continuous_integral_prod F g).continuousAt).clusterPt.mono (h F g)

/-- A family of laws that is equicontinuous in probability, uniformly over the dates. -/
def EquicontinuousInProbability {T E : Type*} [PseudoMetricSpace T] [PseudoMetricSpace E]
    [MeasurableSpace E] (M : Set (ProcessLaw T E)) : Prop :=
  ∀ η > 0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ P ∈ M, ∀ s t : T, dist s t < δ →
    P.toMeasure {ω | η ≤ dist (ω s) (ω t)} ≤ ε

/-- A subfamily keeps the modulus of continuity. -/
lemma EquicontinuousInProbability.mono {T E : Type*} [PseudoMetricSpace T] [PseudoMetricSpace E]
    [MeasurableSpace E] {L M : Set (ProcessLaw T E)} (hM : EquicontinuousInProbability M)
    (h : L ⊆ M) : EquicontinuousInProbability L :=
  fun η hη ε hε ↦ (hM η hη ε hε).imp fun _ hδ ↦ ⟨hδ.1, fun P hP ↦ hδ.2 P (h hP)⟩

end ProcessLaw

end MathFinLib
