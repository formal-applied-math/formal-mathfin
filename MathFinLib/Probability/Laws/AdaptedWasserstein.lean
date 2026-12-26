/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.WeakTransport.Coupling
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.Independence.Conditional

/-!
# The adapted Wasserstein distance

The weak topology on laws of paths forgets the flow of information. The adapted Wasserstein
distance takes the least mean cost only over the couplings that are causal in both directions. It is
a metric on the laws with first moments, and convergence in it implies weak convergence and
convergence of the first moments.

## Main definitions

* `IsCausal`, `IsBicausalCoupling`: causal and bicausal couplings of laws of paths.
* `adaptedDist`: the adapted Wasserstein distance.
* `adaptedMetricSpace`: the metric space of laws with first moments.

## Main results

* `IsCausal.condExp_eq`, `isCausal_of_condExp_indicator_eq`: causality by conditional
  expectations.
* `adaptedDist_comm`, `adaptedDist_triangle`, `adaptedDist_eq_zero_iff`, `adaptedDist_ne_top`:
  the metric properties.
* `transportCost_le_adaptedDist`: it is at least the Wasserstein distance for the same cost.
* `tendsto_of_tendsto_adaptedDist`, `tendsto_lintegral_edist_of_tendsto_adaptedDist`: weak
  convergence and convergence of first moments.

## References

* [G. Pflug and A. Pichler, *A distance for multistage stochastic optimization
  models*][PflugPichler2012].
* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020].

## Tags

adapted Wasserstein distance, nested distance, causal transport, MSC 49Q22, MSC 60G42
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MathFinLib

variable {N : ℕ} {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Pairs of paths with `N` dates. -/
abbrev PathPair (N : ℕ) (E : Type*) := (Fin N → E) × (Fin N → E)

/-- The information in the first path up to date `i`. -/
abbrev sourcePast (E : Type*) [MeasurableSpace E] (i : Fin N) :
    MeasurableSpace (PathPair N E) :=
  .comap (fun (z : PathPair N E) (j : Iic i) ↦ z.1 j) inferInstance

omit [MetricSpace E] [PolishSpace E] [BorelSpace E] in
/-- It is the canonical filtration of the path space, read on the first path. -/
theorem comap_piLE_eq_sourcePast (i : Fin N) :
    (Filtration.piLE (X := fun _ : Fin N ↦ E) i).comap Prod.fst = sourcePast E i :=
  MeasurableSpace.comap_comp

omit [MetricSpace E] [PolishSpace E] [BorelSpace E] in
/-- The past of the first path is known on the product. -/
theorem sourcePast_le (i : Fin N) :
    sourcePast E i ≤ (inferInstance : MeasurableSpace (PathPair N E)) :=
  Measurable.comap_le (by fun_prop)

/-- The information in the whole first path. -/
abbrev sourcePath (N : ℕ) (E : Type*) [MeasurableSpace E] : MeasurableSpace (PathPair N E) :=
  .comap Prod.fst inferInstance

/-- A joint law of two paths `x`, `y` is causal if, given `x` up to date `i`, the path `y` up to
date `i` is independent of the whole path `x`: `y` does not look into the future of `x`. -/
def IsCausal (π : ProbabilityMeasure (PathPair N E)) : Prop :=
  ∀ i : Fin N, CondIndepFun (sourcePast E i) (sourcePast_le i)
    (fun (z : PathPair N E) (j : Iic i) ↦ z.2 j) Prod.fst π.toMeasure

/-- A coupling of `P` and `Q` that is causal in both directions. -/
structure IsBicausalCoupling (P Q : ProbabilityMeasure (Fin N → E))
    (π : ProbabilityMeasure (PathPair N E)) : Prop where
  /-- The first path has law `P`. -/
  fst_eq : π.toMeasure.fst = P.toMeasure
  /-- The second path has law `Q`. -/
  snd_eq : π.toMeasure.snd = Q.toMeasure
  /-- The second path does not look into the future of the first. -/
  causal : IsCausal π
  /-- The first path does not look into the future of the second. -/
  causal_swap : IsCausal (π.map Prod.swap)

/-- **The adapted Wasserstein distance**: the least mean of `∑ᵢ d(xᵢ, yᵢ)` over the bicausal
couplings. -/
noncomputable def adaptedDist (P Q : ProbabilityMeasure (Fin N → E)) : ℝ≥0∞ :=
  ⨅ (π : ProbabilityMeasure (PathPair N E)) (_ : IsBicausalCoupling P Q π),
    ∫⁻ z : PathPair N E, ∑ i, edist (z.1 i) (z.2 i) ∂π.toMeasure

/-- Under a causal law the mean of a function of the second path up to date `i`, given the whole
first path, depends only on the first path up to date `i`. -/
theorem IsCausal.condExp_eq {π : ProbabilityMeasure (PathPair N E)} (hπ : IsCausal π)
    (i : Fin N) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (Iic i → E) → F} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun z : PathPair N E ↦ f fun j ↦ z.2 j) π.toMeasure) :
    π.toMeasure[fun z : PathPair N E ↦ f fun j ↦ z.2 j | sourcePath N E]
      =ᵐ[π.toMeasure] π.toMeasure[fun z : PathPair N E ↦ f fun j ↦ z.2 j | sourcePast E i] := by
  have := nonempty_of_isProbabilityMeasure π.toMeasure
  have : Nonempty E := this.map fun z ↦ z.1 i
  set k : PathPair N E → Iic i → E := fun z j ↦ z.1 j
  set g : PathPair N E → Iic i → E := fun z j ↦ z.2 j
  have hk : Measurable k := by fun_prop
  have hg : Measurable g := by fun_prop
  have hkx : Measurable fun z : PathPair N E ↦ (k z, z.1) := by fun_prop
  have hc := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hg measurable_fst hk).1
    (hπ i).symm
  have hσ : sourcePath N E = MeasurableSpace.comap (fun z ↦ (k z, z.1)) inferInstance := by
    have h : Measurable fun x : Fin N → E ↦ ((fun j : Iic i ↦ x j), x) := by fun_prop
    refine le_antisymm ?_ ((h.comp (comap_measurable Prod.fst)).comap_le)
    exact (measurable_snd.comp (comap_measurable fun z : PathPair N E ↦ (k z, z.1))).comap_le
  rw [hσ]
  refine (condExp_ae_eq_integral_condDistrib hkx hg.aemeasurable hf hfi).trans
    (EventuallyEq.trans ?_ (condExp_ae_eq_integral_condDistrib hk hg.aemeasurable hf hfi).symm)
  filter_upwards [ae_of_ae_map hkx.aemeasurable hc] with z hz
  rw [hz, Kernel.prodMkRight_apply]

/-- The converse: it suffices to test events of the second path up to date `i`. -/
theorem isCausal_of_condExp_indicator_eq {π : ProbabilityMeasure (PathPair N E)}
    (h : ∀ (i : Fin N) (s : Set (Iic i → E)), MeasurableSet s →
      ∃ g : PathPair N E → ℝ, StronglyMeasurable[sourcePast E i] g ∧
        π.toMeasure[(fun z : PathPair N E ↦ s.indicator (fun _ ↦ (1 : ℝ)) fun j ↦ z.2 j) |
          sourcePath N E] =ᵐ[π.toMeasure] g) : IsCausal π := by
  intro i
  have hg : Measurable fun (z : PathPair N E) (j : Iic i) ↦ z.2 j := by fun_prop
  have hle : sourcePast E i ≤ sourcePath N E := by
    have h : Measurable fun (x : Fin N → E) (j : Iic i) ↦ x j := by fun_prop
    exact (h.comp (comap_measurable Prod.fst)).comap_le
  have hle' : sourcePath N E ≤ (inferInstance : MeasurableSpace (PathPair N E)) :=
    measurable_fst.comap_le
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hg measurable_fst]
  intro s t hs ht
  obtain ⟨g, hgm, hge⟩ := h i s hs
  set A := (fun (z : PathPair N E) (j : Iic i) ↦ z.2 j) ⁻¹' s
  set B := (Prod.fst : PathPair N E → Fin N → E) ⁻¹' t
  set a : PathPair N E → ℝ := A.indicator fun _ ↦ 1
  set b : PathPair N E → ℝ := B.indicator fun _ ↦ 1
  have ha : Integrable a π.toMeasure := (integrable_const 1).indicator (hg hs)
  have hb : Integrable b π.toMeasure := (integrable_const 1).indicator (measurable_fst ht)
  have hab : (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) = b * a := by
    ext z
    rw [Set.inter_comm, Pi.mul_apply, ← Set.inter_indicator_mul]
    simp
  have hga : g =ᵐ[π.toMeasure] π.toMeasure[a | sourcePath N E] := hge.symm
  have hgi : Integrable g π.toMeasure := integrable_condExp.congr hge
  have hA : π.toMeasure[a | sourcePast E i] =ᵐ[π.toMeasure] g := by
    refine (condExp_condExp_of_le hle hle').symm.trans ((condExp_congr_ae hge).trans ?_)
    rw [condExp_of_stronglyMeasurable (sourcePast_le i) hgm hgi]
  have hbm : StronglyMeasurable[sourcePath N E] b :=
    stronglyMeasurable_const.indicator ⟨t, ht, rfl⟩
  have hint : Integrable (b * a) π.toMeasure := by
    rw [← hab]
    exact (integrable_const 1).indicator ((hg hs).inter (measurable_fst ht))
  have hpull := condExp_mul_of_stronglyMeasurable_left hbm hint ha
  have hgb : g * b = b * g := mul_comm _ _
  have hint' : Integrable (g * b) π.toMeasure := by
    rw [hgb]
    exact (integrable_condExp.congr hpull).congr (EventuallyEq.rfl.mul hge)
  have hAB : π.toMeasure[b * a | sourcePast E i]
      =ᵐ[π.toMeasure] g * π.toMeasure[b | sourcePast E i] := by
    refine (condExp_condExp_of_le hle hle').symm.trans ((condExp_congr_ae ?_).trans
      (condExp_mul_of_stronglyMeasurable_left hgm hint' hb))
    rw [hgb]
    exact hpull.trans (EventuallyEq.rfl.mul hge)
  change π.toMeasure[(A ∩ B).indicator fun _ ↦ (1 : ℝ) | sourcePast E i] =ᵐ[π.toMeasure]
    fun z ↦ π.toMeasure[a | sourcePast E i] z * π.toMeasure[b | sourcePast E i] z
  rw [hab]
  filter_upwards [hAB, hA] with z h₁ h₂
  rw [h₁, h₂, Pi.mul_apply]

omit [MetricSpace E] [PolishSpace E] [BorelSpace E] in
/-- Under `P ⊗ₘ κ`, the conditional expectation of a function of the second path, given the first
path, is its integral against `κ`. -/
private theorem condExp_compProd_path [StandardBorelSpace E] [Nonempty E]
    {P : Measure (Fin N → E)} [IsFiniteMeasure P] {κ : Kernel (Fin N → E) (Fin N → E)}
    [IsMarkovKernel κ] {f : (Fin N → E) → ℝ} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun z : PathPair N E ↦ f z.2) (P ⊗ₘ κ)) :
    (P ⊗ₘ κ)[fun z : PathPair N E ↦ f z.2 | sourcePath N E]
      =ᵐ[P ⊗ₘ κ] fun z ↦ ∫ y, f y ∂κ z.1 := by
  refine (condExp_ae_eq_integral_condDistrib measurable_fst measurable_snd.aemeasurable
    hf hfi).trans ?_
  have h : condDistrib Prod.snd Prod.fst (P ⊗ₘ κ) =ᵐ[(P ⊗ₘ κ).map Prod.fst] κ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
      measurable_snd.aemeasurable ?_
    change (P ⊗ₘ κ).map id = (P ⊗ₘ κ).fst ⊗ₘ κ
    rw [Measure.map_id, Measure.fst_compProd]
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with z hz
  rw [hz]

/-- A causal law `P ⊗ₘ κ`: the integral against `κ x` of a function of the second path up to date
`i` depends only on `x` up to date `i`. -/
private theorem IsCausal.exists_integral_ae_eq {π : ProbabilityMeasure (PathPair N E)}
    (hπ : IsCausal π) [Nonempty E] {P : Measure (Fin N → E)} [IsFiniteMeasure P]
    {κ : Kernel (Fin N → E) (Fin N → E)} [IsMarkovKernel κ] (hκ : π.toMeasure = P ⊗ₘ κ)
    (i : Fin N) {f : (Iic i → E) → ℝ} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun z : PathPair N E ↦ f fun j ↦ z.2 j) π.toMeasure) :
    ∃ g : (Iic i → E) → ℝ, StronglyMeasurable g ∧
      (fun x ↦ ∫ y, f (fun j ↦ y j) ∂κ x) =ᵐ[P] fun x ↦ g fun j ↦ x j := by
  have hp : Measurable fun (x : Fin N → E) (j : Iic i) ↦ x j := by fun_prop
  have hf' : StronglyMeasurable fun y : Fin N → E ↦ f fun j ↦ y j := hf.comp_measurable hp
  have h₁ := condExp_compProd_path (P := P) (κ := κ) hf' (hκ ▸ hfi)
  rw [← hκ] at h₁
  have hm : StronglyMeasurable[MeasurableSpace.comap
      (fun (z : PathPair N E) (j : Iic i) ↦ z.1 j) inferInstance]
      (π.toMeasure[fun z : PathPair N E ↦ f fun j ↦ z.2 j | sourcePast E i]) :=
    stronglyMeasurable_condExp
  obtain ⟨g, hg, hge⟩ := hm.exists_eq_measurable_comp
  refine ⟨g, hg, ?_⟩
  have h : ∀ᵐ z ∂π.toMeasure, ∫ y, f (fun j ↦ y j) ∂κ z.1 = g fun j ↦ z.1 j := by
    filter_upwards [h₁, hπ.condExp_eq i hf hfi] with z hz hz'
    rw [← hz, hz', hge]
    rfl
  have hfst : π.toMeasure.map Prod.fst = P := by
    rw [hκ]
    exact Measure.fst_compProd P κ
  rw [← hfst]
  refine (ae_map_iff measurable_fst.aemeasurable ?_).2 h
  exact (hf'.integral_kernel (κ := κ)).measurableSet_eq_fun (hg.comp_measurable hp)

/-- A law `P ⊗ₘ κ` is causal if the probability under `κ x` of an event of the second path up to
date `i` depends only on `x` up to date `i`. -/
private theorem isCausal_of_compProd {π : ProbabilityMeasure (PathPair N E)} [Nonempty E]
    {P : Measure (Fin N → E)} [IsFiniteMeasure P] {κ : Kernel (Fin N → E) (Fin N → E)}
    [IsMarkovKernel κ] (hκ : π.toMeasure = P ⊗ₘ κ)
    (h : ∀ (i : Fin N) (s : Set (Iic i → E)), MeasurableSet s →
      ∃ g : (Iic i → E) → ℝ, StronglyMeasurable g ∧
        (fun x ↦ (κ x).real ((fun y (j : Iic i) ↦ y j) ⁻¹' s)) =ᵐ[P] fun x ↦ g fun j ↦ x j) :
    IsCausal π := by
  refine isCausal_of_condExp_indicator_eq fun i s hs ↦ ?_
  obtain ⟨g, hg, hge⟩ := h i s hs
  have hp : Measurable fun (x : Fin N → E) (j : Iic i) ↦ x j := by fun_prop
  refine ⟨fun z ↦ g fun j ↦ z.1 j, hg.comp_measurable (comap_measurable _), ?_⟩
  set A := (fun (y : Fin N → E) (j : Iic i) ↦ y j) ⁻¹' s
  have hA : MeasurableSet A := hp hs
  have h₁ := condExp_compProd_path (P := P) (κ := κ) (f := A.indicator fun _ ↦ 1)
    (stronglyMeasurable_const.indicator hA)
    ((integrable_const (1 : ℝ)).indicator (measurable_snd hA))
  rw [← hκ] at h₁
  have hfst : π.toMeasure.map Prod.fst = P := by
    rw [hκ]
    exact Measure.fst_compProd P κ
  rw [← hfst] at hge
  filter_upwards [h₁, ae_of_ae_map measurable_fst.aemeasurable hge] with z hz hz'
  refine hz.trans (Eq.trans ?_ hz')
  exact integral_indicator_one hA

/-- Causality is preserved by composing the conditional laws of two causal couplings. -/
private theorem isCausal_comp {π₁ π₂ π₃ : ProbabilityMeasure (PathPair N E)} [Nonempty E]
    (h₁ : IsCausal π₁) (h₂ : IsCausal π₂) {P Q : Measure (Fin N → E)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {η κ : Kernel (Fin N → E) (Fin N → E)} [IsMarkovKernel η]
    [IsMarkovKernel κ] (e₁ : π₁.toMeasure = P ⊗ₘ η) (e₂ : π₂.toMeasure = Q ⊗ₘ κ)
    (hQ : η ∘ₘ P = Q) (e₃ : π₃.toMeasure = P ⊗ₘ (κ ∘ₖ η)) : IsCausal π₃ := by
  refine isCausal_of_compProd e₃ fun i s hs ↦ ?_
  have hp : Measurable fun (x : Fin N → E) (j : Iic i) ↦ x j := by fun_prop
  set A := (fun (y : Fin N → E) (j : Iic i) ↦ y j) ⁻¹' s
  have hA : MeasurableSet A := hp hs
  have hi : Integrable (fun z : PathPair N E ↦ A.indicator (fun _ ↦ (1 : ℝ)) z.2) π₂.toMeasure :=
    (integrable_const (1 : ℝ)).indicator (measurable_snd hA)
  obtain ⟨g, hg, hge⟩ := h₂.exists_integral_ae_eq e₂ i (f := s.indicator fun _ ↦ 1)
    (stronglyMeasurable_const.indicator hs) hi
  replace hge : (fun y ↦ (κ y).real A) =ᵐ[Q] fun y ↦ g fun j ↦ y j :=
    EventuallyEq.trans (.of_forall fun y ↦ (integral_indicator_one hA).symm) hge
  have hsnd : π₁.toMeasure.map Prod.snd = Q := by
    rw [e₁, ← hQ]
    exact Measure.snd_compProd P η
  have hgi : Integrable (fun y : Fin N → E ↦ g fun j ↦ y j) Q := by
    refine Integrable.of_bound (hg.comp_measurable hp).aestronglyMeasurable 1 ?_
    filter_upwards [hge] with y hy
    rw [← hy, Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  obtain ⟨g', hg', hge'⟩ := h₁.exists_integral_ae_eq e₁ i hg
    ((hsnd ▸ hgi).comp_measurable measurable_snd)
  refine ⟨g', hg', ?_⟩
  rw [← hQ] at hge
  filter_upwards [hge', Measure.ae_ae_of_ae_comp hge] with x hx hx'
  rw [← hx, ← integral_congr_ae hx', measureReal_def, Kernel.comp_apply' _ _ _ hA]
  exact (integral_toReal (κ.measurable_coe hA).aemeasurable
    (.of_forall fun _ ↦ measure_lt_top _ _)).symm

/-- **The distance is symmetric.** -/
theorem adaptedDist_comm (P Q : ProbabilityMeasure (Fin N → E)) :
    adaptedDist P Q = adaptedDist Q P := by
  have key : ∀ P Q : ProbabilityMeasure (Fin N → E), adaptedDist Q P ≤ adaptedDist P Q := by
    refine fun P Q ↦ le_iInf₂ fun π hπ ↦ ?_
    have hs : (π.map Prod.swap).map Prod.swap = π := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
    have he : (π.map Prod.swap).toMeasure = π.toMeasure.map Prod.swap :=
      π.toMeasure_map
    have h : IsBicausalCoupling Q P (π.map Prod.swap) :=
      ⟨by rw [he, Measure.fst_map_swap, hπ.snd_eq], by rw [he, Measure.snd_map_swap, hπ.fst_eq],
        hπ.causal_swap, by rw [hs]; exact hπ.causal⟩
    refine (iInf₂_le _ h).trans_eq ?_
    rw [he, lintegral_map (by fun_prop) measurable_swap]
    exact lintegral_congr fun z ↦ Finset.sum_congr rfl fun i _ ↦ edist_comm _ _
  exact le_antisymm (key Q P) (key P Q)

/-- **The triangle inequality**: two bicausal couplings are glued along the common path. -/
theorem adaptedDist_triangle (P Q R : ProbabilityMeasure (Fin N → E)) :
    adaptedDist P R ≤ adaptedDist P Q + adaptedDist Q R := by
  unfold adaptedDist
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun π₂ h₂ ↦ le_iInf₂ fun π₁ h₁ ↦ ?_
  have := nonempty_of_isProbabilityMeasure π₁.toMeasure
  have : Nonempty (Fin N → E) := this.map Prod.fst
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · have e : Q.toMeasure = R.toMeasure := Measure.ext fun s _ ↦ by
      rcases Subsingleton.set_cases (p := fun s ↦ Q.toMeasure s = R.toMeasure s) (by simp)
        (by simp) s with h
      exact h
    have hd : IsBicausalCoupling P R π₁ :=
      ⟨h₁.fst_eq, h₁.snd_eq.trans e, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
    exact (iInf₂_le π₁ hd).trans (by simp)
  have : Nonempty E := this.map fun x ↦ x (Classical.choice hN)
  set μ₁ := π₁.toMeasure with hμ₁
  set μ₂ := π₂.toMeasure with hμ₂
  set κ := (μ₁.map Prod.swap).condKernel
  set ρ := μ₂.condKernel
  set μ := Q.toMeasure
  have hsw : ∀ π : ProbabilityMeasure (PathPair N E),
      (π.map Prod.swap).toMeasure = π.toMeasure.map Prod.swap :=
    fun π ↦ π.toMeasure_map
  have hss : ∀ ν : Measure (PathPair N E), (ν.map Prod.swap).map Prod.swap = ν := fun ν ↦ by
    rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hμ₂Q : μ₂.fst = μ := h₂.fst_eq
  have hμ₁Q : μ₁.snd = μ := h₁.snd_eq
  have hκ : μ ⊗ₘ κ = μ₁.map Prod.swap := by
    have := (μ₁.map Prod.swap).disintegrate (μ₁.map Prod.swap).condKernel
    rwa [Measure.fst_map_swap, hμ₁Q] at this
  have hρ : μ ⊗ₘ ρ = μ₂ := hμ₂Q ▸ μ₂.disintegrate μ₂.condKernel
  set G := (κ ×ₖ ρ) ∘ₘ μ with hG
  have hGs : G.map Prod.swap = (ρ ×ₖ κ) ∘ₘ μ := by
    rw [hG, Measure.map_comp _ _ measurable_swap, Kernel.map_prod_swap]
  have hG₁ : G = μ₁.fst ⊗ₘ (ρ ∘ₖ μ₁.condKernel) := by
    rw [hG, ← hμ₂Q]
    exact glue_eq_compProd μ₁ μ₂ (hμ₁Q.trans hμ₂Q.symm)
  have hG₂ : G.map Prod.swap =
      (μ₂.map Prod.swap).fst ⊗ₘ (κ ∘ₖ (μ₂.map Prod.swap).condKernel) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ₁)
      measurable_swap.aemeasurable).2 inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ₂)
      measurable_swap.aemeasurable).2 inferInstance
    have h := glue_eq_compProd (μ₂.map Prod.swap) (μ₁.map Prod.swap)
      (by rw [Measure.snd_map_swap, Measure.fst_map_swap, hμ₂Q, hμ₁Q])
    simp only [hss] at h
    rw [Measure.fst_map_swap, hμ₁Q] at h
    rw [hGs]
    exact h
  let π₃ : ProbabilityMeasure (PathPair N E) := ⟨G, inferInstance⟩
  have hfst : G.fst = P.toMeasure := by
    rw [hG₁, Measure.fst_compProd]
    exact h₁.fst_eq
  have hsnd : G.snd = R.toMeasure := by
    rw [← Measure.fst_map_swap, hG₂, Measure.fst_compProd, Measure.fst_map_swap]
    exact h₂.snd_eq
  have h₃ : IsBicausalCoupling P R π₃ := by
    refine ⟨hfst, hsnd, ?_, ?_⟩
    · refine isCausal_comp h₁.causal h₂.causal (P := μ₁.fst) (Q := μ) (η := μ₁.condKernel)
        (κ := ρ) (μ₁.disintegrate μ₁.condKernel).symm hρ.symm ?_ hG₁
      rw [← Measure.snd_compProd, μ₁.disintegrate μ₁.condKernel, hμ₁Q]
    · have := (Measure.isProbabilityMeasure_map_iff (μ := μ₂)
      measurable_swap.aemeasurable).2 inferInstance
      have hd := (μ₂.map Prod.swap).disintegrate (μ₂.map Prod.swap).condKernel
      refine isCausal_comp h₂.causal_swap h₁.causal_swap (P := (μ₂.map Prod.swap).fst) (Q := μ)
        (η := (μ₂.map Prod.swap).condKernel) (κ := κ) ((hsw π₂).trans hd.symm)
        ((hsw π₁).trans hκ.symm) ?_ ((hsw π₃).trans hG₂)
      rw [← Measure.snd_compProd, hd, Measure.snd_map_swap, hμ₂Q]
  refine (iInf₂_le π₃ h₃).trans ?_
  set c : (Fin N → E) → (Fin N → E) → ℝ≥0∞ := fun x y ↦ ∑ i, edist (x i) (y i)
  have hc : Measurable fun z : PathPair N E ↦ c z.1 z.2 := by fun_prop
  have hint : ∀ F : (Fin N → E) × PathPair N E → ℝ≥0∞, Measurable F →
      ∫⁻ w, F w ∂μ ⊗ₘ (κ ×ₖ ρ) = ∫⁻ y, ∫⁻ x, ∫⁻ z, F (y, x, z) ∂ρ y ∂κ y ∂μ := by
    intro F hF
    rw [Measure.lintegral_compProd hF]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.prod_apply, lintegral_prod _ (by fun_prop)]
  have e₁ : ∫⁻ z, c z.1 z.2 ∂μ₁ = ∫⁻ w, c w.2.1 w.1 ∂μ ⊗ₘ (κ ×ₖ ρ) := by
    rw [← hss μ₁, ← hκ, lintegral_map hc measurable_swap, Measure.lintegral_compProd (by fun_prop),
      hint _ (by fun_prop)]
    simp
  have e₂ : ∫⁻ z, c z.1 z.2 ∂μ₂ = ∫⁻ w, c w.1 w.2.2 ∂μ ⊗ₘ (κ ×ₖ ρ) := by
    rw [← hρ, Measure.lintegral_compProd hc, hint _ (by fun_prop)]
    simp
  change ∫⁻ z, c z.1 z.2 ∂G ≤ ∫⁻ z, c z.1 z.2 ∂μ₁ + ∫⁻ z, c z.1 z.2 ∂μ₂
  rw [e₁, e₂, ← lintegral_add_left (by fun_prop), hG, ← Measure.snd_compProd, Measure.snd,
    lintegral_map hc measurable_snd]
  refine lintegral_mono fun w ↦ ?_
  simp only [c, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ edist_triangle _ _ _

/-- The adapted distance is at least the Wasserstein distance for the same cost. -/
theorem transportCost_le_adaptedDist (P Q : ProbabilityMeasure (Fin N → E)) :
    transportCost (fun x y : Fin N → E ↦ ∑ i, edist (x i) (y i)) P.toMeasure Q.toMeasure ≤
      adaptedDist P Q := by
  exact le_iInf₂ fun π h ↦ transportCost_le h.fst_eq h.snd_eq

/-- Laws at distance zero are equal, and conversely. -/
theorem adaptedDist_eq_zero_iff {P Q : ProbabilityMeasure (Fin N → E)} :
    adaptedDist P Q = 0 ↔ P = Q := by
  have := nonempty_of_isProbabilityMeasure P.toMeasure
  constructor
  · intro h
    have hc : Continuous fun z : PathPair N E ↦ ∑ i, edist (z.1 i) (z.2 i) :=
      continuous_finsetSum _ fun i _ ↦ by fun_prop
    obtain ⟨π, h₁, h₂, h₃⟩ := exists_lintegral_eq_transportCost (μ := P.toMeasure)
      (c := fun x y : Fin N → E ↦ ∑ i, edist (x i) (y i)) (ν := Q.toMeasure) hc.measurable
      (fun x ↦ (hc.comp (by fun_prop : Continuous fun y : Fin N → E ↦ (x, y))).lowerSemicontinuous)
    rw [le_antisymm ((transportCost_le_adaptedDist P Q).trans_eq h) zero_le,
      lintegral_eq_zero_iff hc.measurable] at h₃
    have he : Prod.fst =ᵐ[π] Prod.snd := h₃.mono fun z hz ↦ funext fun i ↦
      edist_eq_zero.1 (Finset.sum_eq_zero_iff.1 hz i (Finset.mem_univ i))
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [← h₁, ← h₂]
    exact Measure.map_congr he
  · rintro rfl
    have : Nonempty E ∨ IsEmpty (Fin N) := by
      rcases isEmpty_or_nonempty (Fin N) with h | ⟨⟨i⟩⟩
      exacts [.inr h, .inl (this.map fun x ↦ x i)]
    have hm : Measurable fun x : Fin N → E ↦ (x, x) := by fun_prop
    set π : ProbabilityMeasure (PathPair N E) := P.map fun x ↦ (x, x)
    have hπ : π.toMeasure = P.toMeasure.map fun x ↦ (x, x) := P.toMeasure_map
    have hs : π.map Prod.swap = π := by
      refine ProbabilityMeasure.toMeasure_injective ?_
      rw [π.toMeasure_map, hπ, Measure.map_map measurable_swap hm]
      rfl
    have hc : IsCausal π := by
      rcases this with hE | hN
      swap
      · exact fun i ↦ isEmptyElim i
      refine isCausal_of_compProd (P := P.toMeasure) (κ := Kernel.id)
        (hπ.trans Measure.compProd_id.symm) fun i s hs ↦ ?_
      have hp : Measurable fun (x : Fin N → E) (j : Iic i) ↦ x j := by fun_prop
      refine ⟨s.indicator fun _ ↦ 1, stronglyMeasurable_const.indicator hs, .of_forall fun x ↦ ?_⟩
      change (Kernel.id x).real ((fun y (j : Iic i) ↦ y j) ⁻¹' s) = s.indicator (fun _ ↦ 1) _
      rw [Kernel.id_apply, measureReal_def, Measure.dirac_apply' _ (hp hs)]
      by_cases hx : (fun j : Iic i ↦ x j) ∈ s <;> simp [hx]
    have h : IsBicausalCoupling P P π :=
      ⟨by rw [hπ]; exact (Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id,
        by rw [hπ]; exact (Measure.snd_map_prodMk measurable_id measurable_id).trans Measure.map_id,
        hc, hs.symm ▸ hc⟩
    refine le_antisymm ((iInf₂_le π h).trans_eq ?_) zero_le
    rw [hπ, lintegral_map (Finset.measurable_fun_sum _ fun i _ ↦ by fun_prop) hm]
    simp

/-- The distance of laws with first moments is finite. -/
theorem adaptedDist_ne_top {P Q : ProbabilityMeasure (Fin N → E)} {a : E}
    (hP : ∀ i, ∫⁻ x : Fin N → E, edist (x i) a ∂P.toMeasure ≠ ∞)
    (hQ : ∀ i, ∫⁻ x : Fin N → E, edist (x i) a ∂Q.toMeasure ≠ ∞) : adaptedDist P Q ≠ ∞ := by
  have := nonempty_of_isProbabilityMeasure P.toMeasure
  set π : ProbabilityMeasure (PathPair N E) := ⟨P.toMeasure.prod Q.toMeasure, inferInstance⟩
  have hs : (π.map Prod.swap).toMeasure = Q.toMeasure.prod P.toMeasure :=
    π.toMeasure_map.trans Measure.prod_swap
  have key : ∀ (μ ν : Measure (Fin N → E)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (ρ : ProbabilityMeasure (PathPair N E)), ρ.toMeasure = μ.prod ν → IsCausal ρ := by
    intro μ ν _ _ ρ hρ
    rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨i₀⟩⟩
    · exact fun i ↦ isEmptyElim i
    have : Nonempty E := this.map fun x ↦ x i₀
    refine isCausal_of_compProd (P := μ) (κ := Kernel.const _ ν)
      (hρ.trans Measure.compProd_const.symm) fun i s _ ↦ ?_
    exact ⟨fun _ ↦ ν.real ((fun y (j : Iic i) ↦ y j) ⁻¹' s), stronglyMeasurable_const,
      .of_forall fun _ ↦ rfl⟩
  have h : IsBicausalCoupling P Q π :=
    ⟨by simp [π], by simp [π], key _ _ π rfl, key _ _ _ hs⟩
  refine ne_top_of_le_ne_top ?_ (iInf₂_le π h)
  have hm : ∀ i : Fin N, Measurable fun x : Fin N → E ↦ edist (x i) a := fun i ↦ by fun_prop
  refine ne_top_of_le_ne_top (b := ∑ i, (∫⁻ x : Fin N → E, edist (x i) a ∂P.toMeasure +
    ∫⁻ x : Fin N → E, edist (x i) a ∂Q.toMeasure))
    (ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.add_ne_top.2 ⟨hP i, hQ i⟩) ?_
  rw [lintegral_finsetSum _ fun i _ ↦ by fun_prop]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (lintegral_mono fun z : PathPair N E ↦ edist_triangle_right (z.1 i) (z.2 i) a).trans_eq ?_
  rw [lintegral_add_left (show Measurable fun z : PathPair N E ↦ edist (z.1 i) a by fun_prop)]
  change ∫⁻ z, edist (z.1 i) a ∂P.toMeasure.prod Q.toMeasure +
    ∫⁻ z, edist (z.2 i) a ∂P.toMeasure.prod Q.toMeasure = _
  rw [← lintegral_map (hm i) measurable_fst, ← lintegral_map (hm i) measurable_snd,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]

/-- Laws converging in the adapted distance have couplings whose cost tends to zero. -/
private theorem exists_coupling_tendsto {Ps : ℕ → ProbabilityMeasure (Fin N → E)}
    {P : ProbabilityMeasure (Fin N → E)}
    (h : Tendsto (fun n ↦ adaptedDist (Ps n) P) atTop (𝓝 0)) :
    ∃ π : ℕ → Measure (PathPair N E), (∀ n, (π n).fst = (Ps n).toMeasure) ∧
      (∀ n, (π n).snd = P.toMeasure) ∧
      Tendsto (fun n ↦ ∫⁻ z, ∑ i, edist (z.1 i) (z.2 i) ∂π n) atTop (𝓝 0) := by
  have hc : Continuous fun z : PathPair N E ↦ ∑ i, edist (z.1 i) (z.2 i) :=
    continuous_finsetSum _ fun i _ ↦ by fun_prop
  choose π h₁ h₂ h₃ using fun n ↦ exists_lintegral_eq_transportCost (μ := (Ps n).toMeasure)
    (c := fun x y : Fin N → E ↦ ∑ i, edist (x i) (y i)) (ν := P.toMeasure) hc.measurable
    (fun x ↦ (hc.comp (by fun_prop : Continuous fun y : Fin N → E ↦ (x, y))).lowerSemicontinuous)
  refine ⟨π, h₁, h₂, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) fun n ↦ ?_⟩
  exact (h₃ n).trans_le (transportCost_le_adaptedDist _ _)

/-- **Convergence in the adapted distance implies weak convergence.** -/
theorem tendsto_of_tendsto_adaptedDist {Ps : ℕ → ProbabilityMeasure (Fin N → E)}
    {P : ProbabilityMeasure (Fin N → E)}
    (h : Tendsto (fun n ↦ adaptedDist (Ps n) P) atTop (𝓝 0)) : Tendsto Ps atTop (𝓝 P) := by
  obtain ⟨π, h₁, h₂, hπ⟩ := exists_coupling_tendsto h
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨C, hC⟩ ⟨L, hL⟩ ↦ ?_
  have hf : Continuous f := hL.continuous
  have hfi : ∀ μ : Measure (Fin N → E), IsProbabilityMeasure μ → Integrable f μ := fun μ _ ↦ by
    have := nonempty_of_isProbabilityMeasure μ
    obtain ⟨x₀⟩ := this
    refine Integrable.of_bound hf.aestronglyMeasurable (‖f x₀‖ + C) (.of_forall fun x ↦ ?_)
    exact (norm_le_norm_add_norm_sub' _ (f x₀)).trans
      (add_le_add le_rfl ((dist_eq_norm _ _).symm.trans_le (hC x x₀)))
  have hb : Tendsto (fun n ↦ (L * ∫⁻ z, ∑ i, edist (z.1 i) (z.2 i) ∂π n).toReal) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) hπ (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hb)
  filter_upwards [hπ.eventually_lt_const ENNReal.zero_lt_top] with n hn
  have : IsProbabilityMeasure (π n) :=
    ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
  have hfst : Integrable (fun z : PathPair N E ↦ f z.1) (π n) :=
    (h₁ n ▸ hfi (Ps n).toMeasure inferInstance :
      Integrable f (π n).fst).comp_measurable measurable_fst
  have hsnd : Integrable (fun z : PathPair N E ↦ f z.2) (π n) :=
    (h₂ n ▸ hfi P.toMeasure inferInstance :
      Integrable f (π n).snd).comp_measurable measurable_snd
  have e₁ : ∫ x, f x ∂(Ps n).toMeasure = ∫ z, f z.1 ∂π n := by
    rw [← h₁ n]
    exact integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable
  have e₂ : ∫ x, f x ∂P.toMeasure = ∫ z, f z.2 ∂π n := by
    rw [← h₂ n]
    exact integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable
  rw [e₁, e₂, ← integral_sub hfst hsnd, ← toReal_eNorm]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hn.ne)
    ((eNorm_integral_le_lintegral_eNorm _).trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun z : PathPair N E ↦ ?_
  rw [← eDist_eq_eNorm_sub]
  refine (hL z.1 z.2).trans (mul_le_mul_right ?_ _)
  exact Finset.sup_le fun i hi ↦
    Finset.single_le_sum (f := fun i : Fin N ↦ edist (z.1 i) (z.2 i)) (fun _ _ ↦ zero_le) hi

/-- Convergence in the adapted distance implies convergence of the first moments. -/
theorem tendsto_lintegral_edist_of_tendsto_adaptedDist
    {Ps : ℕ → ProbabilityMeasure (Fin N → E)} {P : ProbabilityMeasure (Fin N → E)}
    (h : Tendsto (fun n ↦ adaptedDist (Ps n) P) atTop (𝓝 0)) (i : Fin N) (a : E) :
    Tendsto (fun n ↦ ∫⁻ x : Fin N → E, edist (x i) a ∂(Ps n).toMeasure) atTop
      (𝓝 (∫⁻ x : Fin N → E, edist (x i) a ∂P.toMeasure)) := by
  obtain ⟨π, h₁, h₂, hπ⟩ := exists_coupling_tendsto h
  have hm : Measurable fun x : Fin N → E ↦ edist (x i) a := by fun_prop
  set m := ∫⁻ x : Fin N → E, edist (x i) a ∂P.toMeasure with hm'
  set c := fun n ↦ ∫⁻ z, ∑ i, edist (z.1 i) (z.2 i) ∂π n
  have e₁ : ∀ n, ∫⁻ x : Fin N → E, edist (x i) a ∂(Ps n).toMeasure
      = ∫⁻ z, edist (z.1 i) a ∂π n := fun n ↦ by
    rw [← h₁ n]
    exact lintegral_map hm measurable_fst
  have e₂ : ∀ n, m = ∫⁻ z, edist (z.2 i) a ∂π n := fun n ↦ by
    rw [hm', ← h₂ n]
    exact lintegral_map hm measurable_snd
  have hle : ∀ (z : PathPair N E), edist (z.1 i) (z.2 i) ≤ ∑ i, edist (z.1 i) (z.2 i) := fun z ↦
    Finset.single_le_sum (f := fun i ↦ edist (z.1 i) (z.2 i)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ i)
  have hu : ∀ n, ∫⁻ x : Fin N → E, edist (x i) a ∂(Ps n).toMeasure ≤ m + c n := fun n ↦ by
    rw [e₁, e₂ n]
    refine le_trans ?_ (lintegral_add_left (show Measurable fun z : PathPair N E ↦
      edist (z.2 i) a by fun_prop) _).le
    refine lintegral_mono fun z ↦ (edist_triangle _ (z.2 i) _).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (hle z)
  have hl : ∀ n, m - c n ≤ ∫⁻ x : Fin N → E, edist (x i) a ∂(Ps n).toMeasure := fun n ↦ by
    rw [tsub_le_iff_right, e₁, e₂ n]
    refine le_trans ?_ (lintegral_add_left (show Measurable fun z : PathPair N E ↦
      edist (z.1 i) a by fun_prop) _).le
    refine lintegral_mono fun z ↦ (edist_triangle _ (z.1 i) _).trans ?_
    rw [add_comm, edist_comm (z.2 i)]
    exact add_le_add le_rfl (hle z)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ hl hu
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds hπ (.inr ENNReal.zero_ne_top)
  · simpa using tendsto_const_nhds.add hπ

/-- The laws of paths with first moments, with the adapted distance, form a metric space. It is not
an instance, since these laws also carry the weak topology. -/
@[reducible]
noncomputable def adaptedMetricSpace (a : E) :
    MetricSpace {P : ProbabilityMeasure (Fin N → E) //
      ∀ i, ∫⁻ x : Fin N → E, edist (x i) a ∂P.toMeasure ≠ ∞} where
  dist P Q := (adaptedDist P.1 Q.1).toReal
  dist_self P := by rw [adaptedDist_eq_zero_iff.2 rfl, ENNReal.toReal_zero]
  dist_comm P Q := by rw [adaptedDist_comm]
  dist_triangle P Q R := ENNReal.toReal_le_add (adaptedDist_triangle _ _ _)
    (adaptedDist_ne_top P.2 Q.2) (adaptedDist_ne_top Q.2 R.2)
  eq_of_dist_eq_zero {P Q} h := Subtype.ext <| adaptedDist_eq_zero_iff.1 <|
    ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (adaptedDist_ne_top P.2 Q.2)

/-! ### Functions that are Lipschitz in the path -/

section LipschitzPath

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] {C : (ι → F) → ℝ} {L : ℝ≥0}

/-- A function that is Lipschitz for the distance `∑ᵢ ‖xᵢ - yᵢ‖` is continuous. -/
theorem continuous_of_abs_sub_le_sum (hC : ∀ x y, |C x - C y| ≤ L * ∑ i, ‖x i - y i‖) :
    Continuous C := by
  refine (LipschitzWith.of_dist_le_mul (K := L * Fintype.card ι) fun x y ↦ ?_).continuous
  have h : ∑ i, ‖x i - y i‖ ≤ Fintype.card ι * dist x y := by
    refine (Finset.sum_le_card_nsmul _ _ (dist x y) fun i _ ↦ ?_).trans_eq (by simp)
    rw [← dist_eq_norm]
    exact dist_le_pi_dist x y i
  push_cast
  rw [Real.dist_eq, mul_assoc]
  exact (hC x y).trans (by gcongr)

/-- A function that is Lipschitz for the distance `∑ᵢ ‖xᵢ - yᵢ‖` is integrable under a law with
first moments. -/
theorem integrable_of_abs_sub_le_sum [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F] (hC : ∀ x y, |C x - C y| ≤ L * ∑ i, ‖x i - y i‖) {μ : Measure (ι → F)}
    [IsFiniteMeasure μ] (hμ : Integrable id μ) : Integrable C μ := by
  refine Integrable.mono' (g := fun x ↦ |C 0| + L * ∑ i, ‖x i‖) ?_
    (continuous_of_abs_sub_le_sum hC).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  · exact (integrable_const _).add
      ((integrable_finsetSum _ fun i _ ↦ (hμ.eval i).norm).const_mul _)
  · have h := hC x 0
    simp only [Pi.zero_apply, sub_zero] at h
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (C x) (C 0)]

end LipschitzPath

end MathFinLib
