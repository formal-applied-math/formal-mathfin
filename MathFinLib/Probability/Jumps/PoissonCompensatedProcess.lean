/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Jumps.PoissonCompensatedClip
public import MathFinLib.Probability.Jumps.PoissonCompensatedJumpQV

/-!
# The compensated-Poisson integral as a martingale in time

For `H` in the `L²` closure `levyClosure N` of the marked simple integrands, the integral over a
time slab `(a, c]` is the continuous linear map
`levySlabIntegral N a c : levyClosure N →L[ℝ] L²(P)`, the norm-continuous extension of
`V ↦ ∫ (clipSimple a c V) dÑ` (truncation does not increase the norm). Three facts hold on
simple integrands and pass to the closure by density and continuity:

* a past-event integral vanishes: `∫_F ∫_{(a,c]} H dÑ dP = 0` for every event `F` of the past `𝓕_a`;
* the slabs add: `∫_{(0,j]} = ∫_{(0,i]} + ∫_{(i ⊔ 0, j]}` for `i ≤ j`;
* the integral up to `t` is `𝓕_t`-measurable (the closed subspace of `𝓕_t`-measurable classes).

Together they give that `t ↦ ∫_{(0,t]} H dÑ` is a martingale for the past filtration
`N.pastFiltration`, with its mean-zero increments.

## Main definitions

* `levySlabIntegral`: the integral over a time slab `(a, c]`, a CLM on `levyClosure N`.
* `levyIntegralProcess`: a strongly adapted representative of `t ↦ ∫_{(0,t]} H dÑ`.

## Main results

* `setIntegral_levySlabIntegral_eq_zero`: `∫_F ∫_{(a,c]} H dÑ dP = 0` for `F` in the past `𝓕_a`.
* `condExp_levySlabIntegral_eq_zero`: `𝔼[∫_{(a,c]} H dÑ | 𝓕_a] = 0`.
* `levySlabIntegral_add`: the slab integrals add.
* `martingale_levyIntegralProcess`: `t ↦ ∫_{(0,t]} H dÑ` is a `Martingale` for `N.pastFiltration`.
* `norm_levySlabIntegral_le`: the slab integral does not increase the `L²` norm.
* `martingale_levyIntegralProcess_eLpNorm_le`: that martingale has `L²` norm at most
  `‖∫ H dÑ‖ = ‖H‖` at every time.
* `jumpQV_clipSimple`: the realized jump quadratic variation on `(0, T]` of a simple integrand.
* `integral_jumpQV_clipSimple`: its mean is `𝔼[(∫_{(0,T]} V dÑ)²]`.

## References

* [Applebaum (2009)][Applebaum2009], Thm 4.2.3

## Tags

compensated Poisson integral, martingale, stopped integral, adapted process, jump quadratic
variation, Lévy stochastic integral, MSC 60G51, MSC 60H05, MSC 60G55
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-- **The compensated-Poisson integral over the time slab `(a, c]`**, as a CLM on the `L²` closure
of the marked simple integrands: the norm-continuous extension of `V ↦ ∫ (clipSimple a c V) dÑ`
along the dense embedding `embCorestrict`. -/
noncomputable def levySlabIntegral (N : PoissonRandomMeasure P ν) (a c : ℝ) :
    levyClosure N →L[ℝ] Lp ℝ 2 P := by
  -- the same `refine … ?_; exact` as `itoLevyIntegralL2`, to bridge the submodule instance diamond
  refine LinearMap.extendOfNorm (E := ↥(levySimpleModule N)) (F := Lp ℝ 2 P)
    ((intAssembly N).comp (clipSimple N a c)) ?_
  exact embCorestrict N

/-- The slab integral agrees with the elementary integral of the truncation on a simple
integrand. -/
theorem levySlabIntegral_embCorestrict (N : PoissonRandomMeasure P ν) (a c : ℝ)
    (V : levySimpleModule N) :
    levySlabIntegral N a c (embCorestrict N V) = intAssembly N (clipSimple N a c V) := by
  unfold levySlabIntegral
  exact LinearMap.extendOfNorm_eq (embCorestrict_denseRange N)
    ⟨1, fun z ↦ by
      rw [one_mul, ← Submodule.norm_coe]; exact norm_intAssembly_clipSimple_le N a c z⟩ V

/-- The `L²` class of an elementary integral is represented by `intSum`. -/
lemma intAssembly_ae_eq (N : PoissonRandomMeasure P ν) (W : levySimpleModule N) :
    (⇑(intAssembly N W) : Ω → ℝ) =ᵐ[P] intSum N W :=
  (memLp_intSum N W).coeFn_toLp

/-- **The slab integral has zero integral over every event of the past `𝓕_a`.** -/
theorem setIntegral_levySlabIntegral_eq_zero (N : PoissonRandomMeasure P ν) (a c : ℝ)
    {F : Set Ω} (hF : MeasurableSet[N.pastFiltration a] F) (H : levyClosure N) :
    ∫ ω in F, levySlabIntegral N a c H ω ∂P = 0 := by
  have hFm : MeasurableSet F := N.pastFiltration.le a _ hF
  obtain ⟨e, he⟩ : ∃ e : Lp ℝ 2 P, ∀ f : Lp ℝ 2 P, ⟪e, f⟫_ℝ = ∫ ω in F, f ω ∂P :=
    ⟨indicatorConstLp 2 hFm (measure_ne_top P F) (1 : ℝ), fun f ↦
      L2.inner_indicatorConstLp_one hFm (measure_ne_top P F) f⟩
  have hclosed : IsClosed {H : levyClosure N | ⟪e, levySlabIntegral N a c H⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner (levySlabIntegral N a c).continuous) continuous_const
  rw [← he]
  refine (embCorestrict_denseRange N).induction_on
    (p := fun H ↦ ⟪e, levySlabIntegral N a c H⟫_ℝ = 0) H hclosed fun V ↦ ?_
  show ⟪e, levySlabIntegral N a c (embCorestrict N V)⟫_ℝ = 0
  rw [levySlabIntegral_embCorestrict, he]
  exact (integral_congr_ae (ae_restrict_of_ae (intAssembly_ae_eq N _))).trans
    (setIntegral_intSum_eq_zero N (clipSimple N a c V) (clipSimple_support_start N a c V) hF)

/-- **Conditionally mean-zero increments on the closure**: `𝔼[∫_{(a,c]} H dÑ | 𝓕_a] = 0`. -/
theorem condExp_levySlabIntegral_eq_zero (N : PoissonRandomMeasure P ν) (a c : ℝ)
    (H : levyClosure N) :
    P[(⇑(levySlabIntegral N a c H) : Ω → ℝ) | N.pastFiltration a] =ᵐ[P] 0 :=
  condExp_eq_zero_of_setIntegral_eq_zero (N.pastFiltration.le a)
    ((Lp.memLp _).integrable one_le_two) fun _ hF ↦
      setIntegral_levySlabIntegral_eq_zero N a c hF H

/-- A time interval splits at an interior point. -/
lemma Ioc_split (a : ℝ) {i j : ℝ} (hij : i ≤ j) :
    Set.Ioc a j = Set.Ioc a i ∪ Set.Ioc (max a i) j := by
  ext x
  simp only [Set.mem_Ioc, Set.mem_union, max_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x ≤ i
    · exact Or.inl ⟨h1, hx⟩
    · exact Or.inr ⟨⟨h1, not_le.1 hx⟩, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨h1, h2.trans hij⟩
    · exact ⟨h1, h3⟩

/-- The two pieces of a split interval are disjoint. -/
lemma disjoint_Ioc_split (a i j : ℝ) : Disjoint (Set.Ioc a i) (Set.Ioc (max a i) j) := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  exact absurd hx.2 (not_le.2 (max_lt_iff.1 hx'.1).2)

/-- The compensated increment of a box cut to `(0, j]` is the sum of the increments of its
cuts to `(0, i]` and `(0 ⊔ i, j]`, for `i ≤ j`, almost surely. -/
lemma compensated_clip_add (N : PoissonRandomMeasure P ν) (V : levySimpleModule N) {i j : ℝ}
    (hij : i ≤ j) {b : ℝ × ℝ × Set E} (hb : b ∈ V.1.support) :
    ∀ᵐ ω ∂P, N.compensated (indexBox (clipIdx 0 j b)) ω
      = N.compensated (indexBox (clipIdx 0 i b)) ω
        + N.compensated (indexBox (clipIdx (max 0 i) j b)) ω := by
  have hbox (a c : ℝ) : MeasurableSet (indexBox (clipIdx a c b)) :=
    measurableSet_Ioc.prod (V.2.markMeasurable b hb)
  have hfin (a c : ℝ) : referenceIntensity ν (indexBox (clipIdx a c b)) ≠ ⊤ :=
    referenceIntensity_box_ne_top (V.2.markFinite b hb)
  have hset : indexBox (clipIdx 0 j b)
      = indexBox (clipIdx 0 i b) ∪ indexBox (clipIdx (max 0 i) j b) := by
    simp only [indexBox_clipIdx]
    rw [Ioc_split 0 hij, Set.union_prod, Set.inter_union_distrib_left]
  have hdisj : Disjoint (indexBox (clipIdx 0 i b)) (indexBox (clipIdx (max 0 i) j b)) := by
    simp only [indexBox_clipIdx]
    exact (Set.disjoint_prod.2 (Or.inl (disjoint_Ioc_split 0 i j))).mono
      Set.inter_subset_right Set.inter_subset_right
  rw [hset]
  exact compensated_add_of_disjoint N (hbox _ _) (hbox _ _) hdisj (hfin _ _) (hfin _ _)

/-- **The slab integrals add**: for `i ≤ j`,
`∫_{(0,j]} H dÑ = ∫_{(0,i]} H dÑ + ∫_{(0 ⊔ i, j]} H dÑ`. -/
theorem levySlabIntegral_add (N : PoissonRandomMeasure P ν) {i j : ℝ} (hij : i ≤ j)
    (H : levyClosure N) :
    levySlabIntegral N 0 j H
      = levySlabIntegral N 0 i H + levySlabIntegral N (max 0 i) j H := by
  refine (embCorestrict_denseRange N).induction_on
    (p := fun H ↦ levySlabIntegral N 0 j H
      = levySlabIntegral N 0 i H + levySlabIntegral N (max 0 i) j H) H
    (isClosed_eq (levySlabIntegral N 0 j).continuous
      ((levySlabIntegral N 0 i).continuous.add (levySlabIntegral N (max 0 i) j).continuous))
    fun V ↦ ?_
  show levySlabIntegral N 0 j (embCorestrict N V)
    = levySlabIntegral N 0 i (embCorestrict N V)
      + levySlabIntegral N (max 0 i) j (embCorestrict N V)
  simp only [levySlabIntegral_embCorestrict]
  refine Lp.ext ?_
  have hall : ∀ᵐ ω ∂P, ∀ b ∈ V.1.support,
      N.compensated (indexBox (clipIdx 0 j b)) ω
        = N.compensated (indexBox (clipIdx 0 i b)) ω
          + N.compensated (indexBox (clipIdx (max 0 i) j b)) ω :=
    (Filter.eventually_all_finset _).2 fun b hb ↦ compensated_clip_add N V hij hb
  filter_upwards [intAssembly_ae_eq N (clipSimple N 0 j V),
    intAssembly_ae_eq N (clipSimple N 0 i V),
    intAssembly_ae_eq N (clipSimple N (max 0 i) j V),
    Lp.coeFn_add (intAssembly N (clipSimple N 0 i V)) (intAssembly N (clipSimple N (max 0 i) j V)),
    hall] with ω h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h1, h2, h3]
  simp only [intSum_clipSimple]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b hb ↦ by rw [h5 b hb, mul_add]

/-- **Adaptedness of the elementary integral up to `t`**: `∫_{(0,t]} V dÑ` is `𝓕_t`-measurable. Each
term `φ_b · Ñ(box b ∩ (0,t] × E)` has a count on a set inside `(-∞,t] × E`, and either `φ_b` is
adapted at `b.1 ≤ t`, or the cut box is empty. -/
lemma measurable_intSum_clipSimple (N : PoissonRandomMeasure P ν) (t : ℝ) (V : levySimpleModule N) :
    Measurable[N.pastFiltration t] (intSum N (clipSimple N 0 t V)) := by
  rw [intSum_clipSimple]
  refine Finset.measurable_sum _ fun b hb ↦ ?_
  by_cases hbt : b.1 ≤ t
  · refine ((V.2.measurable_coe b).mono (N.pastFiltration.mono hbt) le_rfl).mul ?_
    have hsub : indexBox (clipIdx 0 t b) ⊆ Set.Iic t ×ˢ Set.univ := by
      rw [indexBox_clipIdx]
      exact Set.inter_subset_right.trans (Set.prod_mono Set.Ioc_subset_Iic_self le_rfl)
    have hle : MeasurableSpace.comap (fun ω ↦ N.N ω (indexBox (clipIdx 0 t b))) inferInstance
        ≤ N.pastFiltration t :=
      le_iSup₂_of_le (indexBox (clipIdx 0 t b))
        ⟨hsub, measurableSet_Ioc.prod (V.2.markMeasurable b hb)⟩ le_rfl
    exact (((comap_measurable (fun ω ↦ N.N ω (indexBox (clipIdx 0 t b)))).mono hle
      le_rfl).ennreal_toReal).sub measurable_const
  · have hempty : indexBox (clipIdx 0 t b) = ∅ := by
      have : Set.Ioc (b.1 ⊔ 0) (b.2.1 ⊓ t) = ∅ :=
        Set.Ioc_eq_empty (not_lt.2 ((inf_le_right.trans (not_le.1 hbt).le).trans le_sup_left))
      simp only [indexBox, clipIdx, this, Set.empty_prod]
    have hz : (fun ω ↦ V.1 b ω * N.compensated (indexBox (clipIdx 0 t b)) ω) = fun _ ↦ 0 := by
      funext ω; simp [PoissonRandomMeasure.compensated, hempty]
    rw [hz]; exact measurable_const

/-- **The integral up to `t` is `𝓕_t`-measurable on the closure**: the `𝓕_t`-measurable classes are
a closed subspace of `L²(P)`, and contain every elementary integral. -/
theorem aestronglyMeasurable_levySlabIntegral (N : PoissonRandomMeasure P ν) (H : levyClosure N)
    (t : ℝ) : AEStronglyMeasurable[N.pastFiltration t] (⇑(levySlabIntegral N 0 t H) : Ω → ℝ) P := by
  refine (embCorestrict_denseRange N).induction_on
    (p := fun H ↦ AEStronglyMeasurable[N.pastFiltration t]
      (⇑(levySlabIntegral N 0 t H) : Ω → ℝ) P) H
    ((isClosed_aestronglyMeasurable (N.pastFiltration.le t)).preimage
      (levySlabIntegral N 0 t).continuous) fun V ↦ ?_
  show AEStronglyMeasurable[N.pastFiltration t]
    (⇑(levySlabIntegral N 0 t (embCorestrict N V)) : Ω → ℝ) P
  rw [levySlabIntegral_embCorestrict]
  exact (measurable_intSum_clipSimple N t V).stronglyMeasurable.aestronglyMeasurable.congr
    (intAssembly_ae_eq N _).symm

/-- A strongly adapted representative of the process `t ↦ ∫_{(0,t]} H dÑ`. -/
noncomputable def levyIntegralProcess (N : PoissonRandomMeasure P ν) (H : levyClosure N)
    (t : ℝ) : Ω → ℝ :=
  (aestronglyMeasurable_levySlabIntegral N H t).mk _

lemma levyIntegralProcess_ae_eq (N : PoissonRandomMeasure P ν) (H : levyClosure N) (t : ℝ) :
    levyIntegralProcess N H t =ᵐ[P] ⇑(levySlabIntegral N 0 t H) :=
  (aestronglyMeasurable_levySlabIntegral N H t).ae_eq_mk.symm

/-- **The compensated-Poisson integral is a martingale in time.** For every `H` in the `L²` closure
of the marked simple integrands, `t ↦ ∫_{(0,t]} H dÑ` is a (strongly adapted representative of a)
`Martingale` for the past filtration of the Poisson random measure: its increment over `(i, j]` is
`∫_{(0 ⊔ i, j]} H dÑ`, which has zero conditional expectation given `𝓕_{0 ⊔ i} ⊇ 𝓕_i`. -/
theorem martingale_levyIntegralProcess (N : PoissonRandomMeasure P ν) (H : levyClosure N) :
    Martingale (levyIntegralProcess N H) N.pastFiltration P := by
  refine ⟨fun t ↦ (aestronglyMeasurable_levySlabIntegral N H t).stronglyMeasurable_mk,
    fun i j hij ↦ ?_⟩
  have hint (a c : ℝ) : Integrable (⇑(levySlabIntegral N a c H) : Ω → ℝ) P :=
    (Lp.memLp _).integrable one_le_two
  have hjAE : levyIntegralProcess N H j =ᵐ[P]
      ⇑(levySlabIntegral N 0 i H) + ⇑(levySlabIntegral N (max 0 i) j H) := by
    filter_upwards [levyIntegralProcess_ae_eq N H j,
      Lp.coeFn_add (levySlabIntegral N 0 i H) (levySlabIntegral N (max 0 i) j H)] with ω h1 h2
    rw [h1, levySlabIntegral_add N hij H, h2]
  have hA : P[(⇑(levySlabIntegral N 0 i H) : Ω → ℝ) | N.pastFiltration i]
      =ᵐ[P] ⇑(levySlabIntegral N 0 i H) :=
    condExp_of_aestronglyMeasurable' (N.pastFiltration.le i)
      (aestronglyMeasurable_levySlabIntegral N H i) (hint 0 i)
  have hB : P[(⇑(levySlabIntegral N (max 0 i) j H) : Ω → ℝ) | N.pastFiltration i] =ᵐ[P] 0 :=
    condExp_eq_zero_of_setIntegral_eq_zero (N.pastFiltration.le i) (hint _ _) fun F hF ↦
      setIntegral_levySlabIntegral_eq_zero N (max 0 i) j
        (N.pastFiltration.mono (le_max_right 0 i) _ hF) H
  filter_upwards [condExp_congr_ae hjAE,
    condExp_add (hint 0 i) (hint (max 0 i) j) (N.pastFiltration i), hA, hB,
    levyIntegralProcess_ae_eq N H i] with ω h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, Pi.zero_apply, add_zero, h5]

/-- **Truncation to a time slab does not increase the `L²` norm**: `‖∫_{(a,c]} H dÑ‖ ≤ ‖H‖`
for every `H` in the closure. It holds on simple integrands (`norm_intAssembly_clipSimple_le`)
and passes to the closure by density. -/
theorem norm_levySlabIntegral_le (N : PoissonRandomMeasure P ν) (a c : ℝ) (H : levyClosure N) :
    ‖levySlabIntegral N a c H‖ ≤ ‖H‖ := by
  refine (embCorestrict_denseRange N).induction_on
    (p := fun H ↦ ‖levySlabIntegral N a c H‖ ≤ ‖H‖) H
    (isClosed_le (levySlabIntegral N a c).continuous.norm continuous_norm) fun V ↦ ?_
  show ‖levySlabIntegral N a c (embCorestrict N V)‖ ≤ ‖embCorestrict N V‖
  rw [levySlabIntegral_embCorestrict, ← Submodule.norm_coe]
  exact norm_intAssembly_clipSimple_le N a c V

/-- **The compensated-Poisson integral is an `L²`-bounded martingale in time.** For every `H` in
the `L²` closure of the marked simple integrands, `t ↦ ∫_{(0,t]} H dÑ` is a martingale for the past
filtration of `N` (`martingale_levyIntegralProcess`) whose `L²` norm at every time is at most the
`L²` norm of the whole integral `∫ H dÑ`, which by the Itô–Lévy isometry (`itoLevyIntegralL2_norm`)
is `‖H‖`. -/
theorem martingale_levyIntegralProcess_eLpNorm_le (N : PoissonRandomMeasure P ν)
    (H : levyClosure N) :
    Martingale (levyIntegralProcess N H) N.pastFiltration P ∧
      ∀ t, eLpNorm (levyIntegralProcess N H t) 2 P ≤ ENNReal.ofReal ‖itoLevyIntegralL2 N H‖ :=
  ⟨martingale_levyIntegralProcess N H, fun t ↦ by
    rw [eLpNorm_congr_ae (levyIntegralProcess_ae_eq N H t)]
    calc eLpNorm (⇑(levySlabIntegral N 0 t H)) 2 P = ENNReal.ofReal ‖levySlabIntegral N 0 t H‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          ((norm_levySlabIntegral_le N 0 t H).trans_eq (itoLevyIntegralL2_norm N H).symm)⟩

/-- A square of a slab-indicator product is the indicator of the squared function. -/
lemma indicator_mul_sq {α : Type*} (S : Set α) (f : α → ℝ) (z : α) :
    (S.indicator (fun _ ↦ (1 : ℝ)) z * f z) ^ 2 = S.indicator (fun z ↦ f z ^ 2) z := by
  by_cases h : z ∈ S <;> simp [h]

/-- **The realized jump quadratic variation on `(0, T]`** of a marked simple integrand is the
`N`-integral of `H²` over the slab: the sum of the squared jumps up to `T`. -/
theorem jumpQV_clipSimple (N : PoissonRandomMeasure P ν) (T : ℝ) (V : levySimpleModule N)
    (ω : Ω) :
    jumpQV N (clipSimple N 0 T V) ω
      = ∫ z in Set.Ioc 0 T ×ˢ Set.univ, (embFun N V (ω, z)) ^ 2 ∂(N.N ω) := by
  unfold jumpQV
  rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  beta_reduce
  rw [embFun_clipSimple]
  exact indicator_mul_sq (Set.Ioc 0 T ×ˢ Set.univ) (fun z ↦ embFun N V (ω, z)) z

/-- **Quadratic variation on `[0, T]`**: the mean of the sum of the squared jumps of `H` up to `T`
is the second moment of the integral up to `T`, `𝔼[∫_{(0,T]} H² dN] = 𝔼[(∫_{(0,T]} H dÑ)²]`, for a
marked simple integrand `H`. -/
theorem integral_jumpQV_clipSimple (N : PoissonRandomMeasure P ν) (T : ℝ) (V : levySimpleModule N) :
    ∫ ω, (∫ z in Set.Ioc 0 T ×ˢ Set.univ, (embFun N V (ω, z)) ^ 2 ∂(N.N ω)) ∂P
      = ∫ ω, (intSum N (clipSimple N 0 T V) ω) ^ 2 ∂P := by
  simp only [← jumpQV_clipSimple]
  exact integral_jumpQV_eq_integral_sq N _

end MathFinLib
