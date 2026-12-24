/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Risk.CompleteMixability
public import MathFinLib.Risk.CompleteMixability.QuantileGrid
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Pairs of copies: the law of `X + X'`

Two facts about `F ∗ F`, the law of the sum of two independent copies of `F`, that reduce
complete mixability of `F` to that of `F ∗ F`.

* If `F` is absolutely continuous and carried by a bounded interval, `F ∗ F`
  contains a multiple of a uniform law, even when `F` itself does not (a density supported on a
  fat Cantor set). `F` dominates a multiple of the uniform law on a set `A` of positive measure;
  a compact `C ⊆ A` symmetric about a point `t / 2` overlaps its translates by `g` near `0` in
  more than half its measure (the quantitative form of Steinhaus's theorem in Mathlib), and the
  density of `F ∗ F` at `t + g` is at least that overlap.
* A joint mix of `a` copies of `F ∗ F` and one of `F` splits into a complete mix of `2a + 1`
  copies of `F`: draw each pair from the law of `(X, X')` given `X + X'`, through one uniform
  variable and the quantile function of the kernel.

## Main results

* `MathFinLib.exists_uniform_le_conv_self`: `F ∗ F` dominates `q` times a uniform law.
* `MathFinLib.completelyMixable_two_mul_add_one_of_conv`: splitting the pairs.

## References

* [Y. Shmalo, *Absolutely continuous laws on a bounded interval are completely mixable for all
  large n*][Shmalo2026CompleteMixability], Lemmas 4.1 and 4.2

## Tags

complete mixability, convolution, disintegration, MSC 60E05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology Pointwise
open scoped ENNReal

/-! ### A set where `F` has density bounded below -/

/-- An absolutely continuous law carried by `[a, b]` dominates a multiple of the uniform law on a
set of positive measure. -/
lemma exists_set_smul_restrict_le_of_ac {F : Measure ℝ} [IsProbabilityMeasure F]
    (hac : F ≪ volume) {a b : ℝ} (hab : F (Icc a b)ᶜ = 0) :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Icc a b ∧ 0 < volume A ∧
      ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ δ • volume.restrict A ≤ F := by
  set f := F.rnDeriv volume
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hF : volume.withDensity f = F := Measure.withDensity_rnDeriv_eq F volume hac
  have hF1 : F (Icc a b) = 1 := (prob_compl_eq_zero_iff measurableSet_Icc).1 hab
  let A : ℕ → Set ℝ := fun n ↦ Icc a b ∩ {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ f x}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_Icc.inter (measurableSet_le measurable_const hf)
  suffices h : ∃ n, 0 < volume (A n) by
    obtain ⟨n, hn⟩ := h
    refine ⟨A n, hAm n, inter_subset_left, hn, ((n : ℝ≥0∞) + 1)⁻¹, ?_, ?_, ?_⟩
    · exact ENNReal.inv_ne_zero.2
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    · exact ENNReal.inv_ne_top.2 (by simp)
    · rw [← hF]
      refine Measure.le_iff.2 fun B hB ↦ ?_
      rw [withDensity_apply _ hB, Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
      calc ((n : ℝ≥0∞) + 1)⁻¹ * volume (B ∩ A n)
          = ∫⁻ x in B, (A n).indicator (fun _ ↦ ((n : ℝ≥0∞) + 1)⁻¹) x ∂volume := by
            rw [lintegral_indicator_const (hAm n), Measure.restrict_apply (hAm n), inter_comm]
        _ ≤ ∫⁻ x in B, f x ∂volume := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ A n
            · simpa [hx] using hx.2
            · simp [hx]
  by_contra hcon
  push Not at hcon
  have hnull : ∀ n, volume (A n) = 0 := fun n ↦ nonpos_iff_eq_zero.1 (hcon n)
  have hsub : Icc a b ∩ {x | f x ≠ 0} ⊆ ⋃ n, A n := by
    rintro x ⟨hx, hfx⟩
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hfx
    exact mem_iUnion.2 ⟨n, hx, (ENNReal.inv_le_inv.2 (by simp)).trans hn.le⟩
  have hz : volume (Icc a b ∩ {x | f x ≠ 0}) = 0 :=
    measure_mono_null hsub (measure_iUnion_null hnull)
  have : F (Icc a b) = 0 := by
    rw [← hF, withDensity_apply _ measurableSet_Icc]
    refine (lintegral_eq_zero_iff hf).2 ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with x hx hxI
    by_contra hfx
    exact hx ⟨hxI, hfx⟩
  rw [hF1] at this
  exact one_ne_zero this

/-- Some reflection `x ↦ t - x` of a set of positive measure meets it in a set of positive
measure. -/
lemma exists_pos_volume_inter_reflect {A : Set ℝ} (hA : MeasurableSet A) (hpos : 0 < volume A) :
    ∃ t : ℝ, 0 < volume {x | x ∈ A ∧ t - x ∈ A} := by
  by_contra hcon
  push Not at hcon
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 - p.1 ∈ A} :=
    (measurable_fst hA).inter ((measurable_snd.sub measurable_fst) hA)
  have h1 := (measurePreserving_prod_add (volume : Measure ℝ) volume).measure_preimage
    hS.nullMeasurableSet
  have h2 : (fun z : ℝ × ℝ ↦ (z.1, z.1 + z.2)) ⁻¹' {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 - p.1 ∈ A} =
      A ×ˢ A := by
    ext z; simp
  rw [h2, Measure.prod_prod, Measure.prod_apply_symm hS] at h1
  have h3 : ∫⁻ y, volume ((fun x ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 ∈ A ∧ p.2 - p.1 ∈ A}) = 0 :=
    (lintegral_congr fun y ↦ nonpos_iff_eq_zero.1 (hcon y)).trans lintegral_zero
  rw [h3] at h1
  exact (ENNReal.mul_pos hpos.ne' hpos.ne').ne' h1

/-- A set of positive measure contains a compact set of positive measure that is symmetric about a
point. -/
lemma exists_isCompact_symm_pos_volume {A : Set ℝ} (hA : MeasurableSet A) (hpos : 0 < volume A) :
    ∃ t : ℝ, ∃ C : Set ℝ, IsCompact C ∧ C ⊆ A ∧ 0 < volume C ∧ ∀ x ∈ C, t - x ∈ C := by
  obtain ⟨t, ht⟩ := exists_pos_volume_inter_reflect hA hpos
  have hm : MeasurableSet {x | x ∈ A ∧ t - x ∈ A} :=
    hA.inter ((measurable_const.sub measurable_id) hA)
  obtain ⟨K, hKA, hK, hKpos⟩ := hm.exists_lt_isCompact ht
  refine ⟨t, K ∪ (fun x ↦ t - x) '' K, hK.union (hK.image (continuous_const.sub continuous_id)),
    union_subset (fun x hx ↦ (hKA hx).1) ?_, hKpos.trans_le (measure_mono subset_union_left), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hKA hx).2
  · rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl (by simpa using hy)

/-- A compact set of positive measure overlaps its small translates in more than half of its
measure (the quantitative form of Steinhaus's theorem). -/
lemma eventually_half_lt_measure_inter_vadd {C : Set ℝ} (hC : IsCompact C)
    (hpos : 0 < volume C) : ∀ᶠ g in 𝓝 (0 : ℝ), volume C / 2 < volume (C ∩ (g +ᵥ C)) := by
  have hfin : volume C ≠ ∞ := hC.measure_lt_top.ne
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  filter_upwards [eventually_nhds_zero_measure_vadd_sdiff_lt (μ := (volume : Measure ℝ)) hC
    hC.isClosed (ε := volume C / 2) (ENNReal.half_pos hpos.ne').ne'] with g hg
  by_contra h
  have hsum := measure_inter_add_sdiff (μ := (volume : Measure ℝ)) (g +ᵥ C) hCm
  rw [measure_vadd, inter_comm] at hsum
  have : volume C < volume C := calc
    volume C = volume (C ∩ (g +ᵥ C)) + volume ((g +ᵥ C) \ C) := hsum.symm
    _ < volume C / 2 + volume C / 2 :=
        ENNReal.add_lt_add_of_le_of_lt
          (ne_top_of_le_ne_top (ENNReal.div_ne_top hfin two_ne_zero) (not_lt.1 h)) (not_lt.1 h) hg
    _ = volume C := ENNReal.add_halves _
  exact lt_irrefl _ this

/-- For a compact set `C` symmetric about `t / 2`, the points `x` of `C` with `s - x ∈ C` form
the overlap of `C` with its translate by `s - t`. -/
lemma setOf_mem_and_sub_mem_eq_inter_vadd {C : Set ℝ} {t : ℝ} (hsymm : ∀ x ∈ C, t - x ∈ C)
    (s : ℝ) :
    {x | x ∈ C ∧ s - x ∈ C} = C ∩ ((s - t) +ᵥ C) := by
  ext x
  simp only [mem_setOf_eq, mem_inter_iff, mem_vadd_set, vadd_eq_add]
  refine and_congr_right fun hx ↦ ⟨fun h ↦ ⟨t - (s - x), hsymm _ h, by ring⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have : s - (s - t + y) = t - y := by ring
  rw [this]
  exact hsymm y hy

/-- **A lower bound for `F ∗ F` from a lower bound for the overlap measure.** If
`δ • volume.restrict C ≤ F` and `volume {x ∈ C | s - x ∈ C} ≥ c₀` for all `s` in `B`, then
`F ∗ F` charges `B` by at least `δ² c₀ volume B`. -/
lemma mul_mul_le_conv_apply {F : Measure ℝ} [IsProbabilityMeasure F] {C : Set ℝ}
    (hC : MeasurableSet C) {δ : ℝ≥0∞} (hδ : δ • volume.restrict C ≤ F) {B : Set ℝ}
    (hB : MeasurableSet B) {c₀ : ℝ≥0∞}
    (hc₀ : ∀ s ∈ B, c₀ ≤ volume {x | x ∈ C ∧ s - x ∈ C}) :
    δ * δ * (c₀ * volume B) ≤ (F ∗ F) B := by
  set S : Set (ℝ × ℝ) := (fun p ↦ p.1 + p.2) ⁻¹' B
  have hS : MeasurableSet S := measurable_add hB
  have hconv : (F ∗ F) B = (F.prod F) S := Measure.map_apply measurable_add hB
  have hmono : ((δ • volume.restrict C).prod (δ • volume.restrict C)) S ≤ (F.prod F) S := by
    rw [Measure.prod_apply hS, Measure.prod_apply hS]
    exact (lintegral_mono fun x ↦ Measure.le_iff'.1 hδ _).trans (lintegral_mono' hδ le_rfl)
  rw [hconv]
  refine le_trans ?_ hmono
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, Measure.smul_apply,
    Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul, smul_eq_mul, mul_assoc]
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
  have hS' : MeasurableSet {p : ℝ × ℝ | p.1 ∈ C ∧ p.2 - p.1 ∈ C ∧ p.2 ∈ B} :=
    (measurable_fst hC).inter (((measurable_snd.sub measurable_fst) hC).inter (measurable_snd hB))
  have hpre : (fun z : ℝ × ℝ ↦ (z.1, z.1 + z.2)) ⁻¹'
      {p : ℝ × ℝ | p.1 ∈ C ∧ p.2 - p.1 ∈ C ∧ p.2 ∈ B} = S ∩ C ×ˢ C := by
    ext z
    simp only [mem_preimage, mem_setOf_eq, mem_inter_iff, mem_prod, S, add_sub_cancel_left]
    tauto
  rw [← hpre, (measurePreserving_prod_add (volume : Measure ℝ) volume).measure_preimage
    hS'.nullMeasurableSet, Measure.prod_apply_symm hS']
  refine le_trans (lintegral_indicator_const hB c₀).ge (lintegral_mono fun y ↦ ?_)
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    exact (hc₀ y hy).trans (measure_mono fun x hx ↦ ⟨hx.1, hx.2, hy⟩)
  · simp [hy]

/-- **`F ∗ F` contains a uniform piece** (Shmalo, Lemma 4.1, for absolutely continuous `F`). -/
theorem exists_uniform_le_conv_self {F : Measure ℝ} [IsProbabilityMeasure F] (hac : F ≪ volume)
    {a b : ℝ} (hab : F (Icc a b)ᶜ = 0) :
    ∃ c H q : ℝ, 0 < H ∧ 0 < q ∧ q ≤ 1 ∧ Icc (c - H) (c + H) ⊆ Icc (2 * a) (2 * b) ∧
      ENNReal.ofReal q • volume[|Icc (c - H) (c + H)] ≤ F ∗ F := by
  haveI : IsProbabilityMeasure (F ∗ F) :=
    ⟨by rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ]; simp⟩
  obtain ⟨A, hAm, hAab, hApos, δ, hδ0, hδtop, hδ⟩ := exists_set_smul_restrict_le_of_ac hac hab
  obtain ⟨t, C, hCc, hCA, hCpos, hCsymm⟩ := exists_isCompact_symm_pos_volume hAm hApos
  have hCm : MeasurableSet C := hCc.isClosed.measurableSet
  have hfin : volume C ≠ ∞ := hCc.measure_lt_top.ne
  have hδC : δ • volume.restrict C ≤ F := by
    refine le_trans (Measure.le_iff'.2 fun B ↦ ?_) hδ
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.le_iff'.1 (Measure.restrict_mono hCA le_rfl) B)
  obtain ⟨η, hη, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_half_lt_measure_inter_vadd hCc hCpos)
  set H := η / 2 with hH
  have hH0 : 0 < H := half_pos hη
  set I := Icc (t - H) (t + H) with hI
  have hover (s : ℝ) (hs : s ∈ I) : volume C / 2 < volume {x | x ∈ C ∧ s - x ∈ C} := by
    rw [setOf_mem_and_sub_mem_eq_inter_vadd hCsymm s]
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hsub : I ⊆ Icc (2 * a) (2 * b) := by
    intro s hs
    have h0 : (0 : ℝ≥0∞) ≤ volume C / 2 := zero_le
    have hne : {x | x ∈ C ∧ s - x ∈ C}.Nonempty :=
      nonempty_of_measure_ne_zero (h0.trans_lt (hover s hs)).ne'
    obtain ⟨x, hxC, hsx⟩ := hne
    have h1 := hAab (hCA hxC)
    have h2 := hAab (hCA hsx)
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  set κ : ℝ≥0∞ := δ * δ * (volume C / 2) with hκ
  have hκfin : κ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hδtop hδtop) (ENNReal.div_ne_top hfin two_ne_zero)
  have hκ0 : κ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hδ0 hδ0) (ENNReal.half_pos hCpos.ne').ne'
  have hI0 : volume I ≠ 0 := by simp [hI, hH0]
  have hItop : volume I ≠ ∞ := by simp [hI]
  have hdom : κ • volume.restrict I ≤ F ∗ F := by
    refine Measure.le_iff.2 fun B hB ↦ ?_
    rw [Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
    refine le_trans ?_ (measure_mono (inter_subset_left : B ∩ I ⊆ B))
    calc κ * volume (B ∩ I) = δ * δ * (volume C / 2 * volume (B ∩ I)) := by
          rw [hκ]; exact mul_assoc _ _ _
      _ ≤ (F ∗ F) (B ∩ I) := mul_mul_le_conv_apply hCm hδC (hB.inter measurableSet_Icc)
          (fun s hs ↦ (hover s hs.2).le)
  set q : ℝ := (κ * volume I).toReal with hq
  have hκI : κ * volume I ≠ ∞ := ENNReal.mul_ne_top hκfin hItop
  have hq0 : 0 < q := ENNReal.toReal_pos (mul_ne_zero hκ0 hI0) hκI
  have heq : ENNReal.ofReal q • volume[|I] = κ • volume.restrict I := by
    rw [ProbabilityTheory.cond, smul_smul, hq, ENNReal.ofReal_toReal hκI, mul_assoc,
      ENNReal.mul_inv_cancel hI0 hItop, mul_one]
  have hdom' : ENNReal.ofReal q • volume[|I] ≤ F ∗ F := heq ▸ hdom
  haveI := cond_isProbabilityMeasure_of_finite hI0 hItop
  have hq1 : q ≤ 1 := by
    have h := Measure.le_iff'.1 hdom' univ
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
    exact ENNReal.ofReal_le_one.1 h
  exact ⟨t, H, q, hH0, hq0, hq1, hsub, hdom'⟩

/-! ### Splitting pairs -/

/-- A measurable function of a point and a uniform variable whose law at each point is the given
kernel: the quantile function of the kernel at that point. -/
lemma exists_measurable_param_of_kernel (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    ∃ g : ℝ × ℝ → ℝ, Measurable g ∧
      ∀ s, (volume.restrict (Ioo (0 : ℝ) 1)).map (fun ξ ↦ g (s, ξ)) = κ s := by
  refine ⟨_, measurable_quantile_param (fun s ↦ κ s)
    fun x ↦ Kernel.measurable_coe κ measurableSet_Iic, fun s ↦ ?_⟩
  refine (Measure.map_congr ?_).trans (hasLaw_quantile (κ s)).map_eq
  exact (ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun ξ hξ ↦ by simp [hξ])

/-- Sampling the kernel with a uniform variable gives the composition-product law. -/
lemma map_prod_param_eq_compProd {ν : Measure ℝ} [IsProbabilityMeasure ν] (κ : Kernel ℝ ℝ)
    [IsMarkovKernel κ] {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hκ : ∀ s, (volume.restrict (Ioo (0 : ℝ) 1)).map (fun ξ ↦ g (s, ξ)) = κ s) :
    (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))).map (fun p ↦ (p.1, g p)) = ν ⊗ₘ κ := by
  ext S hS
  have hm : Measurable fun p : ℝ × ℝ ↦ (p.1, g p) := measurable_fst.prodMk hg
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), Measure.compProd_apply hS]
  refine lintegral_congr fun s ↦ ?_
  rw [← hκ s, Measure.map_apply (f := fun ξ ↦ g (s, ξ)) (hg.comp measurable_prodMk_left)
    (measurable_prodMk_left hS)]
  rfl

/-- **Splitting pairs** (Shmalo, Lemma 4.2): `a` copies of `F ∗ F` jointly mixable with one copy
of `F` give `2a + 1` copies of `F`. Each copy of `F ∗ F`, with value `S`, is split into a pair
`(X, S - X)` where `X` is drawn from the law of the first summand given the sum, through one
uniform variable and the quantile function of that conditional law. -/
theorem completelyMixable_two_mul_add_one_of_conv {F : Measure ℝ} [IsProbabilityMeasure F]
    {a : ℕ} (h : JointlyMixable (Fin.snoc (α := fun _ ↦ Measure ℝ) (fun _ : Fin a ↦ F ∗ F) F)) :
    CompletelyMixable (2 * a + 1) F := by
  obtain ⟨ρ, hρ, hm, c, hc⟩ := h
  have hψ : Measurable fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1) := (measurable_add).prodMk measurable_fst
  set m : Measure (ℝ × ℝ) := (F.prod F).map fun p ↦ (p.1 + p.2, p.1) with hmdef
  haveI : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).2 inferInstance
  have hmfst : m.fst = F ∗ F := by
    rw [Measure.fst, hmdef, Measure.map_map measurable_fst hψ]
    rfl
  have hdis : (F ∗ F) ⊗ₘ m.condKernel = m := hmfst ▸ Measure.disintegrate m m.condKernel
  obtain ⟨g, hg, hκ⟩ := exists_measurable_param_of_kernel m.condKernel
  set U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let P : Measure ((Fin (a + 1) → ℝ) × ℝ) := ρ.prod U
  let X : (Fin a × Bool) ⊕ Unit → (Fin (a + 1) → ℝ) × ℝ → ℝ :=
    Sum.elim (fun q ω ↦ if q.2 then ω.1 q.1.castSucc - g (ω.1 q.1.castSucc, ω.2)
      else g (ω.1 q.1.castSucc, ω.2)) fun _ ω ↦ ω.1 (Fin.last a)
  have hS (i : Fin a) : Measurable fun ω : (Fin (a + 1) → ℝ) × ℝ ↦ ω.1 i.castSucc :=
    (measurable_pi_apply _).comp measurable_fst
  have hpair (i : Fin a) : Measurable fun ω : (Fin (a + 1) → ℝ) × ℝ ↦ (ω.1 i.castSucc, ω.2) :=
    (hS i).prodMk measurable_snd
  have hX (i : (Fin a × Bool) ⊕ Unit) : Measurable (X i) := by
    rcases i with ⟨i, _ | _⟩ | _
    · exact hg.comp (hpair i)
    · exact (hS i).sub (hg.comp (hpair i))
    · exact (measurable_pi_apply (Fin.last a)).comp measurable_fst
  -- the joint law of the summand `S i` and the uniform variable
  have hlaw1 (i : Fin a) : P.map (fun ω ↦ (ω.1 i.castSucc, ω.2)) = (F ∗ F).prod U := by
    have hi : ρ.map (fun x ↦ x i.castSucc) = F ∗ F := by simpa using hm i.castSucc
    have := Measure.map_prod_map ρ U (measurable_pi_apply i.castSucc) measurable_id
    rw [Measure.map_id, hi] at this
    exact this.symm
  have hlaw2 (i : Fin a) :
      P.map (fun ω ↦ (ω.1 i.castSucc, g (ω.1 i.castSucc, ω.2))) = m := by
    have := Measure.map_map (μ := P) (measurable_fst.prodMk hg) (hpair i)
    rw [show (fun ω : (Fin (a + 1) → ℝ) × ℝ ↦ (ω.1 i.castSucc, g (ω.1 i.castSucc, ω.2))) =
        (fun p : ℝ × ℝ ↦ (p.1, g p)) ∘ fun ω ↦ (ω.1 i.castSucc, ω.2) from rfl, ← this,
      hlaw1, map_prod_param_eq_compProd m.condKernel hg hκ, hdis]
  have hsnd : m.map Prod.snd = F := by
    rw [hmdef, Measure.map_map measurable_snd hψ]
    exact (Measure.map_fst_prod (μ := F) (ν := F)).trans (by simp)
  have hsub : Measurable fun q : ℝ × ℝ ↦ q.1 - q.2 := measurable_fst.sub measurable_snd
  have hdiff : m.map (fun q ↦ q.1 - q.2) = F := by
    rw [hmdef, Measure.map_map hsub hψ]
    have : ((fun q : ℝ × ℝ ↦ q.1 - q.2) ∘ fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) = Prod.snd := by
      ext p; simp
    rw [this, Measure.map_snd_prod]
    simp
  unfold CompletelyMixable
  refine JointlyMixable.of_hasLaw_equiv (P := P)
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod]; ring)) hX
    (fun i ↦ ?_) c ?_
  · rcases i with ⟨i, _ | _⟩ | _
    · show P.map (fun ω ↦ g (ω.1 i.castSucc, ω.2)) = F
      calc P.map (fun ω ↦ g (ω.1 i.castSucc, ω.2))
          = (P.map (fun ω ↦ (ω.1 i.castSucc, g (ω.1 i.castSucc, ω.2)))).map Prod.snd :=
            (Measure.map_map measurable_snd ((hS i).prodMk (hg.comp (hpair i)))).symm
        _ = F := by rw [hlaw2 i, hsnd]
    · show P.map (fun ω ↦ ω.1 i.castSucc - g (ω.1 i.castSucc, ω.2)) = F
      calc P.map (fun ω ↦ ω.1 i.castSucc - g (ω.1 i.castSucc, ω.2))
          = (P.map (fun ω ↦ (ω.1 i.castSucc, g (ω.1 i.castSucc, ω.2)))).map
              (fun q ↦ q.1 - q.2) :=
            (Measure.map_map hsub ((hS i).prodMk (hg.comp (hpair i)))).symm
        _ = F := by rw [hlaw2 i, hdiff]
    · show P.map (fun ω ↦ ω.1 (Fin.last a)) = F
      have h := Measure.map_map (μ := ρ.prod U) (measurable_pi_apply (Fin.last a)) measurable_fst
      rw [Measure.map_fst_prod, measure_univ, one_smul] at h
      have h2 : ρ.map (fun x ↦ x (Fin.last a)) = F := by simpa using hm (Fin.last a)
      exact h.symm.trans h2
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc] with ω hω
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, X,
      Finset.univ_unique, Finset.sum_singleton]
    rw [← hω, Fin.sum_univ_castSucc]
    simp

end MathFinLib
