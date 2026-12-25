/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Gaussian.NormalQuantile
public import MathFinLib.Probability.Gaussian.NormalTail
public import MathFinLib.Probability.Analysis.ConcaveAddLe
public import MathFinLib.Risk.Choquet
public import MathFinLib.Risk.Coherent
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Convex.Deriv
public import MathFinLib.Risk.ValueAtRisk
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Distortion risk measures and the Wang transform on a finite space

A **distortion risk measure** reweights the loss distribution by a **distortion function**
`g : [0, 1] → [0, 1]`, increasing with `g 0 = 0` and `g 1 = 1`. On a finite probability space
`(Ω, P)` it is the Choquet integral of the capacity `B ↦ g (P B)`:

  `ρ_g(X) = ∫ X d(g ∘ P) = ∑ₖ X x₍ₖ₎ (g (P A_k) − g (P A_{k+1}))`,

summed over the outcomes sorted by loss, `A_k` the outcomes from the `k`-th on
(`distortionRisk`, via `choquet` of `Risk/Choquet.lean`). Value-at-risk and expected shortfall at
level `α` are the distortions `g = 1_{u > 1-α}` and `g(u) = min (u / (1-α), 1)`
(`distortionRisk_varDistortion`, `distortionRisk_esDistortion`). For the first, the differences
`g (P A_k) − g (P A_{k+1})` are `0` except at one outcome, whose loss is the `α`-quantile. For the
second, the difference is, up to the factor `1 / (1-α)`, the length in `(α, 1)` of the interval of
levels at which the `k`-th loss is the quantile, so the sum is the mean of the quantile over
`(α, 1)`.

When `g` is **concave** the capacity `g ∘ P` is submodular (`isSubmodular_distortedCapacity`: the
measure is modular and `g` concave), so by the greedy-algorithm theorem of `Risk/Choquet.lean` the
integral is subadditive, and `ρ_g` is a **coherent risk measure**
(`isCoherentRiskMeasure_distortionRisk`). The four axioms are the finite-space Choquet
identities: translation adds `m g(1) = m`, homogeneity and monotonicity read off the core
maximiser, and almost-sure monotonicity holds because a null outcome carries greedy weight zero.

The **Wang transform** (Wang 2000) is `g_λ(u) = Φ (Φ⁻¹ (u) + λ)` on `(0, 1)`, with `g_λ 0 = 0` and
`g_λ 1 = 1` (`wangTransform`): it shifts the normal quantile of the probability by `λ`. For
`λ ≥ 0` it is increasing and concave, because its derivative
`φ (Φ⁻¹ u + λ) / φ (Φ⁻¹ u) = exp (−λ Φ⁻¹ u − λ² / 2)` is positive and falls with `u`
(`hasDerivAt_wangTransform`, `isConcaveDistortion_wangTransform`). So the Wang measure of a
finite loss is coherent (`isCoherentRiskMeasure_distortionRisk_wangTransform`). The continuous-law
Choquet integral, which would give the Gaussian value `m + λσ`, is not treated: this is the
finite-space theory.

## Main definitions

* `IsConcaveDistortion`: a concave increasing `g` on `[0, 1]` with `g 0 = 0`, `g 1 = 1`.
* `distortedCapacity`, `distortionRisk`: the capacity `B ↦ g (P B)` and its Choquet integral.
* `wangTransform`: the Wang distortion `u ↦ Φ (Φ⁻¹ u + λ)`.
* `varDistortion`, `esDistortion`: the distortions `u ↦ 1{u > 1 − α}` and
  `u ↦ min (u / (1 − α)) 1` of value-at-risk and expected shortfall.

## Main results

* `isSubmodular_distortedCapacity`: `g ∘ P` is submodular for a concave distortion `g`.
* `isCoherentRiskMeasure_distortionRisk`: a concave distortion gives a coherent risk measure.
* `isConcaveDistortion_wangTransform`: the Wang transform is a concave distortion for `λ ≥ 0`.
* `isCoherentRiskMeasure_distortionRisk_wangTransform`: the Wang risk measure is coherent.
* `distortionRisk_varDistortion`: value-at-risk is the distortion risk measure of
  `varDistortion`, on a finite probability space.
* `distortionRisk_esDistortion`: expected shortfall is the distortion risk measure of
  `esDistortion`, on a finite probability space; `isConcaveDistortion_esDistortion`.

## References

* [S. S. Wang, *A class of distortion operators for pricing financial and insurance
  risks*][Wang2000]
* [D. Denneberg, *Non-additive measure and integral*][Denneberg1994], Ch. 6

## Tags

distortion risk measure, Wang transform, Choquet integral, concave distortion, coherent risk
measure, subadditivity, MSC 91G70, MSC 28A25, JEL G22, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- A **concave distortion function**: an increasing concave `g` on `[0, 1]` with `g 0 = 0` and
`g 1 = 1`. -/
structure IsConcaveDistortion (g : ℝ → ℝ) : Prop where
  concaveOn : ConcaveOn ℝ (Icc 0 1) g
  monotoneOn : MonotoneOn g (Icc 0 1)
  map_zero : g 0 = 0
  map_one : g 1 = 1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **distorted capacity** `B ↦ g (P B)` of a probability measure `P` on a finite set. -/
noncomputable def distortedCapacity (g : ℝ → ℝ) (P : Measure Ω) (B : Finset Ω) : ℝ :=
  g (P.real (B : Set Ω))

/-- The **distortion risk measure** `ρ_g(X) = ∫ X d(g ∘ P)` of a loss `X` on a finite probability
space: the Choquet integral of the distorted capacity, `∑ₖ X x₍ₖ₎ (g (P A_k) − g (P A_{k+1}))`
over the outcomes sorted by loss. -/
noncomputable def distortionRisk [Fintype Ω] (g : ℝ → ℝ) (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  choquet (distortedCapacity g P) X

section Coherence

variable {P : Measure Ω} [IsProbabilityMeasure P] {g : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
lemma distortedCapacity_empty (hg : IsConcaveDistortion g) :
    distortedCapacity g P ∅ = 0 := by
  simp [distortedCapacity, hg.map_zero]

/-- The distorted capacity of an increasing distortion is monotone. -/
lemma monotone_distortedCapacity (hg : IsConcaveDistortion g) :
    Monotone (distortedCapacity g P) := fun A B hAB ↦
  hg.monotoneOn ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
    (measureReal_mono (Finset.coe_subset.2 hAB))

variable [MeasurableSingletonClass Ω]

/-- A `P`-null outcome adds nothing to the distorted capacity of any set it is not in. -/
lemma distortedCapacity_insert_of_null [DecidableEq Ω] {a : Ω} (ha : P {a} = 0) {B : Finset Ω}
    (hB : a ∉ B) : distortedCapacity g P (insert a B) = distortedCapacity g P B := by
  have hz : P.real {a} = 0 := by simp [Measure.real, ha]
  have hd : Disjoint {a} (B : Set Ω) := Set.disjoint_singleton_left.2 (by simpa using hB)
  rw [distortedCapacity, distortedCapacity, Finset.coe_insert, Set.insert_eq,
    measureReal_union hd B.measurableSet, hz, zero_add]

/-- **The distorted capacity of a concave distortion is submodular**: the measure of a union plus
that of an intersection is the sum of the measures, and a concave `g` makes the sum of its values
at the outer pair no larger than at the inner pair. -/
theorem isSubmodular_distortedCapacity [DecidableEq Ω] (hg : IsConcaveDistortion g) :
    IsSubmodular (distortedCapacity g P) := fun A B ↦ by
  have hAB := measureReal_union_add_inter (μ := P) (s := (A : Set Ω)) B.measurableSet
  simp only [distortedCapacity, Finset.coe_union, Finset.coe_inter]
  exact hg.concaveOn.add_le_add_of_add_eq ⟨measureReal_nonneg, measureReal_le_one⟩
    ⟨measureReal_nonneg, measureReal_le_one⟩
    (measureReal_mono Set.inter_subset_left) (measureReal_mono Set.subset_union_left)
    (measureReal_mono Set.inter_subset_right) (measureReal_mono Set.subset_union_right)
    (by linarith)

variable [Fintype Ω]

omit [MeasurableSingletonClass Ω] in
lemma distortedCapacity_univ (hg : IsConcaveDistortion g) :
    distortedCapacity g P Finset.univ = 1 := by
  simp [distortedCapacity, hg.map_one]

/-- **Monotonicity** of the distortion risk measure for the almost-sure order: a null outcome
carries greedy weight zero, so the comparison is only needed at outcomes of positive mass. -/
theorem distortionRisk_mono (hg : IsConcaveDistortion g) {X Y : Ω → ℝ} (h : X ≤ᵐ[P] Y) :
    distortionRisk g P X ≤ distortionRisk g P Y := by
  classical
  haveI : Nonempty Ω := P.nonempty_of_neZero
  refine choquet_le_choquet (isSubmodular_distortedCapacity hg) (distortedCapacity_empty hg)
    (monotone_distortedCapacity hg) fun ω hω ↦ ?_
  by_contra hlt
  refine hω (greedyWeight_eq_zero _ fun B hB ↦ distortedCapacity_insert_of_null ?_ hB)
  exact measure_mono_null (singleton_subset_iff.2 hlt) (ae_iff.1 h)

/-- **Translation**: `ρ_g (X + m) = ρ_g X + m`. -/
theorem distortionRisk_add_const (hg : IsConcaveDistortion g) (X : Ω → ℝ) (m : ℝ) :
    distortionRisk g P (fun ω ↦ X ω + m) = distortionRisk g P X + m := by
  classical
  haveI : Nonempty Ω := P.nonempty_of_neZero
  unfold distortionRisk
  rw [
    choquet_add_const (isSubmodular_distortedCapacity hg) (distortedCapacity_empty hg),
    distortedCapacity_univ hg, mul_one]

/-- **Positive homogeneity**: `ρ_g (c X) = c ρ_g X` for `c ≥ 0`. -/
theorem distortionRisk_const_mul (hg : IsConcaveDistortion g) (X : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    distortionRisk g P (fun ω ↦ c * X ω) = c * distortionRisk g P X := by
  classical
  haveI : Nonempty Ω := P.nonempty_of_neZero
  exact choquet_const_mul (isSubmodular_distortedCapacity hg) (distortedCapacity_empty hg) X hc

/-- **Subadditivity**: `ρ_g (X + Y) ≤ ρ_g X + ρ_g Y` for a concave distortion. -/
theorem distortionRisk_add_le (hg : IsConcaveDistortion g) (X Y : Ω → ℝ) :
    distortionRisk g P (fun ω ↦ X ω + Y ω) ≤ distortionRisk g P X + distortionRisk g P Y := by
  classical
  haveI : Nonempty Ω := P.nonempty_of_neZero
  exact choquet_add_le (isSubmodular_distortedCapacity hg) (distortedCapacity_empty hg) X Y

/-- **A concave distortion risk measure is coherent** on a finite probability space: translation
invariance, positive homogeneity, monotonicity and subadditivity (Wang 2000; Denneberg, Ch. 6). -/
theorem isCoherentRiskMeasure_distortionRisk (hg : IsConcaveDistortion g) :
    IsCoherentRiskMeasure P (distortionRisk g P) where
  mono _ _ _ _ h := distortionRisk_mono hg h
  add_const _ _ m := distortionRisk_add_const hg _ m
  const_mul _ _ _ hc := distortionRisk_const_mul hg _ hc
  add_le _ _ _ _ := distortionRisk_add_le hg _ _

end Coherence

/-! ### The Wang transform -/

/-- The **Wang transform** `g_λ(u) = Φ (Φ⁻¹ (u) + λ)` on `(0, 1)`, with `g_λ = 0` at and below
`0` and `g_λ = 1` at and above `1`: the normal quantile of the probability is shifted by `λ`. -/
noncomputable def wangTransform (lam u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else Phi (PhiInv u + lam)

lemma wangTransform_of_mem {lam u : ℝ} (hu : u ∈ Ioo 0 1) :
    wangTransform lam u = Phi (PhiInv u + lam) := by
  rw [wangTransform, if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]

@[simp] lemma wangTransform_zero (lam : ℝ) : wangTransform lam 0 = 0 := by
  simp [wangTransform]

@[simp] lemma wangTransform_one (lam : ℝ) : wangTransform lam 1 = 1 := by
  norm_num [wangTransform]

/-- The derivative of the Wang transform on `(0, 1)` is `φ (Φ⁻¹ u + λ) / φ (Φ⁻¹ u) =
exp (−λ Φ⁻¹ u − λ² / 2)`. -/
theorem hasDerivAt_wangTransform {lam u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (wangTransform lam) (Real.exp (-(lam * PhiInv u) - lam ^ 2 / 2)) u := by
  have h := (hasDerivAt_Phi (PhiInv u + lam)).comp u ((hasDerivAt_PhiInv hu).add_const lam)
  have hpos := gaussianPDFReal_pos 0 1 (PhiInv u) one_ne_zero
  rw [gaussianPDFReal_zero_one_add, mul_inv_cancel_right₀ hpos.ne'] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
  exact wangTransform_of_mem hy

/-- The Wang transform is continuous on `[0, 1]`: it tends to `0` at `0⁺` and to `1` at `1⁻`. -/
lemma continuousOn_wangTransform (lam : ℝ) : ContinuousOn (wangTransform lam) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | h0
  · have h : Tendsto (wangTransform lam) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun u ↦ Phi (PhiInv u + lam)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_Phi_atBot.comp (tendsto_atBot_add_const_right _ lam tendsto_PhiInv_nhdsGT_zero)
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
      exact (wangTransform_of_mem hu).symm
    have hc : ContinuousWithinAt (wangTransform lam) (Ioi 0) 0 := by
      rw [ContinuousWithinAt, wangTransform_zero]; exact h
    exact (continuousWithinAt_Ioi_iff_Ici.1 hc).mono Icc_subset_Ici_self
  rcases hx.2.eq_or_lt with rfl | h1
  · have h : Tendsto (wangTransform lam) (𝓝[<] 1) (𝓝 1) := by
      have h1 : Tendsto (fun u ↦ Phi (PhiInv u + lam)) (𝓝[<] 1) (𝓝 1) :=
        tendsto_Phi_atTop.comp (tendsto_atTop_add_const_right _ lam tendsto_PhiInv_nhdsLT_one)
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with u hu
      exact (wangTransform_of_mem hu).symm
    have hc : ContinuousWithinAt (wangTransform lam) (Iio 1) 1 := by
      rw [ContinuousWithinAt, wangTransform_one]; exact h
    exact (continuousWithinAt_Iio_iff_Iic.1 hc).mono Icc_subset_Iic_self
  exact (hasDerivAt_wangTransform ⟨h0, h1⟩).continuousAt.continuousWithinAt

/-- **The Wang transform is a concave distortion for `λ ≥ 0`**: it is continuous on `[0, 1]`
with `g 0 = 0`, `g 1 = 1`, and its derivative `exp (−λ Φ⁻¹ u − λ² / 2)` on `(0, 1)` is positive
and falls with `u`. -/
theorem isConcaveDistortion_wangTransform {lam : ℝ} (hlam : 0 ≤ lam) :
    IsConcaveDistortion (wangTransform lam) where
  concaveOn := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) (continuousOn_wangTransform lam) ?_ ?_
    · rw [interior_Icc]
      exact fun u hu ↦ (hasDerivAt_wangTransform hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu v hv huv
      rw [(hasDerivAt_wangTransform hu).deriv, (hasDerivAt_wangTransform hv).deriv]
      have hle : PhiInv u ≤ PhiInv v := strictMonoOn_PhiInv.monotoneOn hu hv huv
      exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hle hlam])
  monotoneOn := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuousOn_wangTransform lam) ?_ ?_
    · rw [interior_Icc]
      exact fun u hu ↦ (hasDerivAt_wangTransform hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun u hu ↦ by rw [(hasDerivAt_wangTransform hu).deriv]; exact (Real.exp_pos _).le
  map_zero := wangTransform_zero lam
  map_one := wangTransform_one lam

/-- **The Wang risk measure is coherent**: for `λ ≥ 0` the distortion risk measure of the Wang
transform `g_λ(u) = Φ (Φ⁻¹ u + λ)` on a finite probability space satisfies the four axioms of
Artzner, Delbaen, Eber and Heath. -/
theorem isCoherentRiskMeasure_distortionRisk_wangTransform [Fintype Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 ≤ lam) : IsCoherentRiskMeasure P (distortionRisk (wangTransform lam) P) :=
  isCoherentRiskMeasure_distortionRisk (isConcaveDistortion_wangTransform hlam)

/-! ### Value-at-risk and expected shortfall -/

/-- The distortion `u ↦ 1{u > 1 − α}` of value-at-risk at level `α`. It is not concave. -/
noncomputable def varDistortion (α u : ℝ) : ℝ := if 1 - α < u then 1 else 0

/-- The distortion `u ↦ min (u / (1 − α)) 1` of expected shortfall at level `α`. -/
noncomputable def esDistortion (α u : ℝ) : ℝ := min ((1 - α)⁻¹ * u) 1

/-- The distortion of expected shortfall is concave. -/
theorem isConcaveDistortion_esDistortion {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    IsConcaveDistortion (esDistortion α) where
  concaveOn :=
    ((concaveOn_id (convex_Icc (0 : ℝ) 1)).smul (inv_nonneg.2 (sub_nonneg.2 hα.2.le))).inf
      (concaveOn_const 1 (convex_Icc 0 1))
  monotoneOn _ _ _ _ h :=
    min_le_min (mul_le_mul_of_nonneg_left h (inv_nonneg.2 (sub_nonneg.2 hα.2.le))) le_rfl
  map_zero := by rw [esDistortion, mul_zero, min_eq_left zero_le_one]
  map_one := by
    rw [esDistortion, mul_one,
      min_eq_right ((one_le_inv₀ (sub_pos.2 hα.2)).2 (sub_le_self 1 hα.1))]

section Quantile

variable [Fintype Ω] [MeasurableSingletonClass Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {α : ℝ}

/-- The mass of the outcomes before position `k`, the outcomes sorted by loss. -/
private noncomputable def massBelow (P : Measure Ω) (X : Ω → ℝ) (k : ℕ) : ℝ :=
  P.real (enumTail (sortEnum X) k : Set Ω)ᶜ

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
private lemma massBelow_zero : massBelow P X 0 = 0 := by
  rw [massBelow, enumTail_zero, Finset.coe_univ, compl_univ, measureReal_empty]

omit [MeasurableSingletonClass Ω] in
private lemma massBelow_card : massBelow P X (Fintype.card Ω) = 1 := by
  rw [massBelow, enumTail_card, Finset.coe_empty, compl_empty, probReal_univ]

omit [MeasurableSingletonClass Ω] in
private lemma massBelow_le_succ (k : ℕ) : massBelow P X k ≤ massBelow P X (k + 1) :=
  measureReal_mono (compl_subset_compl.2 (Finset.coe_subset.2 (enumTail_succ_subset _ k)))

/-- The distortion risk measure as a sum over the outcomes sorted by loss. -/
private lemma distortionRisk_eq_sum (g : ℝ → ℝ) :
    distortionRisk g P X = ∑ i : Fin (Fintype.card Ω),
      (g (1 - massBelow P X i) - g (1 - massBelow P X (i + 1))) * X (sortEnum X i) := by
  have h (k : ℕ) :
      distortedCapacity g P (enumTail (sortEnum X) k) = g (1 - massBelow P X k) := by
    rw [distortedCapacity, massBelow,
      probReal_compl_eq_one_sub (enumTail (sortEnum X) k).measurableSet, sub_sub_cancel]
  rw [distortionRisk, choquet, choquetAlong, ← Equiv.sum_comp (sortEnum X)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [greedyWeight, Equiv.symm_apply_apply, enumGain, h, h]

/-- On the levels between the mass before an outcome and the mass up to it, value-at-risk is the
loss of that outcome. -/
private lemma valueAtRisk_eq_sortEnum (i : Fin (Fintype.card Ω)) (hα : α ∈ Ioo (0 : ℝ) 1)
    (h1 : massBelow P X i < α) (h2 : α ≤ massBelow P X (i + 1)) :
    valueAtRisk X P α = X (sortEnum X i) := by
  unfold massBelow at h1 h2
  have hX : AEMeasurable X P := (measurable_of_finite X).aemeasurable
  refine le_antisymm
    ((valueAtRisk_le_iff hX hα).2 (h2.trans (measureReal_mono fun ω hω ↦ ?_)))
    (le_of_not_gt fun hlt ↦ h1.not_ge ?_)
  · have hi : (sortEnum X).symm ω ≤ i := by
      simp only [mem_compl_iff, Finset.mem_coe, enumTail, Finset.mem_filter, Finset.mem_univ,
        true_and, not_le] at hω
      exact Fin.le_iff_val_le_val.2 (by omega)
    have h := monotone_sortEnum X hi
    rwa [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at h
  · refine ((valueAtRisk_le_iff hX hα).1 le_rfl).trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [mem_compl_iff, Finset.mem_coe, enumTail, Finset.mem_filter, Finset.mem_univ,
      true_and, not_le]
    by_contra hk
    have hi : i ≤ (sortEnum X).symm ω := Fin.le_iff_val_le_val.2 (not_lt.1 hk)
    have h := monotone_sortEnum X hi
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at h
    exact (hlt.trans_le h).not_ge hω

/-- **Value-at-risk is a distortion risk measure**, on a finite probability space: the distortion
is the step `u ↦ 1{u > 1 − α}`. -/
theorem distortionRisk_varDistortion (hα : α ∈ Ioo (0 : ℝ) 1) :
    distortionRisk (varDistortion α) P X = valueAtRisk X P α := by
  have h (i : Fin (Fintype.card Ω)) :
      (varDistortion α (1 - massBelow P X i) - varDistortion α (1 - massBelow P X (i + 1)))
          * X (sortEnum X i)
        = (varDistortion α (1 - massBelow P X i) - varDistortion α (1 - massBelow P X (i + 1)))
          * valueAtRisk X P α := by
    have hv (k : ℕ) :
        varDistortion α (1 - massBelow P X k) = if massBelow P X k < α then 1 else 0 := by
      simp only [varDistortion, sub_lt_sub_iff_left]
    rw [hv, hv]
    by_cases h1 : massBelow P X i < α
    · by_cases h2 : massBelow P X (i + 1) < α
      · rw [if_pos h1, if_pos h2, sub_self, zero_mul, zero_mul]
      · rw [valueAtRisk_eq_sortEnum i hα h1 (not_lt.1 h2)]
    · have h2 : ¬ massBelow P X (i + 1) < α :=
        fun h ↦ h1 ((massBelow_le_succ (i : ℕ)).trans_lt h)
      rw [if_neg h1, if_neg h2, sub_self, zero_mul, zero_mul]
  rw [distortionRisk_eq_sum]
  simp only [h]
  rw [← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun k ↦ varDistortion α (1 - massBelow P X k)
      - varDistortion α (1 - massBelow P X (k + 1))),
    Finset.sum_range_sub' (fun k ↦ varDistortion α (1 - massBelow P X k)),
    massBelow_zero, massBelow_card, sub_zero, sub_self, varDistortion, varDistortion,
    if_pos (sub_lt_self 1 hα.1), if_neg (not_lt.2 (sub_nonneg.2 hα.2.le)), sub_zero, one_mul]

/-- **Expected shortfall is a distortion risk measure**, on a finite probability space: the
distortion is the concave `u ↦ min (u / (1 − α)) 1`. -/
theorem distortionRisk_esDistortion (hα : α ∈ Ioo (0 : ℝ) 1) :
    distortionRisk (esDistortion α) P X = expectedShortfall X P α := by
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k ↦ max α (massBelow P X k) := ⟨_, rfl⟩
  have hle (k : ℕ) : c k ≤ c (k + 1) := by
    simp only [hc]
    exact max_le_max le_rfl (massBelow_le_succ k)
  have hα0 (k : ℕ) : α ≤ c k := by
    simp only [hc]
    exact le_max_left _ _
  have h1 (k : ℕ) : c k ≤ 1 := by
    simp only [hc]
    exact max_le hα.2.le measureReal_le_one
  have hes (k : ℕ) : esDistortion α (1 - massBelow P X k) = (1 - α)⁻¹ * (1 - c k) := by
    simp only [hc, esDistortion]
    rcases le_total α (massBelow P X k) with h | h
    · rw [max_eq_right h, min_eq_left]
      rw [inv_mul_le_iff₀ h1α, mul_one]
      linarith
    · rw [max_eq_left h, inv_mul_cancel₀ h1α.ne', min_eq_right]
      rw [le_inv_mul_iff₀ h1α, mul_one]
      linarith
  have hpiece (i : Fin (Fintype.card Ω)) :
      ∫ u in c i..c (i + 1), valueAtRisk X P u = (c (i + 1) - c i) * X (sortEnum X i) := by
    have heq : EqOn (fun u ↦ valueAtRisk X P u) (fun _ ↦ X (sortEnum X i))
        (Ioo (c i) (c (i + 1))) := fun u hu ↦ by
      have hαu : α < u := (hα0 _).trans_lt hu.1
      refine valueAtRisk_eq_sortEnum i ⟨hα.1.trans hαu, hu.2.trans_le (h1 _)⟩ ?_ ?_
      · refine lt_of_le_of_lt ?_ hu.1
        simp only [hc]
        exact le_max_right _ _
      · have h2 := hu.2
        simp only [hc] at h2
        exact ((lt_max_iff.1 h2).resolve_left (not_lt.2 hαu.le)).le
    rw [intervalIntegral.integral_of_le (hle _), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const,
      Real.volume_real_Ioo_of_le (hle _), smul_eq_mul]
  have hint (k : ℕ) : IntervalIntegrable (fun u ↦ valueAtRisk X P u) volume (c k) (c (k + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hle k)).2
      ((integrableOn_valueAtRisk Integrable.of_finite).mono_set
        (Ioo_subset_Ioo (hα.1.le.trans (hα0 k)) (h1 (k + 1))))
  have h0 : c 0 = α := by
    simp only [hc, massBelow_zero]
    exact max_eq_left hα.1.le
  have hN : c (Fintype.card Ω) = 1 := by
    simp only [hc, massBelow_card]
    exact max_eq_right hα.2.le
  have hsum : ∑ k ∈ Finset.range (Fintype.card Ω), ∫ u in c k..c (k + 1), valueAtRisk X P u
      = ∫ u in α..1, valueAtRisk X P u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hint k, h0, hN]
  rw [expectedShortfall, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hα.2.le, ← hsum,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ u in c k..c (k + 1), valueAtRisk X P u),
    Finset.mul_sum, distortionRisk_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hes, hes, hpiece]
  ring

end Quantile

end MathFinLib
