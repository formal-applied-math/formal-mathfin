/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Gaussian.NormalQuantile
public import MathFin.Probability.Gaussian.NormalTail
public import MathFin.Risk.Choquet
public import MathFin.Risk.Coherent
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Convex.Deriv

/-!
# Distortion risk measures and the Wang transform on a finite space

A **distortion risk measure** reweights the loss distribution by a **distortion function**
`g : [0, 1] → [0, 1]`, increasing with `g 0 = 0` and `g 1 = 1`. On a finite probability space
`(Ω, P)` it is the Choquet integral of the capacity `B ↦ g (P B)`:

  `ρ_g(X) = ∫ X d(g ∘ P) = ∑ₖ X x₍ₖ₎ (g (P A_k) − g (P A_{k+1}))`,

summed over the outcomes sorted by loss, `A_k` the outcomes from the `k`-th on
(`distortionRisk`, via `choquet` of `Risk/Choquet.lean`). Value-at-risk and expected shortfall are
the distortions `g = 1_{u > 1-α}` and `g(u) = min (u / α, 1)`.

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

## Main results

* `isSubmodular_distortedCapacity`: `g ∘ P` is submodular for a concave distortion `g`.
* `isCoherentRiskMeasure_distortionRisk`: a concave distortion gives a coherent risk measure.
* `isConcaveDistortion_wangTransform`: the Wang transform is a concave distortion for `λ ≥ 0`.
* `isCoherentRiskMeasure_distortionRisk_wangTransform`: the Wang risk measure is coherent.

## References

* [S. S. Wang, *A class of distortion operators for pricing financial and insurance
  risks*][Wang2000]
* [D. Denneberg, *Non-additive measure and integral*][Denneberg1994], Ch. 6

## Tags

distortion risk measure, Wang transform, Choquet integral, concave distortion, coherent risk
measure, subadditivity, MSC 91G70, MSC 28A25, JEL G22, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- A **concave distortion function**: an increasing concave `g` on `[0, 1]` with `g 0 = 0` and
`g 1 = 1`. -/
structure IsConcaveDistortion (g : ℝ → ℝ) : Prop where
  concaveOn : ConcaveOn ℝ (Icc 0 1) g
  monotoneOn : MonotoneOn g (Icc 0 1)
  map_zero : g 0 = 0
  map_one : g 1 = 1

/-- Concavity gives `g u + g l ≤ g a + g b` whenever `l ≤ a, b ≤ u` and `a + b = u + l`:
the supermodularity of a concave function of a modular one. -/
lemma ConcaveOn.add_le_add_of_add_eq {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) {l a b u : ℝ}
    (hl : 0 ≤ l) (hu : u ≤ 1) (hla : l ≤ a) (hau : a ≤ u) (hlb : l ≤ b) (hbu : b ≤ u)
    (hab : a + b = u + l) : g u + g l ≤ g a + g b := by
  rcases (hla.trans hau).eq_or_lt with h | h
  · have ha : a = l := le_antisymm (by rw [h]; exact hau) hla
    have hb : b = l := le_antisymm (by rw [h]; exact hbu) hlb
    have hgu : g u = g l := by rw [h]
    rw [ha, hb]
    linarith
  · have hul : u - l ≠ 0 := (sub_pos.2 h).ne'
    obtain ⟨t, ht⟩ : ∃ t, t = (a - l) / (u - l) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (sub_nonneg.2 hla) (sub_pos.2 h).le
    have ht1 : t ≤ 1 := by rw [ht]; exact (div_le_one (sub_pos.2 h)).2 (by linarith)
    have htl : t * (u - l) = a - l := by rw [ht]; field_simp
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hl.trans h.le, hu⟩
    have hl' : l ∈ Icc (0 : ℝ) 1 := ⟨hl, h.le.trans hu⟩
    have ha' : a = t * u + (1 - t) * l := by nlinarith [htl]
    have hb' : b = (1 - t) * u + t * l := by linarith
    have h1 := hg.2 hu' hl' ht0 (sub_nonneg.2 ht1) (by ring : t + (1 - t) = 1)
    have h2 := hg.2 hu' hl' (sub_nonneg.2 ht1) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at h1 h2
    rw [← ha'] at h1
    rw [← hb'] at h2
    nlinarith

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
  exact hg.concaveOn.add_le_add_of_add_eq measureReal_nonneg measureReal_le_one
    (measureReal_mono Set.inter_subset_left) (measureReal_mono Set.subset_union_left)
    (measureReal_mono Set.inter_subset_right) (measureReal_mono Set.subset_union_right)
    (by linarith)

variable [Fintype Ω]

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

/-- The normal quantile function is continuous on `(0, 1)`. -/
lemma continuousAt_PhiInv {u : ℝ} (hu : u ∈ Ioo 0 1) : ContinuousAt PhiInv u := by
  have himg : PhiInv '' Ioo 0 1 = univ :=
    eq_univ_of_forall fun x ↦ ⟨Phi x, Phi_mem_Ioo x, PhiInv_Phi x⟩
  exact strictMonoOn_PhiInv.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hu.1 hu.2)
    (by rw [himg]; exact univ_mem)

/-- The normal quantile function is differentiable on `(0, 1)`, with derivative `1 / φ (Φ⁻¹ u)`. -/
lemma hasDerivAt_PhiInv {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt PhiInv (gaussianPDFReal 0 1 (PhiInv u))⁻¹ u :=
  HasDerivAt.of_local_left_inverse (continuousAt_PhiInv hu) (hasDerivAt_Phi (PhiInv u))
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    (by filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy; exact Phi_PhiInv hy)

/-- Shifting the standard normal density by `λ` multiplies it by `exp (−λ x − λ² / 2)`. -/
lemma gaussianPDFReal_zero_one_add (x lam : ℝ) :
    gaussianPDFReal 0 1 (x + lam) =
      Real.exp (-(lam * x) - lam ^ 2 / 2) * gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [show -(x + lam) ^ 2 / 2 = (-(lam * x) - lam ^ 2 / 2) + -x ^ 2 / 2 by ring, Real.exp_add]
  ring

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

end MathFin
