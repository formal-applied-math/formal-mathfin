/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
public import MathFinLib.Probability.Martingales.Semimartingale.Compensator
public import MathFinLib.Probability.Martingales.Semimartingale.Integral
public import MathFinLib.Probability.Martingales.Semimartingale.JumpSeries

/-!
# Special semimartingales

A semimartingale is **special** if it has a decomposition `X = X₀ + M + A` with a local martingale
`M` and a **predictable** process `A` of finite variation, both from `0`. This canonical
decomposition is unique up to indistinguishability. Under the usual conditions a semimartingale is
special exactly if its jumps are locally dominated, so in particular if it is locally bounded or has
bounded jumps.

The predictable part inherits bounds: its jumps satisfy every predictable bound which holds for the
jumps of `X`. Its total variation is locally bounded for every special semimartingale.

Every semimartingale, special or not, is the sum of a local martingale with small jumps and of a
process of finite variation: without its large jumps it is special, and the large jumps have finite
variation.

## Main definitions

* `IsCanonicalDecomposition`: the canonical decomposition.
* `IsSpecialSemimartingale`: special semimartingales.

## Main results

* `IsCanonicalDecomposition.ae_eq`: uniqueness.
* `IsSemimartingaleDecomposition.isCanonicalDecomposition`: the decomposition of a continuous
  semimartingale is canonical.
* `isSpecialSemimartingale_iff`: a semimartingale is special exactly if its jumps are locally
  dominated.
* `IsSemimartingale.isSpecialSemimartingale_of_abs_jump_le`,
  `IsSemimartingale.isSpecialSemimartingale_of_isLocallyBounded`: two sufficient conditions.
* `IsCanonicalDecomposition.ae_abs_jump_le_of_predictable`,
  `IsCanonicalDecomposition.ae_abs_jump_le`: a bound for the jumps of `X` is one for those of `A`.
* `IsCanonicalDecomposition.ae_continuous`: the parts of a continuous `X` are continuous.
* `IsCanonicalDecomposition.isLocallyBounded`: if `X` is locally bounded, so are `M` and `A`.
* `IsCanonicalDecomposition.integral`: the canonical decomposition of `∫ H dX`.
* `IsIntegrator.exists_decomposition_abs_jump_le`: a decomposition of any semimartingale in which
  the local martingale has jumps of size at most `β`, for any `β > 0`.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III
* [J. Jacod and A. Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003],
  chapter I

## Tags

special semimartingale, canonical decomposition, predictable compensator, bounded jumps, local
martingale, finite variation, MSC 60G48, MSC 60G07, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B M N X Y : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ}

/-- `X = X₀ + M + A` is the **canonical decomposition** of `X`: `M` is an adapted càdlàg local
martingale and `A` a predictable càdlàg process of finite variation, both from `0`. -/
structure IsCanonicalDecomposition (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X M A : ℝ≥0 → Ω → ℝ) : Prop where
  isLocalMartingale : IsLocalMartingale M 𝓕 P
  adapted : StronglyAdapted 𝓕 M
  cadlag : ∀ ω, IsCadlag (M · ω)
  zero : ∀ ω, M 0 ω = 0
  finiteVariation : IsCadlagFiniteVariation 𝓕 A
  predictable : IsStronglyPredictable 𝓕 A
  eq_add : ∀ t ω, X t ω = X 0 ω + M t ω + A t ω

/-- `X` is a **special semimartingale**: `X 0` is known at time `0`, and `X` has a canonical
decomposition. -/
def IsSpecialSemimartingale (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyMeasurable[𝓕 0] (X 0) ∧ ∃ M A, IsCanonicalDecomposition 𝓕 P X M A

/-- A special semimartingale is a semimartingale. -/
theorem IsSpecialSemimartingale.isSemimartingale (hX : IsSpecialSemimartingale 𝓕 P X) :
    IsSemimartingale 𝓕 P X := by
  obtain ⟨h0, M, A, h⟩ := hX
  exact ⟨h0, M, A, h.isLocalMartingale, h.adapted, h.cadlag, h.zero, h.finiteVariation, h.eq_add⟩

namespace IsCanonicalDecomposition

/-- The predictable part is the compensator of `X - X₀`. -/
theorem isCompensator (h : IsCanonicalDecomposition 𝓕 P X M A) :
    IsCompensator 𝓕 P (fun t ω ↦ X t ω - X 0 ω) A where
  finiteVariation := h.finiteVariation
  predictable := h.predictable
  isLocalMartingale := by
    convert h.isLocalMartingale using 1
    ext t ω
    simp only [Pi.sub_apply]
    linarith [h.eq_add t ω]

/-- **The canonical decomposition is unique** up to indistinguishability. -/
theorem ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P]
    (h : IsCanonicalDecomposition 𝓕 P X M A) (h' : IsCanonicalDecomposition 𝓕 P X N B) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω ∧ A t ω = B t ω := by
  filter_upwards [h.isCompensator.ae_eq h'.isCompensator] with ω h1 t
  exact ⟨by linarith [h1 t, h.eq_add t ω, h'.eq_add t ω], h1 t⟩

/-- The jumps of `X` are the sums of the jumps of the parts. -/
theorem sub_leftProcess (h : IsCanonicalDecomposition 𝓕 P X M A) (t : ℝ≥0) (ω : Ω) :
    X t ω - leftProcess X (t, ω) =
      M t ω - leftProcess M (t, ω) + (A t ω - leftProcess A (t, ω)) :=
  sub_leftProcess_of_eq_add h.eq_add h.cadlag h.finiteVariation.cadlag t ω

/-- The parts of a linear combination are the linear combinations of the parts. -/
theorem add_smul [IsFiniteMeasure P] (h : IsCanonicalDecomposition 𝓕 P X M A)
    (h' : IsCanonicalDecomposition 𝓕 P Y N B) (a : ℝ) :
    IsCanonicalDecomposition 𝓕 P (X + a • Y) (M + a • N) (A + a • B) where
  isLocalMartingale := isLocalMartingale_add h.isLocalMartingale
    (h'.isLocalMartingale.mul_of_measurable_bot (g := fun _ ↦ a) measurable_const)
  adapted := h.adapted.add fun t ↦ (h'.adapted t).const_smul a
  cadlag ω := (h.cadlag ω).add ((h'.cadlag ω).const_smul a)
  zero ω := by simp [h.zero, h'.zero]
  finiteVariation := h.finiteVariation.add (h'.finiteVariation.const_smul a)
  predictable := h.predictable.add (h'.predictable.const_smul a)
  eq_add t ω := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h.eq_add t ω, h'.eq_add t ω]
    ring

end IsCanonicalDecomposition

/-- **The decomposition of a continuous semimartingale is its canonical decomposition**: the
finite-variation part is continuous and adapted, hence predictable. So for a continuous `X` with a
decomposition `IsSemimartingaleDecomposition` the theorems on canonical decompositions apply. -/
theorem IsSemimartingaleDecomposition.isCanonicalDecomposition
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) : IsCanonicalDecomposition 𝓕 P X M A where
  isLocalMartingale := hX.localMartingale
  adapted := hX.adapted
  cadlag ω := (hX.continuous ω).isCadlag
  zero := hX.zero
  finiteVariation := hX.finiteVariation.toIsCadlagFiniteVariation
  predictable := StronglyAdapted.isStronglyPredictable_of_leftContinuous hX.finiteVariation.adapted
    fun ω _ ↦ (hX.finiteVariation.continuous ω).continuousWithinAt
  eq_add := hX.eq_add

/-- A linear combination of special semimartingales is a special semimartingale. -/
theorem IsSpecialSemimartingale.add_smul [IsFiniteMeasure P]
    (hX : IsSpecialSemimartingale 𝓕 P X) (hY : IsSpecialSemimartingale 𝓕 P Y) (a : ℝ) :
    IsSpecialSemimartingale 𝓕 P (X + a • Y) := by
  obtain ⟨h0, M, A, h⟩ := hX
  obtain ⟨h0', N, B, h'⟩ := hY
  exact ⟨h0.add (h0'.const_smul a), _, _, h.add_smul h' a⟩

section Usual

variable [IsFiniteMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- **A semimartingale is special exactly if its jumps are locally dominated**, under the usual
conditions. -/
theorem isSpecialSemimartingale_iff : IsSpecialSemimartingale 𝓕 P X ↔
    IsSemimartingale 𝓕 P X ∧ IsLocallyDominated 𝓕 P fun t ω ↦ X t ω - leftLim (X · ω) t := by
  constructor
  · rintro ⟨h0, M, A, h⟩
    have hX : IsSpecialSemimartingale 𝓕 P X := ⟨h0, M, A, h⟩
    refine ⟨hX.isSemimartingale, ?_⟩
    have h1 := (isLocallyDominated_iff_jump h.adapted h.cadlag).1
      (isLocallyDominated_of_isLocalMartingale h.isLocalMartingale)
    have h2 := (isLocallyDominated_iff_jump (P := P) h.finiteVariation.adapted
      h.finiteVariation.cadlag).1
      (h.finiteVariation.exists_isCompensator_iff.1 ⟨A, h.finiteVariation, h.predictable, by
        rw [sub_self]
        exact .of_prop ⟨martingale_zero _ _ _, fun _ ↦ IsCadlag.const⟩⟩)
    exact (h1.add h2).mono fun t ω ↦ (congrArg abs (h.sub_leftProcess t ω)).le
  · rintro ⟨⟨h0, M, A, hM, ha, hc, hM0, hA, h⟩, hd⟩
    -- the jumps of `A` are locally dominated
    have h1 := (isLocallyDominated_iff_jump ha hc).1 (isLocallyDominated_of_isLocalMartingale hM)
    have h2 : IsLocallyDominated 𝓕 P fun t ω ↦ A t ω - leftLim (A · ω) t :=
      (hd.add (h1.mono (Y := fun t ω ↦ -(M t ω - leftLim (M · ω) t)) fun t ω ↦
        (abs_neg _).le)).mono fun t ω ↦ by
          have := sub_leftProcess_of_eq_add h hc hA.cadlag t ω
          simp only [leftProcess] at this
          rw [Pi.add_apply, Pi.add_apply, this, add_neg_cancel_comm]
    obtain ⟨B, hB⟩ := hA.exists_isCompensator_iff.2
      ((isLocallyDominated_iff_jump hA.adapted hA.cadlag).2 h2)
    have hAB := hA.sub hB.finiteVariation
    exact ⟨h0, M + (A - B), B, isLocalMartingale_add hM hB.isLocalMartingale, ha.add hAB.adapted,
      fun ω ↦ (hc ω).add (hAB.cadlag ω), fun ω ↦ by simp [hM0, hA.zero,
        hB.finiteVariation.zero], hB.finiteVariation, hB.predictable, fun t ω ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [h t ω]
      ring⟩

/-- A semimartingale whose jumps are bounded by a constant is special. -/
theorem IsSemimartingale.isSpecialSemimartingale_of_abs_jump_le (hX : IsSemimartingale 𝓕 P X)
    {c : ℝ} (hc : ∀ᵐ ω ∂P, ∀ t, |X t ω - leftLim (X · ω) t| ≤ c) :
    IsSpecialSemimartingale 𝓕 P X := by
  have h : IsLocallyDominated 𝓕 P fun _ _ ↦ c := isLocallyDominated_iff.2
    ⟨_, isLocalizingSequence_const_top 𝓕 P, fun _ _ ↦
      ⟨fun _ ↦ |c|, integrable_const _, fun _ _ _ _ _ ↦ le_rfl⟩⟩
  exact isSpecialSemimartingale_iff.2 ⟨hX, h.mono_ae (hc.mono fun ω h t ↦
    (h t).trans (le_abs_self c))⟩

/-- A locally bounded semimartingale is special. -/
theorem IsSemimartingale.isSpecialSemimartingale_of_isLocallyBounded
    (hX : IsSemimartingale 𝓕 P X) (hb : IsLocallyBounded 𝓕 P (uncurry X)) :
    IsSpecialSemimartingale 𝓕 P X := by
  have h := hX.isIntegrator
  exact isSpecialSemimartingale_iff.2 ⟨hX, (isLocallyDominated_iff_jump h.adapted h.cadlag).1
    (IsLocallyBounded.isLocallyDominated h.adapted h.cadlag hb)⟩

namespace IsCanonicalDecomposition

/-- **The jumps of the predictable part**: an upper bound `K ≥ 0` for the jumps of `X` which is a
predictable process is one for the jumps of the predictable part `A`, for a finite measure and under
the usual conditions. The sign of `K` is a hypothesis of the proof given here. -/
theorem ae_jump_le_of_predictable (h : IsCanonicalDecomposition 𝓕 P X M A) {K : ℝ≥0 × Ω → ℝ}
    (hK : StronglyMeasurable[𝓕.predictable] K) (h0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ K (t, ω))
    (hc : ∀ᵐ ω ∂P, ∀ t, X t ω - leftLim (X · ω) t ≤ K (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t, A t ω - leftLim (A · ω) t ≤ K (t, ω) :=
  ae_jump_le_of_isLocalMartingale_add h.isLocalMartingale h.adapted h.cadlag h.finiteVariation
    h.predictable hK h0 (hc.mono fun ω h' t ↦ (h.sub_leftProcess t ω).symm.trans_le (h' t))

/-- **The size of the jumps of the predictable part**: if the jumps of `X` have absolute value at
most `K`, for a predictable process `K`, so have the jumps of the predictable part `A`. The measure
is finite and the filtration satisfies the usual conditions. -/
theorem ae_abs_jump_le_of_predictable (h : IsCanonicalDecomposition 𝓕 P X M A) {K : ℝ≥0 × Ω → ℝ}
    (hK : StronglyMeasurable[𝓕.predictable] K)
    (hc : ∀ᵐ ω ∂P, ∀ t, |X t ω - leftLim (X · ω) t| ≤ K (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t, |A t ω - leftLim (A · ω) t| ≤ K (t, ω) :=
  ae_abs_jump_le_of_isLocalMartingale_add h.isLocalMartingale h.adapted h.cadlag h.finiteVariation
    h.predictable hK (hc.mono fun ω h' t ↦
      (congrArg abs (h.sub_leftProcess t ω)).symm.trans_le (h' t))

/-- If the jumps of `X` lie in `[-c, c]`, so do the jumps of the predictable part `A` of its
canonical decomposition, for a finite measure and under the usual conditions. -/
theorem ae_abs_jump_le (h : IsCanonicalDecomposition 𝓕 P X M A) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |X t ω - leftLim (X · ω) t| ≤ c) :
    ∀ᵐ ω ∂P, ∀ t, |A t ω - leftLim (A · ω) t| ≤ c :=
  h.ae_abs_jump_le_of_predictable (K := fun _ ↦ c) stronglyMeasurable_const hc

/-- **The parts of a continuous semimartingale are continuous**, for a finite measure and under the
usual conditions. -/
theorem ae_continuous (h : IsCanonicalDecomposition 𝓕 P X M A)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∀ᵐ ω ∂P, Continuous (M · ω) ∧ Continuous (A · ω) := by
  have h1 : ∀ᵐ ω ∂P, ∀ t, X t ω - leftLim (X · ω) t = 0 := hc.mono fun ω h' t ↦ by
    rw [h'.continuousWithinAt.leftLim_eq, sub_self]
  filter_upwards [h1, h.ae_abs_jump_le (c := 0) (h1.mono fun ω h t ↦ by rw [h t, abs_zero])]
    with ω h2 h3
  have h4 (t : ℝ≥0) := abs_nonpos_iff.1 (h3 t)
  refine ⟨(continuous_iff_sub_leftLim_eq_zero (h.cadlag ω)).2 fun t ↦ ?_,
    (continuous_iff_sub_leftLim_eq_zero (h.finiteVariation.cadlag ω)).2 h4⟩
  have h5 := h.sub_leftProcess t ω
  simp only [leftProcess, h2, h4, add_zero] at h5
  exact h5.symm

/-- **The parts of a locally bounded semimartingale are locally bounded**, and so is the total
variation of the predictable part. The statements about the predictable part hold for every special
semimartingale. -/
theorem isLocallyBounded (h : IsCanonicalDecomposition 𝓕 P X M A)
    (hb : IsLocallyBounded 𝓕 P (uncurry X)) : IsLocallyBounded 𝓕 P (uncurry M) ∧
      IsLocallyBounded 𝓕 P (uncurry (variationProcess A 0)) ∧ IsLocallyBounded 𝓕 P (uncurry A) := by
  have hA := isLocallyBounded_of_isStronglyPredictable (P := P) h.predictable
    h.finiteVariation.cadlag
  refine ⟨?_, h.finiteVariation.isLocallyBounded_variationProcess h.predictable, hA⟩
  -- a bound of `X` on `(0, ρ]` is one for `X 0`, if `ρ > 0`
  have h0 : IsLocallyBounded 𝓕 P (uncurry fun _ : ℝ≥0 ↦ X 0) := by
    obtain ⟨ρ, c, hρ, hc⟩ := hb
    refine ⟨ρ, c, hρ, fun n ω t ht hle ↦ ?_⟩
    have h1 : Tendsto (X · ω) (𝓝[>] 0) (𝓝 (X 0 ω)) := by
      have h2 := ((h.cadlag ω).add (h.finiteVariation.cadlag ω)).isRightContinuous 0
      have h3 := h2.const_add (X 0 ω)
      simp only [Pi.add_apply, ← add_assoc, ← h.eq_add] at h3
      exact h3
    refine le_of_tendsto h1.abs ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs hst
    have h4 : (s : WithTop ℝ≥0) ≤ t := WithTop.coe_le_coe.2 (le_of_lt hst)
    exact hc n ω s hs (h4.trans hle)
  convert (hb.add (h0.const_mul (-1))).add (hA.const_mul (-1)) using 1
  ext ⟨t, ω⟩
  simp only [Pi.add_apply, Pi.smul_apply, uncurry_apply_pair, smul_eq_mul]
  linarith [h.eq_add t ω]

/-- A special semimartingale is locally bounded if and only if its martingale part is. -/
theorem isLocallyBounded_iff (h : IsCanonicalDecomposition 𝓕 P X M A)
    (h0 : StronglyMeasurable[𝓕 0] (X 0)) :
    IsLocallyBounded 𝓕 P (uncurry X) ↔ IsLocallyBounded 𝓕 P (uncurry M) := by
  refine ⟨fun hb ↦ (h.isLocallyBounded hb).1, fun hb ↦ ?_⟩
  have h1 : IsLocallyBounded 𝓕 P (uncurry fun _ : ℝ≥0 ↦ X 0) :=
    (isLocallyBounded_leftProcess (P := P) (Z := fun _ : ℝ≥0 ↦ X 0)
      (fun t ↦ h0.mono (𝓕.mono zero_le)) fun ω ↦ IsCadlag.const).congr_ae
        (.of_forall fun ω t ↦ continuous_const.continuousWithinAt.leftLim_eq)
  convert (h1.add hb).add (isLocallyBounded_of_isStronglyPredictable (P := P) h.predictable
    h.finiteVariation.cadlag) using 1
  ext ⟨t, ω⟩
  exact h.eq_add t ω

omit [𝓕.IsRightContinuous] in
/-- **The canonical decomposition of an integral**: for a locally bounded predictable `H` the parts
of `∫ H dX` are `∫ H dM` and `∫ H dA`. -/
theorem integral {I J K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (h : IsCanonicalDecomposition 𝓕 P X M A) (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P M J) (hK : IsIntegralOperator 𝓕 P A K)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∃ N B, IsCanonicalDecomposition 𝓕 P (I H) N B ∧
      ∀ᵐ ω ∂P, ∀ t, N t ω = J H t ω ∧ B t ω = K H t ω := by
  have hA := h.finiteVariation
  have hB := hA.isCadlagFiniteVariation_stieltjesOperator (P := P) hH hb
  have hBe := hA.stieltjesOperator_ae_eq (P := P) hb
  have hIa := hI.adapted H hH hb
  have hIc := hI.cadlag H hH hb
  set B := hA.stieltjesOperator H with hBdef
  have hNe : ∀ᵐ ω ∂P, ∀ t, J H t ω = I H t ω - I H 0 ω - B t ω := by
    filter_upwards [hI.ae_eq_add_integral hJ hA h.eq_add hH hb, hBe, hI.zero_ae_eq hH hb]
      with ω h1 h2 h3 t
    rw [h1 t, h2 t, h3]
    ring
  have hBp : IsStronglyPredictable 𝓕 B :=
    hA.isStronglyPredictable_stieltjesOperator (P := P) h.predictable hH hb
  have hNa : StronglyAdapted 𝓕 fun t ω ↦ I H t ω - I H 0 ω - B t ω := fun t ↦
    ((hIa t).sub ((hIa 0).mono (𝓕.mono zero_le))).sub (hB.adapted t)
  have hNc (ω : Ω) : IsCadlag fun t ↦ I H t ω - I H 0 ω - B t ω :=
    ((hIc ω).sub IsCadlag.const).sub (hB.cadlag ω)
  refine ⟨fun t ω ↦ I H t ω - I H 0 ω - B t ω, B, ⟨isLocalMartingale_congr_ae
    (hJ.isLocalMartingale h.isLocalMartingale hH hb) hNa hNc hNe, hNa, hNc, fun ω ↦ ?_, hB, hBp,
    fun t ω ↦ by ring⟩, ?_⟩
  · simp only [hB.zero, sub_self]
  · filter_upwards [hNe, hBe, hK.ae_eq_stieltjes hA hH hb] with ω h1 h2 h3 t
    exact ⟨(h1 t).symm, (h2 t).trans (h3 t).symm⟩

end IsCanonicalDecomposition

omit [𝓕.IsRightContinuous] in
/-- The integral of a locally bounded predictable process against a special semimartingale is a
special semimartingale. -/
theorem IsSpecialSemimartingale.integral {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hX : IsSpecialSemimartingale 𝓕 P X) (hI : IsIntegralOperator 𝓕 P X I)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    IsSpecialSemimartingale 𝓕 P (I H) := by
  obtain ⟨-, M, A, h⟩ := hX
  obtain ⟨J, hJ⟩ := (isIntegrator_of_isLocalMartingale h.isLocalMartingale h.adapted
    h.cadlag).exists_isIntegralOperator
  obtain ⟨K, hK⟩ := (h.finiteVariation.isIntegrator (P := P)).exists_isIntegralOperator
  obtain ⟨N, B, h1, -⟩ := h.integral hI hJ hK hH hb
  exact ⟨hI.adapted H hH hb 0, N, B, h1⟩

end Usual

/-! ### Decompositions with small jumps -/

/-- **A decomposition with small jumps.** For a finite measure and the usual conditions, an
integrator is `X = X₀ + M + A` with a càdlàg local martingale `M` from `0` whose jumps are at most
`β` in absolute value, for any given `β > 0`, and a process `A` of finite variation. -/
theorem IsIntegrator.exists_decomposition_abs_jump_le [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ} (hX : IsIntegrator 𝓕 P X) {β : ℝ} (hβ : 0 < β) :
    ∃ M A : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P ∧ StronglyAdapted 𝓕 M ∧
      (∀ ω, IsCadlag (M · ω)) ∧ (∀ ω, M 0 ω = 0) ∧ IsCadlagFiniteVariation 𝓕 A ∧
      (∀ t ω, X t ω = X 0 ω + M t ω + A t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, |M t ω - leftProcess M (t, ω)| ≤ β := by
  classical
  let g (x : ℝ) : ℝ := if β / 2 < |x| then x else 0
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_id
      measurable_const
  have hg : g =O[𝓝 0] fun y ↦ y ^ 2 := by
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    have h0 : |(0 : ℝ)| < β / 2 := abs_zero.trans_lt (half_pos hβ)
    filter_upwards [(continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds h0)] with x hx
    exact (ite_eq_right (not_lt.2 (le_of_lt hx))).symm
  obtain ⟨I, hI⟩ := hX.exists_isIntegralOperator
  obtain ⟨B, hB, hBs⟩ := exists_isCadlagFiniteVariation_jumpSum hI hX.adapted hX.cadlag hgm hg
  have hY : IsSemimartingale 𝓕 P (X - B) := by
    have h := hX.add hB.neg.isIntegrator
    rw [← sub_eq_add_neg] at h
    exact h.isSemimartingale
  have hYj : ∀ᵐ ω ∂P, ∀ t, |(X - B) t ω - Function.leftLim ((X - B) · ω) t| ≤ β / 2 := by
    filter_upwards [hBs] with ω hω t
    rcases eq_or_ne t 0 with rfl | ht
    · have h := leftProcess_zero (X - B) ω
      change |(X - B) 0 ω - leftProcess (X - B) (0, ω)| ≤ β / 2
      rw [h, sub_self, abs_zero]
      exact (half_pos hβ).le
    · have h1 : B t ω - leftProcess B (t, ω) = g (X t ω - leftProcess X (t, ω)) :=
        sub_leftLim_of_hasSum (b := (B · ω)) (w := fun s ↦ g (X s ω - leftProcess X (s, ω)))
          (fun s ↦ by rw [hB.zero, sub_zero]; exact hω s) (pos_iff_ne_zero.2 ht)
      change |(X - B) t ω - leftProcess (X - B) (t, ω)| ≤ β / 2
      rw [leftProcess_sub hX.cadlag hB.cadlag, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
        sub_sub_sub_comm, h1]
      simp only [g]
      split_ifs with h
      · rw [sub_self, abs_zero]
        exact (half_pos hβ).le
      · rw [sub_zero]
        exact not_lt.1 h
  obtain ⟨-, M, A, h⟩ := hY.isSpecialSemimartingale_of_abs_jump_le hYj
  have hAj := h.ae_abs_jump_le hYj
  refine ⟨M, A + B, h.isLocalMartingale, h.adapted, h.cadlag, h.zero, h.finiteVariation.add hB,
    fun t ω ↦ ?_, ?_⟩
  · have := h.eq_add t ω
    simp only [Pi.sub_apply, hB.zero, sub_zero, Pi.add_apply] at this ⊢
    linarith
  · filter_upwards [hYj, hAj] with ω h1 h2 t
    have h3 := sub_leftProcess_of_eq_add h.eq_add h.cadlag h.finiteVariation.cadlag t ω
    have h4 := abs_sub ((X - B) t ω - leftProcess (X - B) (t, ω)) (A t ω - leftProcess A (t, ω))
    rw [h3, add_sub_cancel_right, ← h3] at h4
    exact h4.trans ((add_le_add (h1 t) (h2 t)).trans_eq (add_halves β))

end MathFinLib
