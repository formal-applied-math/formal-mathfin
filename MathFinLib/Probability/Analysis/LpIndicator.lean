/-
Copyright (c) 2026 Raphael Coelho and Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu, axknxla
-/
module

public import MathFinLib.Probability.Analysis.LpMulIsometry
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Restricting squared energy to a measurable set

The time-indexed Itô isometries for the natural and supplied filtrations both use the
continuous linear map that multiplies an L² function by the indicator of a measurable set. The
functions may take values in a normed space; the matrix-valued isometry of
`Brownian/Ito/Filtered/MartingaleIsometry.lean` uses it for row vectors.

## Main definitions

* `indicatorLpTwoCLM` restricts an L² function to a measurable set by zero extension.

## Main results

* `coeFn_indicatorLpTwoCLM` identifies the pointwise restriction almost everywhere;
  `indicatorLpTwoCLM_eq_iff` states it as an equivalence.
* `indicatorLpTwoCLM_comp`: two restrictions compose to the restriction to the intersection.
* `inner_indicatorLpTwoCLM`: the inner product with a restricted function is the integral of the
  inner product over the set.
* `indicatorLpTwoCLM_norm_sq` expresses the squared norm of a real function as the integral of the
  square over that set.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII], §4.2

## Tags

indicator, L², continuous linear map, Itô isometry, MSC 46E30
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped InnerProductSpace

variable {α E : Type*} {m0 : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

section Normed

variable [NormedSpace ℝ E] {s s' : Set α}

/-- Multiplication by a set indicator as a contraction on L². -/
noncomputable def indicatorLpTwoCLM (hs : MeasurableSet s) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun f := ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        by_cases hxs : x ∈ s
        · simpa only [Pi.add_apply, Set.indicator_of_mem hxs] using hx
        · simp only [Pi.add_apply, Set.indicator_of_notMem hxs, add_zero]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        by_cases hxs : x ∈ s
        · simpa only [Pi.smul_apply, Set.indicator_of_mem hxs] using hx
        · simp only [Pi.smul_apply, Set.indicator_of_notMem hxs, smul_zero] } 1 fun f ↦ by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp] with x hx
    rw [LinearMap.coe_mk, AddHom.coe_mk, hx]
    exact norm_indicator_le_norm_self _ _

/-- The continuous restriction agrees almost everywhere with the pointwise indicator. -/
theorem coeFn_indicatorLpTwoCLM (hs : MeasurableSet s) (φ : Lp E 2 μ) :
    ⇑(indicatorLpTwoCLM hs φ) =ᵐ[μ] s.indicator ⇑φ :=
  ((Lp.memLp φ).indicator hs.nullMeasurableSet).coeFn_toLp

/-- Restricting to equal sets gives the same function. -/
theorem indicatorLpTwoCLM_congr (hs : MeasurableSet s) (hs' : MeasurableSet s') (h : s = s')
    (φ : Lp E 2 μ) : indicatorLpTwoCLM hs φ = indicatorLpTwoCLM hs' φ := by
  subst h; rfl

/-- `ψ` is the restriction of `φ` if and only if it equals `s.indicator φ` almost everywhere. -/
theorem indicatorLpTwoCLM_eq_iff (hs : MeasurableSet s) {φ ψ : Lp E 2 μ} :
    indicatorLpTwoCLM hs φ = ψ ↔ ψ =ᵐ[μ] s.indicator φ :=
  ⟨fun h ↦ h ▸ coeFn_indicatorLpTwoCLM hs φ,
    fun h ↦ Lp.ext ((coeFn_indicatorLpTwoCLM hs φ).trans h.symm)⟩

/-- Two restrictions compose to the restriction to the intersection. -/
theorem indicatorLpTwoCLM_comp (hs : MeasurableSet s) (hs' : MeasurableSet s') (φ : Lp E 2 μ) :
    indicatorLpTwoCLM hs (indicatorLpTwoCLM hs' φ) = indicatorLpTwoCLM (hs.inter hs') φ := by
  rw [indicatorLpTwoCLM_eq_iff]
  filter_upwards [coeFn_indicatorLpTwoCLM (hs.inter hs') φ, coeFn_indicatorLpTwoCLM hs' φ]
    with x h1 h2
  rw [h1, ← Set.indicator_indicator]
  by_cases hx : x ∈ s <;> simp [hx, h2]

/-- A function that vanishes outside `s` is its own restriction to `s`. -/
theorem indicatorLpTwoCLM_of_ae_eq_zero (hs : MeasurableSet s) {φ : Lp E 2 μ}
    (h : ∀ᵐ x ∂μ, x ∉ s → φ x = 0) : indicatorLpTwoCLM hs φ = φ := by
  rw [indicatorLpTwoCLM_eq_iff]
  filter_upwards [h] with x hx
  by_cases hxs : x ∈ s <;> simp [hxs, hx]

/-- The restrictions to two disjoint sets add up to the restriction to their union. -/
theorem indicatorLpTwoCLM_union (hs : MeasurableSet s) (hs' : MeasurableSet s')
    (h : Disjoint s s') (φ : Lp E 2 μ) :
    indicatorLpTwoCLM (hs.union hs') φ = indicatorLpTwoCLM hs φ + indicatorLpTwoCLM hs' φ := by
  rw [indicatorLpTwoCLM_eq_iff]
  filter_upwards [Lp.coeFn_add (indicatorLpTwoCLM hs φ) (indicatorLpTwoCLM hs' φ),
    coeFn_indicatorLpTwoCLM hs φ, coeFn_indicatorLpTwoCLM hs' φ] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Set.indicator_union_of_disjoint h]

/-- Restriction to a set does not increase the norm. -/
theorem norm_indicatorLpTwoCLM_le (hs : MeasurableSet s) (φ : Lp E 2 μ) :
    ‖indicatorLpTwoCLM hs φ‖ ≤ ‖φ‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_indicatorLpTwoCLM hs φ] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

/-- Restricting an `m`-measurable function to an `m`-measurable set keeps it `m`-measurable. -/
theorem aestronglyMeasurable_indicatorLpTwoCLM {α : Type*} {m m0 : MeasurableSpace α}
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hsm : MeasurableSet[m] s) {φ : Lp E 2 μ}
    (hφ : AEStronglyMeasurable[m] φ μ) : AEStronglyMeasurable[m] (indicatorLpTwoCLM hs φ) μ :=
  (show AEStronglyMeasurable[m] (s.indicator φ) μ from
    ⟨s.indicator (hφ.mk φ), hφ.stronglyMeasurable_mk.indicator hsm, by
      filter_upwards [hφ.ae_eq_mk] with x hx
      by_cases h : x ∈ s <;> simp [h, hx]⟩).congr (coeFn_indicatorLpTwoCLM hs φ).symm

end Normed

section Inner

variable [InnerProductSpace ℝ E] {s : Set α}

/-- The inner product with a restricted function is the integral of the inner product over the
set. -/
theorem inner_indicatorLpTwoCLM (hs : MeasurableSet s) (φ ψ : Lp E 2 μ) :
    ⟪indicatorLpTwoCLM hs φ, ψ⟫_ℝ = ∫ x in s, ⟪φ x, ψ x⟫_ℝ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorLpTwoCLM hs φ] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

/-- Restriction to a set is self-adjoint. -/
theorem inner_indicatorLpTwoCLM_comm (hs : MeasurableSet s) (φ ψ : Lp E 2 μ) :
    ⟪indicatorLpTwoCLM hs φ, ψ⟫_ℝ = ⟪φ, indicatorLpTwoCLM hs ψ⟫_ℝ := by
  rw [inner_indicatorLpTwoCLM, real_inner_comm, inner_indicatorLpTwoCLM]
  simp only [real_inner_comm]

end Inner

/-- The squared norm of a restricted function is the integral of its square over the set. -/
theorem indicatorLpTwoCLM_norm_sq {s : Set α} (hs : MeasurableSet s) (φ : Lp ℝ 2 μ) :
    ‖indicatorLpTwoCLM hs φ‖ ^ 2 = ∫ z in s, (φ z) ^ 2 ∂μ := by
  rw [MathFinLib.lp_two_norm_sq, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indicatorLpTwoCLM hs φ] with z hz
  rw [hz]
  by_cases hzm : z ∈ s
  · rw [Set.indicator_of_mem hzm, Set.indicator_of_mem hzm]
  · rw [Set.indicator_of_notMem hzm, Set.indicator_of_notMem hzm]; norm_num

end MathFinLib
