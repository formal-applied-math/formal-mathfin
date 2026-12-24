/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.SeparatedLimits
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Probability.Kernel.WithDensity

/-!
# Laws with a prescribed mean and a bounded density

Let `T : 𝒴 → E` be a map into a finite-dimensional space and `ν` a finite measure on `𝒴`. Which
points `z` are the mean of `T` under a law that has a bounded density with respect to `ν`, and can
the density be chosen measurably in `z`? This file has the two answers that calibration to a
conditional mean needs, and the facts of convex geometry behind them.

* **Compact sets.** Let `N` be a compact set in the interior of the convex hull of the support of
  the law of `T`. Then every `z ∈ N` is the mean of `T` under a law `k z · ν` whose density `k z` is
  jointly measurable, bounded by a constant `1 / η`, and zero where `T` is large. The point is
  uniformity: `η` depends on `N` only, and the density can be made to vanish outside any given set
  `Y'` that misses less than `η` of the mass of `ν`. This turns bounds on a set of large measure
  into bounds everywhere: if a function of `y` is bounded on `Y'`, and nothing is known about it
  elsewhere, one integrates against `k z · ν` and does not see the complement.
* **Near the mean.** Let `ρ` be a probability measure and `T` bounded, and let no non-zero affine
  function vanish along `T`. Then every `z` near `∫ T dρ` is the mean of `T` under a law whose
  density with respect to `ρ` is between `1 - δ` and `1 + δ`.

In the other direction, the mean of `T` under a law with a positive density is in the interior of
the convex hull of the support, unless the law of `T` is carried by a hyperplane.

*Proofs.* For a compact set, finitely many points `e₁, …, eₘ` of the support have `N` in the
interior of their convex hull, and `N` stays in the convex hull if each of them is moved by at most
a small `δ`. So one may replace `eᵢ` by the average of `T` over `Dᵢ ∩ Y'`, where `Dᵢ` is the set on
which `T` is at most `δ` away from `eᵢ`. The mass of `Dᵢ` is positive because `eᵢ` is in the
support. The weights that write `z` as a convex combination can be taken affine on each of the
finitely many simplices of Carathéodory's theorem, hence measurable in `z`. Near the mean the
density is `1 + ψ (z - ∫ T dρ)`, where `ψ` is a bounded function of mean zero, with values in the
dual space, that satisfies `∫ ψ(z) T dρ = z`. Such a `ψ` exists if `T` is integrable only: with
`w = 1 / (1 + ‖T‖)` and `c` the mean of `T` for the weight `w`, it is the inverse of the form
`φ ↦ ∫ w φ(T - c) T dρ`, applied to the bounded function `w (T - c)`. The form is injective
because no non-zero affine function vanishes along `T`.

## Main results

* `exists_finset_subset_interior_convexHull`: a compact set in the interior of a convex hull is in
  the interior of the convex hull of finitely many of the points.
* `mem_convexHull_of_dist_le`: stability of the convex hull under a perturbation of the vertices.
* `exists_measurable_weights`: measurable convex weights for the points of a polytope.
* `exists_bounded_density`: the density for a compact set of means.
* `exists_bounded_dual_functions`: the function `ψ`, for an integrable `T`.
* `exists_kernel_integral_eq`: the kernel near the mean of `T`.
* `exists_forall_apply_le_of_notMem_interior`: a functional that supports a convex set at a point
  that is not interior, also if the set has empty interior.
* `mem_interior_convexHull_support_of_integral_smul_eq_zero`,
  `integral_mem_interior_convexHull_support`: weighted means and means are interior to the convex
  hull of the support.
* `mem_interior_of_mem_vertical`, `Convex.chord_mem`: interior points and chords of a convex set in
  the plane.
* `StrictConvexOn.encard_setOf_eq_affine_le_two`, `ConvexOn.chord_le_of_notMem_Ioo`,
  `StrictConvexOn.lt_chord`: a convex function of one variable and its chords.
* `IsClosed.exists_gap`: the gap of a closed set of real numbers around a point.

* [Z. Liu, *Integrable potentials for joint SPX and VIX calibration*][Liu2026SpxVix], proof
  of Theorem 3.1, preprint

## Tags

barycentre, convex hull, Carathéodory's theorem, measurable selection, Markov kernel, bounded
density, covariance form, supporting hyperplane, MSC 60E05, MSC 28B20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Module
open scoped ENNReal

namespace MathFinLib

/-! ### Polytopes and measurable weights -/

section ConvexHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact subset of the interior of a convex hull is in the interior of the convex hull of
finitely many of the points. -/
theorem exists_finset_subset_interior_convexHull [FiniteDimensional ℝ E] {s N : Set E}
    (hN : IsCompact N) (h : N ⊆ interior (convexHull ℝ s)) :
    ∃ F : Finset E, ↑F ⊆ s ∧ N ⊆ interior (convexHull ℝ (F : Set E)) := by
  classical
  have hcover : N ⊆ ⋃ F : {F : Finset E // ↑F ⊆ s}, interior (convexHull ℝ (F.1 : Set E)) := by
    intro z hz
    -- a simplex around `z`; its vertices are convex combinations of finitely many points of `s`
    obtain ⟨b, hzb, hb⟩ :=
      exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.1 (h hz))
    have hv : ∀ i, ∃ F : Finset E, ↑F ⊆ s ∧ b i ∈ convexHull ℝ (F : Set E) := fun i ↦ by
      have := hb (subset_convexHull ℝ _ (mem_range_self i))
      rw [convexHull_eq_union_convexHull_finite_subsets] at this
      simpa using this
    choose F hFs hF using hv
    refine mem_iUnion.2 ⟨⟨Finset.univ.biUnion F, by simpa using hFs⟩, ?_⟩
    refine interior_mono (convexHull_min ?_ (convex_convexHull ℝ _)) hzb
    rintro _ ⟨i, rfl⟩
    exact convexHull_mono (by simpa using subset_iUnion (fun i ↦ (F i : Set E)) i) (hF i)
  have : Nonempty {F : Finset E // ↑F ⊆ s} := ⟨⟨∅, by simp⟩⟩
  obtain ⟨F, hF⟩ := hN.elim_directed_cover _ (fun _ ↦ isOpen_interior) hcover fun F G ↦
    ⟨⟨F.1 ∪ G.1, by simp [F.2, G.2]⟩, interior_mono (convexHull_mono (by simp)),
      interior_mono (convexHull_mono (by simp))⟩
  exact ⟨F.1, F.2, hF⟩

/-- **Stability of a polytope.** If the ball of radius `δ` around `z` is in the convex hull of `F`
and every point of `F` is moved by at most `δ`, then `z` is in the convex hull of the new points. -/
theorem mem_convexHull_of_dist_le {F : Finset E} {a : E → E} {δ : ℝ} {z : E}
    (hz : Metric.closedBall z δ ⊆ convexHull ℝ (F : Set E)) (ha : ∀ e ∈ F, dist (a e) e ≤ δ)
    (hδ : 0 ≤ δ) : z ∈ convexHull ℝ (a '' F) := by
  by_contra hcon
  obtain ⟨φ, c, hφ, hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((F.finite_toSet.image a).isClosed_convexHull ℝ) hcon
  -- `φ ≤ c + δ ‖φ‖` on the old points, so on the ball
  have h1 : ∀ w ∈ Metric.closedBall z δ, φ w < c + ‖φ‖ * δ := fun w hw ↦ by
    have hsub : convexHull ℝ (F : Set E) ⊆ {w | φ w < c + ‖φ‖ * δ} := by
      refine convexHull_min (fun e he ↦ ?_) (convex_halfSpace_lt φ.isLinear _)
      have h2 := hφ (a e) (subset_convexHull ℝ _ (mem_image_of_mem a he))
      have h3 : φ (e - a e) ≤ ‖φ‖ * δ := (le_abs_self _).trans ((φ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm, dist_comm]; exact ha e he)
          (norm_nonneg _)))
      rw [map_sub] at h3
      simp only [mem_ofPred_eq]
      linarith
    exact hsub (hz hw)
  have h2 : ∀ u : E, ‖u‖ ≤ δ → φ u < ‖φ‖ * δ - (φ z - c) := fun u hu ↦ by
    have := h1 (z + u) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
    rw [map_add] at this
    linarith
  rcases hδ.eq_or_lt with rfl | hδ
  · have := h2 0 (by simp)
    simp only [map_zero, mul_zero] at this
    linarith
  have h3 : ‖φ‖ ≤ (‖φ‖ * δ - (φ z - c)) / δ := by
    refine φ.opNorm_le_of_unit_norm (div_nonneg ?_ hδ.le) fun u hu ↦ ?_
    · simpa using (h2 0 (by simpa using hδ.le)).le
    · rw [le_div_iff₀ hδ, Real.norm_eq_abs, ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ]
      have hu' : ‖δ • u‖ ≤ δ := by rw [norm_smul, hu, Real.norm_of_nonneg hδ.le, mul_one]
      have h4 := h2 (δ • u) hu'
      have h5 := h2 (-(δ • u)) (by rwa [norm_neg])
      rw [map_neg] at h5
      rw [map_smul, smul_eq_mul] at h4 h5
      exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [le_div_iff₀ hδ] at h3
  linarith

/-- **Measurable convex weights in a simplex.** The barycentric coordinates are affine, so they are
measurable functions of the point. -/
theorem exists_measurable_weights_of_affineIndependent [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {t : Finset E} (ht : AffineIndependent ℝ ((↑) : t → E)) :
    ∃ w : E → E → ℝ, (∀ e, Measurable fun z ↦ w z e) ∧ ∀ z ∈ convexHull ℝ (t : Set E),
      (∀ e, 0 ≤ w z e) ∧ (∀ e ∉ t, w z e = 0) ∧ ∑ e ∈ t, w z e = 1 ∧ ∑ e ∈ t, w z e • e = z := by
  classical
  -- weights `c` go to `(∑ c e • e, ∑ c e)`; this is injective and has a linear left inverse
  let Φ : (t → ℝ) →ₗ[ℝ] E × ℝ :=
    (∑ e : t, (LinearMap.proj e).smulRight (e : E)).prod (∑ e : t, LinearMap.proj e)
  have hΦ : ∀ c, Φ c = (∑ e : t, c e • (e : E), ∑ e : t, c e) := fun c ↦ by simp [Φ]
  have hinj : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc ↦ by
    rw [hΦ, Prod.mk_eq_zero] at hc
    exact funext fun e ↦ (affineIndependent_iff.1 ht) Finset.univ c hc.2 hc.1 e (Finset.mem_univ e)
  obtain ⟨G, hG⟩ := Φ.exists_leftInverse_of_injective hinj
  let w : E → E → ℝ := fun z e ↦ if h : e ∈ t then G (z, 1) ⟨e, h⟩ else 0
  have hout : ∀ z, ∀ e ∉ t, w z e = 0 := fun z e he ↦ dite_eq_right he
  refine ⟨w, fun e ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases h : e ∈ t
    · simp only [w, h, dite_true]
      have hc : Continuous G := G.continuous_of_finiteDimensional
      exact ((continuous_apply _).comp (hc.comp (by fun_prop))).measurable
    · simp only [hout _ e h, measurable_const]
  obtain ⟨c, hc0, hc1, hcz⟩ := Finset.mem_convexHull'.1 hz
  have hw : ∀ e ∈ t, w z e = c e := fun e he ↦ by
    have h1 : Φ (fun e ↦ c e) = (z, 1) := by
      rw [hΦ, Finset.sum_coe_sort t c, Finset.sum_coe_sort t fun e ↦ c e • e, hc1, hcz]
    simp only [w, he, dite_true]
    rw [← h1]
    exact congr($hG (fun e ↦ c e) ⟨e, he⟩)
  refine ⟨fun e ↦ ?_, hout z, ?_, ?_⟩
  · by_cases he : e ∈ t
    · rw [hw e he]; exact hc0 e he
    · rw [hout z e he]
  · rw [Finset.sum_congr rfl hw, hc1]
  · rw [Finset.sum_congr rfl fun e he ↦ by rw [hw e he], hcz]

/-- **Measurable convex weights.** The points of a polytope can be written as convex combinations of
the vertices with weights that are measurable functions of the point. -/
theorem exists_measurable_weights [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : Finset E) :
    ∃ w : E → E → ℝ, (∀ e, Measurable fun z ↦ w z e) ∧ ∀ z ∈ convexHull ℝ (F : Set E),
      (∀ e, 0 ≤ w z e) ∧ ∑ e ∈ F, w z e = 1 ∧ ∑ e ∈ F, w z e • e = z := by
  classical
  -- glue the weights of the simplices, one simplex after the other
  have key : ∀ 𝒯 : Finset (Finset E),
      (∀ t ∈ 𝒯, t ⊆ F ∧ AffineIndependent ℝ ((↑) : t → E)) →
      ∃ w : E → E → ℝ, (∀ e, Measurable fun z ↦ w z e) ∧
        ∀ z, (∃ t ∈ 𝒯, z ∈ convexHull ℝ (t : Set E)) →
          (∀ e, 0 ≤ w z e) ∧ ∑ e ∈ F, w z e = 1 ∧ ∑ e ∈ F, w z e • e = z := by
    intro 𝒯
    induction 𝒯 using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, fun _ ↦ measurable_const, by simp⟩
    | insert t 𝒯 _ ih =>
      intro h
      obtain ⟨w, hwm, hw⟩ := ih fun t' ht' ↦ h t' (Finset.mem_insert_of_mem ht')
      obtain ⟨htF, hti⟩ := h t (Finset.mem_insert_self _ _)
      obtain ⟨w', hwm', hw'⟩ := exists_measurable_weights_of_affineIndependent hti
      have hmeas : MeasurableSet (convexHull ℝ (t : Set E)) :=
        (t.finite_toSet.isClosed_convexHull ℝ).measurableSet
      refine ⟨fun z e ↦ if z ∈ convexHull ℝ (t : Set E) then w' z e else w z e,
        fun e ↦ (hwm' e).ite hmeas (hwm e), fun z hz ↦ ?_⟩
      by_cases hzt : z ∈ convexHull ℝ (t : Set E)
      · obtain ⟨h0, hout, h1, h2⟩ := hw' z hzt
        simp only [hzt, ite_true]
        refine ⟨h0, ?_, ?_⟩
        · rw [← h1]
          exact (Finset.sum_subset htF fun e _ he ↦ hout e he).symm
        · conv_rhs => rw [← h2]
          exact (Finset.sum_subset htF fun e _ he ↦ by rw [hout e he, zero_smul]).symm
      · simp only [hzt, ite_false]
        obtain ⟨t', ht', hzt'⟩ := hz
        rcases Finset.mem_insert.1 ht' with rfl | ht'
        · exact absurd hzt' hzt
        · exact hw z ⟨t', ht', hzt'⟩
  obtain ⟨w, hwm, hw⟩ := key (F.powerset.filter fun t ↦ AffineIndependent ℝ ((↑) : t → E))
    fun t ht ↦ by simpa using ht
  refine ⟨w, hwm, fun z hz ↦ hw z ?_⟩
  rw [convexHull_eq_union] at hz
  simp only [mem_iUnion, Finset.coe_subset, exists_prop] at hz
  obtain ⟨t, htF, hti, hzt⟩ := hz
  exact ⟨t, by simp [htF, hti], hzt⟩

end ConvexHull

/-! ### Bounded densities for a compact set of means -/

section Density

variable {𝒴 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] {ν : Measure 𝒴} {T : 𝒴 → E}

/-- Integration against a mixture of normalised indicators is a combination of averages. -/
theorem integral_sum_indicator_smul {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Finset ι} {A : ι → Set 𝒴} (hA : ∀ i ∈ s, MeasurableSet (A i)) (c : ι → ℝ) {g : 𝒴 → G}
    (hg : ∀ i ∈ s, IntegrableOn g (A i) ν) :
    Integrable (fun y ↦ (∑ i ∈ s, c i * (ν.real (A i))⁻¹ * (A i).indicator 1 y) • g y) ν ∧
      ∫ y, (∑ i ∈ s, c i * (ν.real (A i))⁻¹ * (A i).indicator 1 y) • g y ∂ν
        = ∑ i ∈ s, c i • ⨍ y in A i, g y ∂ν := by
  have hform : (fun y ↦ (∑ i ∈ s, c i * (ν.real (A i))⁻¹ * (A i).indicator 1 y) • g y) =
      fun y ↦ ∑ i ∈ s, (c i * (ν.real (A i))⁻¹) • (A i).indicator g y := by
    funext y
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hy : y ∈ A i <;> simp [hy]
  have hterm : ∀ i ∈ s, Integrable (fun y ↦
      (c i * (ν.real (A i))⁻¹) • (A i).indicator g y) ν := fun i hi ↦
    ((integrable_indicator_iff (hA i hi)).2 (hg i hi)).smul _
  rw [hform]
  refine ⟨integrable_finsetSum _ hterm, ?_⟩
  rw [integral_finsetSum _ hterm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul, integral_indicator (hA i hi), setAverage_eq, mul_smul]

/-- **Densities from averages.** Let `N` be in the convex hull of the averages of `T` over finitely
many sets `A e` of mass at least `η`. Then every `z ∈ N` is the mean of `T` under a law with a
density `k z ≤ 1 / η` that is carried by these sets, and `k` is jointly measurable. -/
theorem exists_density_of_subset_convexHull_average {F : Finset E} {A : E → Set 𝒴} {η : ℝ}
    {N : Set E}
    (hη : 0 < η) (hA : ∀ e ∈ F, MeasurableSet (A e)) (hfin : ∀ e ∈ F, ν (A e) ≠ ∞)
    (hmass : ∀ e ∈ F, η ≤ ν.real (A e)) (hint : ∀ e ∈ F, IntegrableOn T (A e) ν)
    (hNm : MeasurableSet N) (hN : N ⊆ convexHull ℝ ((fun e ↦ ⨍ y in A e, T y ∂ν) '' F)) :
    ∃ k : E → 𝒴 → ℝ, Measurable (Function.uncurry k) ∧ (∀ z y, 0 ≤ k z y ∧ k z y ≤ η⁻¹) ∧
      (∀ z y, (∀ e ∈ F, y ∉ A e) → k z y = 0) ∧
      ∀ z ∈ N, ∫ y, k z y ∂ν = 1 ∧ Integrable (fun y ↦ k z y • T y) ν ∧
        ∫ y, k z y • T y ∂ν = z := by
  classical
  set a : E → E := fun e ↦ ⨍ y in A e, T y ∂ν with ha
  obtain ⟨w, hwm, hw⟩ := exists_measurable_weights (F.image a)
  rw [Finset.coe_image] at hw
  -- for every vertex of the polytope one of the sets with this average
  have hi : ∀ q ∈ F.image a, ∃ e ∈ F, a e = q := fun q hq ↦ Finset.mem_image.1 hq
  choose! i hiF hia using hi
  let k : E → 𝒴 → ℝ := fun z y ↦ if z ∈ N then
    ∑ q ∈ F.image a, w z q * (ν.real (A (i q)))⁻¹ * (A (i q)).indicator 1 y else 0
  have hk : ∀ z ∈ N, ∀ y, k z y =
      ∑ q ∈ F.image a, w z q * (ν.real (A (i q)))⁻¹ * (A (i q)).indicator 1 y :=
    fun z hz y ↦ ite_eq_left hz
  have hk0 : ∀ z ∉ N, ∀ y, k z y = 0 := fun z hz y ↦ ite_eq_right hz
  refine ⟨k, ?_, fun z y ↦ ?_, fun z y hy ↦ ?_, fun z hz ↦ ?_⟩
  · refine Measurable.ite (measurable_fst hNm) (Finset.measurable_sum _ fun q hq ↦ ?_)
      measurable_const
    exact (((hwm q).comp measurable_fst).mul_const _).mul
      ((measurable_one.indicator (hA _ (hiF q hq))).comp measurable_snd)
  · by_cases hz : z ∈ N
    · obtain ⟨h0, h1, -⟩ := hw z (hN hz)
      have hterm : ∀ q ∈ F.image a, 0 ≤ (A (i q)).indicator (1 : 𝒴 → ℝ) y ∧
          (A (i q)).indicator (1 : 𝒴 → ℝ) y ≤ 1 := fun q _ ↦
        ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) y, indicator_le_self' (fun _ _ ↦ zero_le_one) y⟩
      rw [hk z hz]
      refine ⟨Finset.sum_nonneg fun q hq ↦ mul_nonneg (mul_nonneg (h0 q)
        (inv_nonneg.2 measureReal_nonneg)) (hterm q hq).1, ?_⟩
      calc _ ≤ ∑ q ∈ F.image a, w z q * η⁻¹ := Finset.sum_le_sum fun q hq ↦ by
            rw [← mul_one (w z q * η⁻¹)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hη (hmass _ (hiF q hq))) (h0 q))
              (hterm q hq).2 (hterm q hq).1 (mul_nonneg (h0 q) (inv_nonneg.2 hη.le))
        _ = η⁻¹ := by rw [← Finset.sum_mul, h1, one_mul]
    · rw [hk0 z hz]
      exact ⟨le_rfl, inv_nonneg.2 hη.le⟩
  · by_cases hz : z ∈ N
    · rw [hk z hz]
      exact Finset.sum_eq_zero fun q hq ↦ by
        rw [indicator_of_notMem (hy _ (hiF q hq)), mul_zero]
    · exact hk0 z hz y
  · obtain ⟨-, h1, h2⟩ := hw z (hN hz)
    have hAi : ∀ q ∈ F.image a, MeasurableSet (A (i q)) := fun q hq ↦ hA _ (hiF q hq)
    obtain ⟨-, e1⟩ := integral_sum_indicator_smul hAi (w z) (g := fun _ ↦ (1 : ℝ))
      fun q hq ↦ integrableOn_const (hfin _ (hiF q hq))
    obtain ⟨hi2, e2⟩ := integral_sum_indicator_smul hAi (w z) fun q hq ↦ hint _ (hiF q hq)
    simp only [← hk z hz] at e1 e2 hi2
    refine ⟨?_, hi2, ?_⟩
    · simp only [smul_eq_mul, mul_one] at e1
      rw [e1]
      conv_rhs => rw [← h1]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : ν (A (i q)) ≠ 0 := fun h0 ↦ by
        have := hmass _ (hiF q hq)
        rw [measureReal_def, h0] at this
        exact absurd this (by simpa using hη)
      rw [setAverage_const hne (hfin _ (hiF q hq)), mul_one]
    · rw [e2]
      conv_rhs => rw [← h2]
      exact Finset.sum_congr rfl fun q hq ↦ congr(w z q • $(hia q hq))

/-- **Kernels with bounded density.** Let `T` be measurable, `ν` a finite measure, and `N` a compact
set in the interior of the convex hull of the support of the image measure `ν.map T`. There are
`η > 0` and `r` such that for every measurable `Y'` with `ν Y'ᶜ < η` there is a jointly measurable
density `k` with `0 ≤ k ≤ 1 / η` that is zero at `y` if `y ∉ Y'` or `‖T y‖ > r`, and for every
`z ∈ N` the measure `k z · ν` is a probability under which `T` has the mean `z`. -/
theorem exists_bounded_density [IsFiniteMeasure ν] (hT : Measurable T) {N : Set E}
    (hN : IsCompact N) (h : N ⊆ interior (convexHull ℝ (ν.map T).support)) :
    ∃ η : ℝ, 0 < η ∧ ∃ r : ℝ, ∀ Y' : Set 𝒴, MeasurableSet Y' → ν Y'ᶜ < ENNReal.ofReal η →
      ∃ k : E → 𝒴 → ℝ, Measurable (Function.uncurry k) ∧ (∀ z y, 0 ≤ k z y ∧ k z y ≤ η⁻¹) ∧
        (∀ z, ∀ y ∉ Y', k z y = 0) ∧ (∀ z y, r < ‖T y‖ → k z y = 0) ∧
        ∀ z ∈ N, ∫ y, k z y ∂ν = 1 ∧ Integrable (fun y ↦ k z y • T y) ν ∧
          ∫ y, k z y • T y ∂ν = z := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  -- finitely many points of the support, with room, and the sets on which `T` is close to them
  obtain ⟨F, hFs, hNF⟩ := exists_finset_subset_interior_convexHull hN h
  obtain ⟨δ, hδ, hδF⟩ := hN.exists_cthickening_subset_open isOpen_interior hNF
  let D (e : E) : Set 𝒴 := T ⁻¹' Metric.closedBall e δ
  have hDm (e : E) : MeasurableSet (D e) := hT measurableSet_closedBall
  have hDpos : ∀ e ∈ F, 0 < ν (D e) := fun e he ↦ by
    rw [← Measure.map_apply hT measurableSet_closedBall]
    exact (Measure.mem_support_iff_forall e).1 (hFs he) _ (Metric.closedBall_mem_nhds e hδ)
  -- half of the smallest mass
  obtain ⟨η, hη, hηD⟩ : ∃ η : ℝ, 0 < η ∧ ∀ e ∈ F, ENNReal.ofReal (2 * η) < ν (D e) := by
    have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (2 * η)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ ↦ ENNReal.ofReal (2 * η) :=
        ENNReal.continuous_ofReal.comp (continuous_const_mul 2)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((Finset.eventually_all F).2 fun e he ↦ hlim.eventually_lt_const (hDpos e he))).exists
  refine ⟨η, hη, ∑ e ∈ F, ‖e‖ + δ, fun Y' hY' hYη ↦ ?_⟩
  have hm : ∀ e ∈ F, MeasurableSet (D e ∩ Y') := fun e he ↦ (hDm e).inter hY'
  have hfin : ∀ e ∈ F, ν (D e ∩ Y') ≠ ∞ := fun e _ ↦ measure_ne_top ν _
  have hmass : ∀ e ∈ F, η ≤ ν.real (D e ∩ Y') := fun e he ↦ by
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (hfin e he)]
    have h1 : ENNReal.ofReal η + ENNReal.ofReal η ≤ ν (D e ∩ Y') + ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hη.le hη.le, ← two_mul]
      calc _ ≤ ν (D e) := (hηD e he).le
        _ ≤ ν (D e ∩ Y') + ν (D e \ Y') := measure_le_inter_add_sdiff _ _ _
        _ ≤ _ := by
          gcongr
          exact (measure_mono fun y (hy : y ∈ D e \ Y') ↦ hy.2).trans hYη.le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hnorm {e : E} {y : 𝒴} (hy : y ∈ D e) : ‖T y‖ ≤ ‖e‖ + δ := by
    have h1 : ‖T y - e‖ ≤ δ := by simpa [D, dist_eq_norm] using hy
    linarith [norm_le_norm_add_norm_sub' (T y) e]
  have hint : ∀ e ∈ F, IntegrableOn T (D e ∩ Y') ν := fun e he ↦
    Measure.integrableOn_of_bounded (M := ‖e‖ + δ) (hfin e he) hT.aestronglyMeasurable
      (ae_restrict_of_forall_mem (hm e he) fun y hy ↦ hnorm hy.1)
  have havg : ∀ e ∈ F, dist (⨍ y in D e ∩ Y', T y ∂ν) e ≤ δ := fun e he ↦
    (convex_closedBall e δ).set_average_mem Metric.isClosed_closedBall
      (fun h0 ↦ by
        have := hmass e he
        rw [measureReal_def, h0] at this
        exact absurd this (by simpa using hη))
      (hfin e he) (ae_restrict_of_forall_mem (hm e he) fun y hy ↦ hy.1) (hint e he)
  obtain ⟨k, hkm, hkb, hk0, hk⟩ := exists_density_of_subset_convexHull_average (F := F)
    (A := fun e ↦ D e ∩ Y') hη hm hfin hmass hint hN.measurableSet
    fun z hz ↦ mem_convexHull_of_dist_le ((Metric.closedBall_subset_cthickening hz δ).trans
      (hδF.trans interior_subset)) havg hδ.le
  refine ⟨k, hkm, hkb, fun z y hy ↦ hk0 z y fun e _ hye ↦ hy hye.2,
    fun z y hy ↦ hk0 z y fun e he hye ↦ hy.not_ge ((hnorm hye.1).trans ?_), hk⟩
  gcongr
  exact Finset.single_le_sum (f := fun e : E ↦ ‖e‖) (fun _ _ ↦ norm_nonneg _) he

end Density

/-! ### Densities close to one for means near the mean of `T` -/

section NearMean

variable {𝒴 E : Type*} [MeasurableSpace 𝒴] {ρ : Measure 𝒴} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {T : 𝒴 → E}

/-- **Dual functions.** Let `T` be integrable for a finite measure `ρ`, with values in a
finite-dimensional space `E`, and suppose that no non-zero affine function vanishes almost
everywhere along `T`. Then there is a bounded measurable function `ψ` with values in the dual space
such that `ψ(z)` has integral zero and `ψ(z) T` has integral `z`, for every `z` in `E`. Liu (2026)
uses such functions of the two payoffs of SPX and VIX in the proof of Theorem 3.1. -/
theorem exists_bounded_dual_functions [IsFiniteMeasure ρ] (hT : Integrable T ρ)
    (hnd : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ρ, A (T y) = 0) → A = 0) :
    ∃ (ψ : 𝒴 → E →L[ℝ] ℝ) (K : ℝ), Measurable ψ ∧ (∀ y, ‖ψ y‖ ≤ K) ∧
      ∀ z, ∫ y, ψ y z ∂ρ = 0 ∧ ∫ y, ψ y z • T y ∂ρ = z := by
  have hρ : NeZero ρ := ⟨fun h ↦ one_ne_zero (α := ℝ)
    congr($(hnd (AffineMap.const ℝ E 1) (by simp [h])) 0)⟩
  -- `U` is `T` minus its mean `m`, both with the weight `w`, which makes `U` bounded
  obtain ⟨T', hT'm, hT'⟩ := hT.1.aemeasurable
  have hT'i : Integrable T' ρ := hT.congr hT'
  let w : 𝒴 → ℝ := fun y ↦ (1 + ‖T' y‖)⁻¹
  have hwm : Measurable w := (hT'm.norm.const_add 1).inv
  have hw0 (y : 𝒴) : 0 < w y := by positivity
  have hw1 (y : 𝒴) : w y ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hwT (y : 𝒴) : w y * ‖T' y‖ ≤ 1 := by
    rw [inv_mul_le_one₀ (by positivity)]
    simp
  have hwi : Integrable w ρ := .of_bound hwm.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hw0 y).le]; exact hw1 y)
  have hwpos : 0 < ∫ y, w y ∂ρ := by
    refine (integral_pos_iff_support_of_nonneg (fun y ↦ (hw0 y).le) hwi).2 ?_
    rw [Function.support_eq_univ fun y ↦ (hw0 y).ne']
    exact NeZero.pos _
  set m : E := (∫ y, w y ∂ρ)⁻¹ • ∫ y, w y • T' y ∂ρ with hm
  let U : 𝒴 → E := fun y ↦ w y • (T' y - m)
  have hUm : Measurable U := hwm.smul (hT'm.sub_const m)
  have hUb (y : 𝒴) : ‖U y‖ ≤ 1 + ‖m‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hw0 y).le]
    calc w y * ‖T' y - m‖ ≤ w y * (‖T' y‖ + ‖m‖) := 
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw0 y).le
      _ ≤ 1 + 1 * ‖m‖ := by rw [mul_add]; gcongr; exacts [hwT y, hw1 y]
      _ = 1 + ‖m‖ := by rw [one_mul]
  have hUi : Integrable U ρ := .of_bound hUm.aestronglyMeasurable _ (ae_of_all _ hUb)
  have hU₀ : ∫ y, U y ∂ρ = 0 := by
    have hwT' : Integrable (fun y ↦ w y • T' y) ρ := hT'i.bdd_smul 1 hwm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hw0 y).le]; exact hw1 y)
    simp only [U, smul_sub]
    rw [integral_sub hwT' (hwi.smul_const m), integral_smul_const, hm, smul_inv_smul₀ hwpos.ne',
      sub_self]
  have hφ (φ : E →L[ℝ] ℝ) : Integrable (fun y ↦ φ (U y)) ρ := φ.integrable_comp hUi
  have hφ₀ (φ : E →L[ℝ] ℝ) : ∫ y, φ (U y) ∂ρ = 0 := by
    rw [φ.integral_comp_comm hUi, hU₀, map_zero]
  have hi (φ : E →L[ℝ] ℝ) : Integrable (fun y ↦ φ (U y) • T y) ρ :=
    hT.bdd_smul (‖φ‖ * (1 + ‖m‖)) (hφ φ).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (φ.le_opNorm _).trans (by gcongr; exact hUb y))
  -- the covariance form as a map from the dual space; it is injective
  let Γ : (E →L[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := fun φ ↦ ∫ y, φ (U y) • T y ∂ρ
      map_add' := fun φ φ' ↦ by
        simp only [add_apply, add_smul]
        exact integral_add (hi φ) (hi φ')
      map_smul' := fun c φ ↦ by
        simp only [smul_apply, smul_assoc, RingHom.id_apply]
        exact integral_smul c _ }
  have hΓ : Function.Injective Γ := by
    refine (injective_iff_map_eq_zero Γ).2 fun φ h ↦ ?_
    have hsq : (fun y ↦ φ (φ (U y) • T y)) =ᵐ[ρ]
        fun y ↦ w y * (φ (T' y) - φ m) ^ 2 + φ m * φ (U y) := by
      filter_upwards [hT'] with y hy
      simp only [hy, U, map_smul, map_sub, smul_eq_mul]
      ring
    have hsqi : Integrable (fun y ↦ w y * (φ (T' y) - φ m) ^ 2) ρ := by
      refine (((φ.integrable_comp (hi φ)).congr hsq).sub ((hφ φ).const_mul (φ m))).congr
        (ae_of_all _ fun y ↦ ?_)
      simp
    have h₀ : ∫ y, w y * (φ (T' y) - φ m) ^ 2 ∂ρ = 0 := by
      have h₁ := φ.integral_comp_comm (hi φ)
      rw [integral_congr_ae hsq, integral_add hsqi ((hφ φ).const_mul _), integral_const_mul,
        hφ₀, mul_zero, add_zero] at h₁
      rw [h₁]
      exact (congrArg φ h).trans (map_zero φ)
    have hz : ∀ᵐ y ∂ρ, φ (T y) - φ m = 0 := by
      filter_upwards [hT', (integral_eq_zero_iff_of_nonneg
        (fun y ↦ mul_nonneg (hw0 y).le (sq_nonneg _)) hsqi).1 h₀] with y h₁ h₂
      rw [h₁]
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h₂).resolve_left (hw0 y).ne')
    have hA := hnd (φ.toLinearMap.toAffineMap - AffineMap.const ℝ E (φ m)) hz
    ext x
    have h₁ : φ x - φ m = 0 := congr($hA x)
    have h₂ : φ 0 - φ m = 0 := congr($hA 0)
    rw [map_zero] at h₂
    rw [zero_apply]
    linarith
  have hdim : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  let e := (LinearEquiv.ofInjectiveOfFinrankEq Γ hΓ hdim).symm.toContinuousLinearEquiv
  have he (z : E) : ∫ y, e z (U y) • T y ∂ρ = z :=
    (LinearEquiv.ofInjectiveOfFinrankEq Γ hΓ hdim).apply_symm_apply z
  let F : E →L[ℝ] E →L[ℝ] ℝ := (e : E →L[ℝ] E →L[ℝ] ℝ).flip
  refine ⟨fun y ↦ F (U y), ‖F‖ * (1 + ‖m‖), F.continuous.measurable.comp hUm,
    fun y ↦ (F.le_opNorm _).trans (by gcongr; exact hUb y), fun z ↦ ⟨hφ₀ (e z), he z⟩⟩

/-- **A kernel with prescribed mean and a density near `1`.** Let `T` be bounded almost everywhere,
with values in a finite-dimensional space, and suppose that no non-zero affine function vanishes
almost everywhere along `T`. Then for every `δ > 0` there is a Markov kernel whose laws have a
density between `1 - δ` and `1 + δ` relative to `ρ`, and `T` has the mean `z` under the law at `z`
if `z` is close enough to the mean of `T` under `ρ`. -/
theorem exists_kernel_integral_eq [IsProbabilityMeasure ρ] (hT : AEStronglyMeasurable T ρ)
    (hb : ∃ K, ∀ᵐ y ∂ρ, ‖T y‖ ≤ K)
    (hnd : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ρ, A (T y) = 0) → A = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : Kernel E 𝒴) (r : ℝ), 0 < r ∧ IsMarkovKernel L ∧
      (∀ z, ENNReal.ofReal (1 - δ) • ρ ≤ L z ∧ L z ≤ ENNReal.ofReal (1 + δ) • ρ) ∧
      ∀ z, dist z (∫ y, T y ∂ρ) ≤ r → ∫ y, T y ∂L z = z := by
  obtain ⟨C, hC⟩ := hb
  have hTi : Integrable T ρ := .of_bound hT C hC
  obtain ⟨ψ, K, hψm, hψK, hψ⟩ := exists_bounded_dual_functions hTi hnd
  set m : E := ∫ y, T y ∂ρ
  -- the density is `1 + ψ y (u z)` with `u z = z - m` near `m`; it is `1` elsewhere
  set r : ℝ := min δ 1 / (|K| + 1)
  have hr : 0 < r := by positivity
  let u : E → E := fun z ↦ if dist z m ≤ r then z - m else 0
  have hum : Measurable u :=
    .ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hur (z : E) : ‖u z‖ ≤ r := by
    by_cases hz : dist z m ≤ r
    · simp only [u, hz, ite_true, ← dist_eq_norm]
    · simpa only [u, hz, ite_false, norm_zero] using hr.le
  have hb (z : E) (y : 𝒴) : |ψ y (u z)| ≤ min δ 1 := by
    refine ((ψ y).le_opNorm _).trans ?_
    have h₁ : ‖ψ y‖ ≤ |K| + 1 := (hψK y).trans ((le_abs_self K).trans (by simp))
    calc ‖ψ y‖ * ‖u z‖ ≤ (|K| + 1) * r := by gcongr; exact hur z
      _ = min δ 1 := by simp only [r]; field_simp
  let f : E → 𝒴 → ℝ≥0∞ := fun z y ↦ ENNReal.ofReal (1 + ψ y (u z))
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.add (Continuous.measurable2 (c := fun (φ : E →L[ℝ] ℝ) (x : E) ↦ φ x)
      isBoundedBilinearMap_apply.continuous (hψm.comp measurable_snd)
      (hum.comp measurable_fst))).ennreal_ofReal
  have h₀ (z : E) (y : 𝒴) : 0 ≤ 1 + ψ y (u z) := by
    linarith [neg_le_of_abs_le ((hb z y).trans (min_le_right _ _))]
  have hψi (z : E) : Integrable (fun y ↦ ψ y (u z)) ρ :=
    .of_bound (hψm.apply_continuousLinearMap _).aestronglyMeasurable _ (ae_of_all _ (hb z))
  have hL (z : E) : (Kernel.const E ρ).withDensity f z = ρ.withDensity (f z) := by
    rw [Kernel.withDensity_apply _ hf, Kernel.const_apply]
  refine ⟨(Kernel.const E ρ).withDensity f, r, hr, ⟨fun z ↦ ⟨?_⟩⟩, fun z ↦ ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
  · have h₁ : ∫ y, (1 + ψ y (u z)) ∂ρ = 1 := by
      rw [integral_add (integrable_const 1) (hψi z), (hψ _).1]
      simp
    rw [hL, withDensity_apply _ .univ, Measure.restrict_univ, ← ENNReal.ofReal_one, ← h₁]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrable_const 1).add (hψi z))
      (ae_of_all _ (h₀ z))).symm
  · rw [hL, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun y ↦ ENNReal.ofReal_le_ofReal ?_)
    linarith [neg_le_of_abs_le ((hb z y).trans (min_le_left _ _))]
  · rw [hL, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun y ↦ ENNReal.ofReal_le_ofReal ?_)
    linarith [le_of_abs_le ((hb z y).trans (min_le_left _ _))]
  · have hi : Integrable (fun y ↦ ψ y (u z) • T y) ρ :=
      hTi.bdd_smul (min δ 1) (hψi z).aestronglyMeasurable (ae_of_all _ (hb z))
    rw [hL, integral_withDensity_eq_integral_toReal_smul hf.of_uncurry_left
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [f, ENNReal.toReal_ofReal (h₀ z _), add_smul, one_smul]
    rw [integral_add hTi hi, (hψ _).2]
    simp only [u, hz, ite_true]
    exact add_sub_cancel _ _

end NearMean

/-! ### Convex sets and barycentres -/

section Convexity

variable {𝒴 E : Type*} [MeasurableSpace 𝒴] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Supporting functional.** A point that is not interior to a convex set lies on one side of it.
The convex set may have empty interior. -/
theorem exists_forall_apply_le_of_notMem_interior {s : Set E} (hs : Convex ℝ s) {x : E}
    (hne : s.Nonempty) (hx : x ∉ interior s) : ∃ e : E →L[ℝ] ℝ, e ≠ 0 ∧ ∀ w ∈ s, e x ≤ e w := by
  by_cases hi : (interior s).Nonempty
  · obtain ⟨f, hf0, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point hs hx hi
    exact ⟨-f, neg_ne_zero.2 hf0, fun w hw ↦ by simpa using hf w hw⟩
  -- the set lies in a hyperplane
  obtain ⟨A, hA0, hA⟩ := exists_affineMap_eq_zero_of_affineSpan_ne_top (s := s) fun h ↦
    hi (hs.interior_nonempty_iff_affineSpan_eq_top.2 h)
  have hdec (w : E) : A w = A.linear w + A 0 := congr($(A.decomp) w)
  obtain ⟨z, hz⟩ := hne
  have hl0 : A.linear.toContinuousLinearMap ≠ 0 := fun h ↦ hA0 <| by
    have h0 (w : E) : A.linear w = 0 := congr($h w)
    ext w
    rw [hdec, h0, zero_add, ← zero_add (A 0), ← h0 z, ← hdec, hA z hz]
    rfl
  rcases le_total (A x) 0 with h | h
  · refine ⟨A.linear.toContinuousLinearMap, hl0, fun w hw ↦ ?_⟩
    change A.linear x ≤ A.linear w
    linarith [hdec x, hdec w, hA w hw]
  · refine ⟨-A.linear.toContinuousLinearMap, neg_ne_zero.2 hl0, fun w hw ↦ ?_⟩
    change -A.linear x ≤ -A.linear w
    linarith [hdec x, hdec w, hA w hw]

/-- A convex set in the plane with points on both sides of a vertical line contains in its interior
what lies strictly between two of its points on the line. -/
theorem mem_interior_of_mem_vertical {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) {x a b c : ℝ}
    {l r : ℝ × ℝ} (hl : l ∈ s) (hlx : l.1 < x) (hr : r ∈ s) (hxr : x < r.1) (ha : (x, a) ∈ s)
    (hc : (x, c) ∈ s) (hab : a < b) (hbc : b < c) : (x, b) ∈ interior s := by
  by_contra h
  obtain ⟨e, he0, he⟩ := exists_forall_apply_le_of_notMem_interior hs ⟨l, hl⟩ h
  have hdec (z : ℝ × ℝ) : e z = z.1 * e (1, 0) + z.2 * e (0, 1) := by
    conv_lhs => rw [show z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul]
  have h1 := he _ ha
  have h2 := he _ hc
  have h3 := he _ hl
  have h4 := he _ hr
  rw [hdec, hdec (x, a)] at h1
  rw [hdec, hdec (x, c)] at h2
  rw [hdec, hdec l] at h3
  rw [hdec, hdec r] at h4
  -- the functional is constant on the vertical line, and then on the plane
  have hq : e (0, 1) = 0 := by
    apply le_antisymm <;> by_contra! hq <;> nlinarith
  rw [hq] at h3 h4
  have hp : e (1, 0) = 0 := by
    apply le_antisymm <;> by_contra! hp <;> nlinarith
  exact he0 (ContinuousLinearMap.ext fun z ↦ by simp [hdec z, hp, hq])

variable [MeasurableSpace E] [BorelSpace E]

/-- **Weighted barycentres are interior.** If the mean of `T - m` with an almost everywhere positive
weight `k` is zero, then `m` lies in the interior of the convex hull of the support of the law of
`T`, unless this law is carried by a hyperplane. -/
theorem mem_interior_convexHull_support_of_integral_smul_eq_zero {ρ : Measure 𝒴} {T : 𝒴 → E}
    (hT : AEMeasurable T ρ) (hnd : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ρ, A (T y) = 0) → A = 0) {k : 𝒴 → ℝ}
    (hk : ∀ᵐ y ∂ρ, 0 < k y) {m : E} (hi : Integrable (fun y ↦ k y • (T y - m)) ρ)
    (h0 : ∫ y, k y • (T y - m) ∂ρ = 0) :
    m ∈ interior (convexHull ℝ (ρ.map T).support) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  by_contra hm
  obtain ⟨e, he0, he⟩ := exists_forall_apply_le_of_notMem_interior (convex_convexHull ℝ _)
    (((affine_ae_eq_zero_iff_interior_convexHull_support_map hT).1 hnd).mono interior_subset) hm
  have hs : ∀ᵐ y ∂ρ, T y ∈ (ρ.map T).support := ae_of_ae_map hT Measure.support_mem_ae
  have h1 : ∫ y, k y * (e (T y) - e m) ∂ρ = 0 := by
    have h := e.integral_comp_comm hi
    simpa [h0] using h
  have h2 : 0 ≤ᵐ[ρ] fun y ↦ k y * (e (T y) - e m) := by
    filter_upwards [hs, hk] with y hy hky
    exact mul_nonneg hky.le (sub_nonneg.2 (he _ (subset_convexHull ℝ _ hy)))
  have h3 : Integrable (fun y ↦ k y * (e (T y) - e m)) ρ := by
    simpa using e.integrable_comp hi
  have h4 := hnd (e.toLinearMap.toAffineMap - AffineMap.const ℝ E (e m)) (by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h2 h3).1 h1, hk] with y hy hky
    simpa [hky.ne'] using hy)
  refine he0 (ContinuousLinearMap.ext fun z ↦ ?_)
  have h5 : e z - e m = 0 := congr($h4 z)
  have h6 : e 0 - e m = 0 := congr($h4 0)
  rw [map_zero] at h6
  simpa using (sub_eq_zero.1 h5).trans (sub_eq_zero.1 h6).symm

/-- **Barycentres are interior**: the mean of `T` lies in the interior of the convex hull of the
support of its law, unless the law is carried by a hyperplane. -/
theorem integral_mem_interior_convexHull_support {ρ : Measure 𝒴} [IsProbabilityMeasure ρ]
    {T : 𝒴 → E} (hTi : Integrable T ρ)
    (hnd : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ρ, A (T y) = 0) → A = 0) :
    ∫ y, T y ∂ρ ∈ interior (convexHull ℝ (ρ.map T).support) := by
  have hi : Integrable (fun y ↦ T y - ∫ y, T y ∂ρ) ρ := hTi.sub (integrable_const _)
  refine mem_interior_convexHull_support_of_integral_smul_eq_zero
    hTi.aestronglyMeasurable.aemeasurable hnd (k := 1)
    (ae_of_all _ fun _ ↦ zero_lt_one) (by simpa using hi) ?_
  simp [integral_sub hTi (integrable_const _)]

omit [FiniteDimensional ℝ E] in
/-- A closed convex set that contains `T` almost everywhere contains the closed convex hull of the
support of its law. -/
theorem closure_convexHull_support_subset {ν : Measure 𝒴} {T : 𝒴 → E} (hT : AEMeasurable T ν)
    {s : Set E} (hs : Convex ℝ s) (hc : IsClosed s) (h : ∀ᵐ y ∂ν, T y ∈ s) :
    closure (convexHull ℝ (ν.map T).support) ⊆ s :=
  closure_minimal (convexHull_min (Measure.support_subset_of_isClosed hc
    ((ae_map_iff hT hc.measurableSet).2 h)) hs) hc

end Convexity

/-! ### Convex functions and convex sets in the plane -/

section Plane

/-- A strictly convex function agrees with an affine function in at most two points. -/
theorem _root_.StrictConvexOn.encard_setOf_eq_affine_le_two {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) (a b : ℝ) : {x ∈ s | f x = a * x + b}.encard ≤ 2 := by
  by_contra! h
  obtain ⟨u, hus, hu⟩ := exists_subset_encard_eq (k := 3) (Order.add_one_le_of_lt h)
  obtain ⟨t, rfl⟩ := (finite_of_encard_eq_coe (k := 3) hu).exists_finset_coe
  have ht : t.card = 3 := by exact_mod_cast (encard_coe_eq_coe_finsetCard t).symm.trans hu
  let e := t.orderEmbOfFin ht
  have he (i : Fin 3) : e i ∈ s ∧ f (e i) = a * e i + b := hus (t.orderEmbOfFin_mem ht i)
  have h1 := hf.secant_strict_mono_aux1 (he 0).1 (he 2).1
    (e.strictMono (by decide : (0 : Fin 3) < 1)) (e.strictMono (by decide : (1 : Fin 3) < 2))
  rw [(he 0).2, (he 1).2, (he 2).2] at h1
  linarith

/-- Outside of `(c, d)` a convex function lies above its chord over `[c, d]`. -/
theorem _root_.ConvexOn.chord_le_of_notMem_Ioo {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {c d y : ℝ} (hc : c ∈ s) (hd : d ∈ s) (hy : y ∈ s) (hcd : c < d) (h : y ∉ Ioo c d) :
    f c + (f d - f c) / (d - c) * (y - c) ≤ f y := by
  have h0 : 0 < d - c := sub_pos.2 hcd
  rw [← sub_nonneg]
  refine nonneg_of_mul_nonneg_right (a := d - c) ?_ h0
  have h1 : (d - c) * (f y - (f c + (f d - f c) / (d - c) * (y - c))) =
      (d - c) * (f y - f c) - (f d - f c) * (y - c) := by field_simp; ring
  rw [h1]
  rcases lt_trichotomy y c with h2 | rfl | h2
  · linarith [hf.secant_mono_aux1 hy hd h2 hcd]
  · simp
  · rcases (not_lt.1 fun h3 ↦ h ⟨h2, h3⟩).eq_or_lt with rfl | h3
    · linarith
    · linarith [hf.secant_mono_aux1 hc hy hcd h3]

/-- Inside of `(c, d)` a strictly convex function lies below its chord over `[c, d]`. -/
theorem _root_.StrictConvexOn.lt_chord {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {c d y : ℝ} (hc : c ∈ s) (hd : d ∈ s) (hcy : c < y) (hyd : y < d) :
    f y < f c + (f d - f c) / (d - c) * (y - c) := by
  have h0 : 0 < d - c := sub_pos.2 (hcy.trans hyd)
  rw [← sub_pos]
  refine pos_of_mul_pos_right (a := d - c) ?_ h0.le
  have h1 : (d - c) * (f c + (f d - f c) / (d - c) * (y - c) - f y) =
      (d - c) * (f c - f y) + (f d - f c) * (y - c) := by field_simp; ring
  rw [h1]
  linarith [hf.secant_strict_mono_aux1 hc hd hcy hyd]

/-- The chord between two points of a convex set in the plane. -/
theorem _root_.Convex.chord_mem {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) {a b x p q : ℝ}
    (ha : (a, p) ∈ s) (hb : (b, q) ∈ s) (hax : a < x) (hxb : x < b) :
    (x, p + (q - p) / (b - a) * (x - a)) ∈ s := by
  have h0 : 0 < b - a := sub_pos.2 (hax.trans hxb)
  have h := hs ha hb (a := (b - x) / (b - a)) (b := (x - a) / (b - a))
    (div_nonneg (by linarith) h0.le) (div_nonneg (by linarith) h0.le) (by field_simp; ring)
  convert h using 1
  ext
  · simp; field_simp; ring
  · simp; field_simp; ring

/-- A point outside of a closed set of real numbers, with points of the set on both sides, lies in a
gap `(c, d)` of the set. -/
theorem _root_.IsClosed.exists_gap {s : Set ℝ} (hs : IsClosed s) {x l r : ℝ} (hx : x ∉ s)
    (hl : l ∈ s) (hlx : l < x) (hr : r ∈ s) (hxr : x < r) :
    ∃ c ∈ s, ∃ d ∈ s, l ≤ c ∧ x ∈ Ioo c d ∧ ∀ y ∈ s, y ∉ Ioo c d := by
  have hb : BddAbove (s ∩ Iic x) := ⟨x, fun _ h ↦ h.2⟩
  have hb' : BddBelow (s ∩ Ici x) := ⟨x, fun _ h ↦ h.2⟩
  have hc := (hs.inter isClosed_Iic).csSup_mem ⟨l, hl, hlx.le⟩ hb
  have hd := (hs.inter isClosed_Ici).csInf_mem ⟨r, hr, hxr.le⟩ hb'
  refine ⟨_, hc.1, _, hd.1, le_csSup hb ⟨hl, hlx.le⟩, ⟨lt_of_le_of_ne hc.2 ?_,
    lt_of_le_of_ne hd.2 ?_⟩, fun y hy hy' ↦ ?_⟩
  · exact fun h ↦ hx (h ▸ hc.1)
  · exact fun h ↦ hx (h ▸ hd.1)
  · rcases le_total y x with h | h
    · exact (le_csSup hb ⟨hy, h⟩).not_gt hy'.1
    · exact (csInf_le hb' ⟨hy, h⟩).not_gt hy'.2

end Plane

end MathFinLib
