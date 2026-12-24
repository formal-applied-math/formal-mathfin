/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Limits and uniqueness of separated potentials

Let `T : 𝒴 → E` and `s₁ : 𝒳 → E`, `s₂ : 𝒱 → E` take values in a finite-dimensional space, and
consider the functions

  `φ (x, v, y) = f x + g v + h y + p (x, v) (T y - (s₁ x + s₂ v))`,

where `p (x, v)` is in the dual of `E`. The logarithm of the density of a martingale Schrödinger
bridge has this form: one function for each prescribed marginal and one integrand for the martingale
constraint. This file shows that the functions of this form are closed under almost everywhere
convergence for a product measure `μ ⊗ θ ⊗ ν`, and that the potentials are unique up to the obvious
changes. No bound and no integrability is assumed. The potentials of a convergent sequence need not
converge, but they do after a change that leaves every sum as it is,

  `f + α + β ∘ s₁`,  `g + α' + β ∘ s₂`,  `h - α - α' - β ∘ T`,  `p + β`.    (*)

The hypothesis is that no non-zero affine function vanishes `ν`-almost everywhere along `T`:

  `∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0`.

It says that the convex hull of the support of the law of `T` has interior points. The martingale
Schrödinger bridge with two marginals is the case where `𝒱` is a point. The closedness of the sums
in this form is known, see the references.

*Proof.* An affine function `z ↦ a + p z` is determined by its values on a set that affinely spans
the space, and so is its limit: if `a n + p n z` converges at every point of such a set, then `a n`
and `p n` converge. Under the hypothesis the image under `T` of every set of full measure spans.
Now fix `x₀, v₀`. The function `y ↦ φ n (x, v, y) - φ n (x₀, v₀, y)` does not contain `h n`. It is
affine in `T y`, so its coefficients converge for almost all `(x, v)`. That gives the convergence of
`p n (x, v) - p n (x₀, v₀)`, and on the lines `v = v₀` and `x = x₀` that of `f n` and `g n`, changed
as in (*) with `β = -p n (x₀, v₀)`. Uniqueness is the same statement for the sequence
`n • (φ - φ')`: a multiple `n • a` converges only for `a = 0`.

## Main results

* `exists_tendsto_of_affineSpan_eq_top`: convergence of affine functions at spanning points gives
  convergence of the coefficients, in norm.
* `affineSpan_image_eq_top_of_ae`: the image of a set of full measure spans.
* `affine_ae_eq_zero_iff_interior_convexHull_support_map`: the hypothesis for measurable `T`.
* `affine_eq_zero_of_strictConvexOn`: the hypothesis for the graph of a strictly convex function.
* `ae_exists_tendsto_normalised`: for almost every base point `(x₀, v₀)` the potentials normalised
  there converge.
* `exists_change_tendsto`: there are changes (*), one for each `n`, after which they converge.
* `exists_change_tendsto_measurable`: the same with measurable limits, and the limit of the sums.
* `exists_measurable_potentials_of_tendsto`: an a.e. limit of sums of this form is of this form.
* `potentials_unique`: two representations of one function differ by (*).

## References

* [M. Nutz and J. Wiesel, *On the martingale Schrödinger bridge between two
  distributions*][NutzWiesel2024]
* [M. Nutz, J. Wiesel and L. Zhao, *Limits of semistatic trading strategies*][NutzWieselZhao2023b]
* [Chen, Xu and Zhang, arXiv 2611.08743][ChenXuZhang2026], Lemma A.3

## Tags

Schrödinger potentials, martingale optimal transport, separable functions, closedness, uniqueness,
affine span, pointwise convergence, MSC 60G42, MSC 91G20
-/

@[expose] public section

open MeasureTheory Filter Topology Set Module

namespace MathFinLib

/-! ### Affine functions along a map: limits and identification -/

section Limits

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}

/-- Continuous linear maps on a finite-dimensional space that converge at every point converge in
norm. -/
theorem exists_tendsto_clm {p : ι → E →L[ℝ] F}
    (h : ∀ z, ∃ c, Tendsto (fun n ↦ p n z) l (𝓝 c)) : ∃ q, Tendsto p l (𝓝 q) := by
  let e : (E →L[ℝ] F) ≃L[ℝ] Fin (finrank ℝ E) → F :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm).arrowCongr
      (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing _)
  have he : ∀ i, ∃ c, Tendsto (fun n ↦ e (p n) i) l (𝓝 c) := fun i ↦ h _
  choose c hc using he
  refine ⟨e.symm c, ?_⟩
  exact ((e.symm.continuous.tendsto c).comp (tendsto_pi_nhds.2 hc)).congr fun n ↦
    e.symm_apply_apply (p n)

/-- **Limits of affine functions.** If the affine functions `z ↦ a n + p n z` converge at the points
of a set that affinely spans the space, then `a n` and `p n` converge. -/
theorem exists_tendsto_of_affineSpan_eq_top {s : Set E} (hs : affineSpan ℝ s = ⊤) {a : ι → F}
    {p : ι → E →L[ℝ] F} (h : ∀ z ∈ s, ∃ c, Tendsto (fun n ↦ a n + p n z) l (𝓝 c)) :
    (∃ c, Tendsto a l (𝓝 c)) ∧ ∃ q, Tendsto p l (𝓝 q) := by
  -- The points of convergence form an affine subspace.
  let C : AffineSubspace ℝ E :=
    { carrier := {z | ∃ c, Tendsto (fun n ↦ a n + p n z) l (𝓝 c)}
      smul_vsub_vadd_mem' := by
        rintro r x y z ⟨cx, hx⟩ ⟨cy, hy⟩ ⟨cz, hz⟩
        refine ⟨r • (cx - cy) + cz, (((hx.sub hy).const_smul r).add hz).congr fun n ↦ ?_⟩
        simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub]
        module }
  have hC : ∀ z, ∃ c, Tendsto (fun n ↦ a n + p n z) l (𝓝 c) := fun z ↦ by
    have : affineSpan ℝ s ≤ C := affineSpan_le.2 h
    rw [hs] at this
    exact this (AffineSubspace.mem_top ℝ E z)
  obtain ⟨c, hc⟩ := hC 0
  simp only [map_zero, add_zero] at hc
  refine ⟨⟨c, hc⟩, exists_tendsto_clm fun z ↦ ?_⟩
  obtain ⟨d, hd⟩ := hC z
  exact ⟨d - c, (hd.sub hc).congr fun n ↦ add_sub_cancel_left _ _⟩

end Limits

section AlmostEverywhere

variable {𝒴 E : Type*} [MeasurableSpace 𝒴] {ν : Measure 𝒴} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {T : 𝒴 → E}

/-- A set that does not affinely span the space lies in the zero set of a non-zero affine
function. -/
theorem exists_affineMap_eq_zero_of_affineSpan_ne_top {s : Set E} (hs : affineSpan ℝ s ≠ ⊤) :
    ∃ A : E →ᵃ[ℝ] ℝ, A ≠ 0 ∧ ∀ z ∈ s, A z = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨AffineMap.const ℝ E 1, fun h ↦ one_ne_zero (congr($h 0)), by simp⟩
  have hd : (affineSpan ℝ s).direction ≠ ⊤ := fun h ↦ hs
    ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨z₀, mem_affineSpan ℝ hz₀⟩).1 h)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hd.lt_top
  refine ⟨f.toAffineMap - AffineMap.const ℝ E (f z₀), fun h ↦ hf0 ?_, fun z hz ↦ ?_⟩
  · ext z
    have h1 : f z - f z₀ = 0 := congr($h z)
    have h2 : f 0 - f z₀ = 0 := congr($h 0)
    rw [map_zero] at h2
    simpa using (sub_eq_zero.1 h1).trans (sub_eq_zero.1 h2).symm
  · have : z -ᵥ z₀ ∈ (affineSpan ℝ s).direction :=
      AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hz) (mem_affineSpan ℝ hz₀)
    have h := hf this
    rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub] at h

/-- **Points in general position.** If the only affine function that vanishes `ν`-a.e. along `T` is
zero, then the image under `T` of every set of full `ν`-measure affinely spans the space. -/
theorem affineSpan_image_eq_top_of_ae
    (hT : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0) {s : Set 𝒴} (hs : ∀ᵐ y ∂ν, y ∈ s) :
    affineSpan ℝ (T '' s) = ⊤ := by
  by_contra h
  obtain ⟨A, hA, hz⟩ := exists_affineMap_eq_zero_of_affineSpan_ne_top h
  exact hA (hT A (hs.mono fun y hy ↦ hz _ (mem_image_of_mem T hy)))

/-- For a continuous map the hypothesis of `affineSpan_image_eq_top_of_ae` is a statement about the
support of the measure. -/
theorem affine_ae_eq_zero_iff_affineSpan_support [TopologicalSpace 𝒴] [HereditarilyLindelofSpace 𝒴]
    [FiniteDimensional ℝ E] (hT : Continuous T) :
    (∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0) ↔ affineSpan ℝ (T '' ν.support) = ⊤ := by
  refine ⟨fun h ↦ affineSpan_image_eq_top_of_ae h Measure.support_mem_ae, fun h A hA ↦ ?_⟩
  have hc : IsClosed {y | A (T y) = 0} :=
    isClosed_eq (A.continuous_of_finiteDimensional.comp hT) continuous_const
  have hsub : ν.support ⊆ {y | A (T y) = 0} := Measure.support_subset_of_isClosed hc hA
  have heq : EqOn A (0 : E →ᵃ[ℝ] ℝ) (T '' ν.support) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hsub hy
  exact AffineMap.ext_on h heq

/-- The same in terms of the interior of the convex hull of the image of the support. -/
theorem affine_ae_eq_zero_iff_interior_convexHull_support [TopologicalSpace 𝒴]
    [HereditarilyLindelofSpace 𝒴] [FiniteDimensional ℝ E] (hT : Continuous T) :
    (∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0) ↔
      (interior (convexHull ℝ (T '' ν.support))).Nonempty := by
  rw [affine_ae_eq_zero_iff_affineSpan_support hT,
    interior_convexHull_nonempty_iff_affineSpan_eq_top]

/-- For a map that is only measurable the support of the law of `T` takes the place of the image of
the support. -/
theorem affine_ae_eq_zero_iff_interior_convexHull_support_map [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (hT : AEMeasurable T ν) :
    (∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0) ↔
      (interior (convexHull ℝ (ν.map T).support)).Nonempty := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h := affine_ae_eq_zero_iff_interior_convexHull_support (ν := ν.map T) (T := id)
    continuous_id
  rw [image_id] at h
  rw [← h]
  refine forall_congr' fun A ↦ ?_
  have hA : MeasurableSet {z | A (id z) = 0} :=
    (isClosed_eq A.continuous_of_finiteDimensional continuous_const).measurableSet
  rw [ae_map_iff hT hA]
  rfl

/-- If affine functions converge `ν`-a.e. along `T`, their coefficients converge. -/
theorem exists_tendsto_coeff_of_ae [FiniteDimensional ℝ E] {ι F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {l : Filter ι} (hT : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0)
    {a : ι → F} {p : ι → E →L[ℝ] F}
    (h : ∀ᵐ y ∂ν, ∃ c, Tendsto (fun n ↦ a n + p n (T y)) l (𝓝 c)) :
    (∃ c, Tendsto a l (𝓝 c)) ∧ ∃ q, Tendsto p l (𝓝 q) :=
  exists_tendsto_of_affineSpan_eq_top (affineSpan_image_eq_top_of_ae hT
    (s := {y | ∃ c, Tendsto (fun n ↦ a n + p n (T y)) l (𝓝 c)}) h)
    (by rintro _ ⟨y, hy, rfl⟩; exact hy)

/-- **The graph of a strictly convex function.** An affine function on the plane that vanishes
almost everywhere along `y ↦ (u y, ℓ (u y))` is zero, if `ℓ` is strictly convex and `u` is not
almost everywhere equal to one of two values. -/
theorem affine_eq_zero_of_strictConvexOn {s : Set ℝ} {ℓ : ℝ → ℝ} (hℓ : StrictConvexOn ℝ s ℓ)
    {u : 𝒴 → ℝ} (hu : ∀ᵐ y ∂ν, u y ∈ s) (h3 : ∀ a b, ¬ ∀ᵐ y ∂ν, u y = a ∨ u y = b)
    (A : ℝ × ℝ →ᵃ[ℝ] ℝ) (hA : ∀ᵐ y ∂ν, A (u y, ℓ (u y)) = 0) : A = 0 := by
  have hdec : ∀ x w : ℝ, A (x, w) = A 0 + x * A.linear (1, 0) + w * A.linear (0, 1) := by
    intro x w
    have h1 : A (x, w) = A.linear (x, w) + A 0 := congr($(A.decomp) (x, w))
    have h2 : ((x, w) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + w • ((0, 1) : ℝ × ℝ) := by simp
    rw [h1, h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  -- a zero different from two given numbers
  have hz : ∀ a b, ∃ x ∈ s, A (x, ℓ x) = 0 ∧ x ≠ a ∧ x ≠ b := fun a b ↦ by
    by_contra! hcon
    refine h3 a b ?_
    filter_upwards [hu, hA] with y h1 h2
    exact or_iff_not_imp_left.2 (hcon _ h1 h2)
  -- three zeros in increasing order determine the coefficients
  have hsort : ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x < y ∧ y < z ∧ A (x, ℓ x) = 0 ∧ A (y, ℓ y) = 0 ∧
      A (z, ℓ z) = 0 := by
    obtain ⟨x, hx, hx0, -, -⟩ := hz 0 0
    obtain ⟨y, hy, hy0, hyx, -⟩ := hz x x
    obtain ⟨z, hz, hz0, hzx, hzy⟩ := hz x y
    rcases lt_or_gt_of_ne hyx with h1 | h1 <;> rcases lt_or_gt_of_ne hzx with h2 | h2 <;>
      rcases lt_or_gt_of_ne hzy with h3 | h3 <;> grind
  obtain ⟨x, hx, y, -, z, hz, hxy, hyz, hx0, hy0, hz0⟩ := hsort
  have hslope := hℓ.slope_strict_mono_adjacent hx hz hxy hyz
  rw [div_lt_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)] at hslope
  rw [hdec] at hx0 hy0 hz0
  have hc : A.linear (0, 1) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_neg.2 hslope).ne
    linear_combination (z - x) * hy0 - (z - y) * hx0 - (y - x) * hz0
  have hb : A.linear (1, 0) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_pos.2 hxy).ne'
    linear_combination hy0 - hx0 + (ℓ x - ℓ y) * hc
  have ha : A 0 = 0 := by linear_combination hx0 - x * hb - ℓ x * hc
  ext ⟨x, w⟩
  rw [hdec, ha, hb, hc]
  simp

end AlmostEverywhere

/-! ### Separated potentials -/

section Potentials

variable {ι 𝒳 𝒱 𝒴 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {T : 𝒴 → E}

/-- The change (*) of the potentials does not change the sum, at any point. -/
theorem potentials_change (f : 𝒳 → ℝ) (g : 𝒱 → ℝ) (h : 𝒴 → ℝ) (p : 𝒳 × 𝒱 → StrongDual ℝ E)
    (s₁ : 𝒳 → E) (s₂ : 𝒱 → E) (T : 𝒴 → E) (α α' : ℝ) (β : StrongDual ℝ E) (x : 𝒳) (v : 𝒱) (y : 𝒴) :
    (f x + α + β (s₁ x)) + (g v + α' + β (s₂ v)) + (h y - α - α' - β (T y))
        + (p (x, v) + β) (T y - (s₁ x + s₂ v))
      = f x + g v + h y + p (x, v) (T y - (s₁ x + s₂ v)) := by
  simp only [add_apply, map_sub, map_add]
  ring

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒱] [MeasurableSpace 𝒴] {μ : Measure 𝒳}
  {θ : Measure 𝒱} {ν : Measure 𝒴} [FiniteDimensional ℝ E]

/-- Two points `u` and `u₀` are compared: the difference of the two functions of `y` is affine in
`T y`, so its coefficients converge. -/
theorem exists_tendsto_sub_of_ae_tendsto {𝒰 : Type*}
    (hT : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0)
    {F : ι → 𝒰 → ℝ} {h : ι → 𝒴 → ℝ} {p : ι → 𝒰 → StrongDual ℝ E} {S : 𝒰 → E} {u u₀ : 𝒰}
    (hu : ∀ᵐ y ∂ν, ∃ c, Tendsto (fun n ↦ F n u + h n y + p n u (T y - S u)) l (𝓝 c))
    (hu₀ : ∀ᵐ y ∂ν, ∃ c, Tendsto (fun n ↦ F n u₀ + h n y + p n u₀ (T y - S u₀)) l (𝓝 c)) :
    (∃ c, Tendsto (fun n ↦ F n u - F n u₀ - p n u₀ (S u - S u₀)) l (𝓝 c)) ∧
      ∃ q, Tendsto (fun n ↦ p n u - p n u₀) l (𝓝 q) := by
  obtain ⟨⟨a, ha⟩, q, hq⟩ := exists_tendsto_coeff_of_ae hT
    (a := fun n ↦ F n u - F n u₀ - p n u (S u) + p n u₀ (S u₀)) (p := fun n ↦ p n u - p n u₀)
    (l := l) (by
      filter_upwards [hu, hu₀] with y ⟨c, hc⟩ ⟨c₀, hc₀⟩
      refine ⟨c - c₀, (hc.sub hc₀).congr fun n ↦ ?_⟩
      simp only [sub_apply, map_sub]
      ring)
  refine ⟨⟨a + q (S u), (ha.add (((ContinuousLinearMap.apply ℝ ℝ (S u)).continuous.tendsto
    q).comp hq)).congr fun n ↦ ?_⟩, q, hq⟩
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, map_sub]
  ring

variable {f : ι → 𝒳 → ℝ} {g : ι → 𝒱 → ℝ} {h : ι → 𝒴 → ℝ} {p : ι → 𝒳 × 𝒱 → StrongDual ℝ E}
  {s₁ : 𝒳 → E} {s₂ : 𝒱 → E}

/-- **Convergence of the normalised potentials.** If the sums of the potentials converge almost
everywhere for the product measure, then for almost every base point `u₀ = (x₀, v₀)` the potentials,
changed by (*) so that `f n x₀`, `g n v₀` and `p n u₀` become zero, converge almost everywhere. -/
theorem ae_exists_tendsto_normalised [SFinite μ] [SFinite θ] [SFinite ν]
    (hT : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0)
    (hφ : ∀ᵐ ω ∂(μ.prod θ).prod ν, ∃ c, Tendsto (fun n ↦ f n ω.1.1 + g n ω.1.2 + h n ω.2
      + p n ω.1 (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2))) l (𝓝 c)) :
    ∀ᵐ u₀ ∂μ.prod θ,
      (∀ᵐ x ∂μ, ∃ c, Tendsto (fun n ↦ f n x - f n u₀.1 - p n u₀ (s₁ x - s₁ u₀.1)) l (𝓝 c)) ∧
      (∀ᵐ v ∂θ, ∃ c, Tendsto (fun n ↦ g n v - g n u₀.2 - p n u₀ (s₂ v - s₂ u₀.2)) l (𝓝 c)) ∧
      (∀ᵐ y ∂ν, ∃ c, Tendsto (fun n ↦ f n u₀.1 + g n u₀.2 + h n y
        + p n u₀ (T y - (s₁ u₀.1 + s₂ u₀.2))) l (𝓝 c)) ∧
      ∀ᵐ u ∂μ.prod θ, ∃ q, Tendsto (fun n ↦ p n u - p n u₀) l (𝓝 q) := by
  -- the points over which the functions of `y` converge
  let Good : 𝒳 × 𝒱 → Prop := fun u ↦ ∀ᵐ y ∂ν, ∃ c, Tendsto (fun n ↦ (f n u.1 + g n u.2) + h n y
    + p n u (T y - (s₁ u.1 + s₂ u.2))) l (𝓝 c)
  have hE : ∀ᵐ u ∂μ.prod θ, Good u := Measure.ae_ae_of_ae_prod hφ
  have hE₁ : ∀ᵐ x ∂μ, ∀ᵐ v ∂θ, Good (x, v) := Measure.ae_ae_of_ae_prod hE
  have hE₂ : ∀ᵐ v ∂θ, ∀ᵐ x ∂μ, Good (x, v) := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := θ) (ν := μ)).quasiMeasurePreserving.ae hE)
  filter_upwards [hE, Measure.quasiMeasurePreserving_fst.ae hE₁,
    Measure.quasiMeasurePreserving_snd.ae hE₂] with u₀ h₀ h₁ h₂
  refine ⟨?_, ?_, h₀, ?_⟩
  · filter_upwards [h₂] with x hx
    obtain ⟨⟨c, hc⟩, -⟩ := exists_tendsto_sub_of_ae_tendsto hT (h := h) (p := p)
      (F := fun n u ↦ f n u.1 + g n u.2) (S := fun u ↦ s₁ u.1 + s₂ u.2) (u := (x, u₀.2)) hx h₀
    exact ⟨c, hc.congr fun n ↦ by simp only [add_sub_add_right_eq_sub]⟩
  · filter_upwards [h₁] with v hv
    obtain ⟨⟨c, hc⟩, -⟩ := exists_tendsto_sub_of_ae_tendsto hT (h := h) (p := p)
      (F := fun n u ↦ f n u.1 + g n u.2) (S := fun u ↦ s₁ u.1 + s₂ u.2) (u := (u₀.1, v)) hv h₀
    exact ⟨c, hc.congr fun n ↦ by simp only [add_sub_add_left_eq_sub]⟩
  · filter_upwards [hE] with u hu
    exact (exists_tendsto_sub_of_ae_tendsto hT (h := h) (p := p)
      (F := fun n u ↦ f n u.1 + g n u.2) (S := fun u ↦ s₁ u.1 + s₂ u.2) (u := u) hu h₀).2

/-- The product of two measures that are not zero is not zero. -/
theorem neZero_measure_prod [SFinite θ] [NeZero μ] [NeZero θ] : NeZero (μ.prod θ) :=
  ⟨by simp [← Measure.measure_univ_eq_zero, ← univ_prod_univ, NeZero.ne (μ univ),
    NeZero.ne (θ univ)]⟩

/-- **Convergence after a change.** If the sums of the potentials converge almost everywhere for the
product measure, there is for each `n` a change (*) of the potentials, which does not change the sum
(`potentials_change`), after which all four converge almost everywhere. -/
theorem exists_change_tendsto [SFinite μ] [SFinite θ] [SFinite ν] [NeZero μ] [NeZero θ]
    (hT : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0)
    (hφ : ∀ᵐ ω ∂(μ.prod θ).prod ν, ∃ c, Tendsto (fun n ↦ f n ω.1.1 + g n ω.1.2 + h n ω.2
      + p n ω.1 (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2))) l (𝓝 c)) :
    ∃ (α α' : ι → ℝ) (β : ι → StrongDual ℝ E),
      (∀ᵐ x ∂μ, ∃ c, Tendsto (fun n ↦ f n x + α n + β n (s₁ x)) l (𝓝 c)) ∧
      (∀ᵐ v ∂θ, ∃ c, Tendsto (fun n ↦ g n v + α' n + β n (s₂ v)) l (𝓝 c)) ∧
      (∀ᵐ y ∂ν, ∃ c, Tendsto (fun n ↦ h n y - α n - α' n - β n (T y)) l (𝓝 c)) ∧
      ∀ᵐ u ∂μ.prod θ, ∃ q, Tendsto (fun n ↦ p n u + β n) l (𝓝 q) := by
  have : NeZero (μ.prod θ) := neZero_measure_prod
  obtain ⟨u₀, hf, hg, hh, hp⟩ := (ae_exists_tendsto_normalised hT hφ).exists
  refine ⟨fun n ↦ p n u₀ (s₁ u₀.1) - f n u₀.1, fun n ↦ p n u₀ (s₂ u₀.2) - g n u₀.2,
    fun n ↦ -p n u₀, hf.mono ?_, hg.mono ?_, hh.mono ?_, hp.mono ?_⟩
  · rintro x ⟨c, hc⟩
    exact ⟨c, hc.congr fun n ↦ by simp only [neg_apply, map_sub]; ring⟩
  · rintro v ⟨c, hc⟩
    exact ⟨c, hc.congr fun n ↦ by simp only [neg_apply, map_sub]; ring⟩
  · rintro y ⟨c, hc⟩
    exact ⟨c, hc.congr fun n ↦ by simp only [neg_apply, map_sub, map_add]; ring⟩
  · rintro u ⟨q, hq⟩
    exact ⟨q, hq.congr fun n ↦ sub_eq_add_neg _ _⟩

/-- Only the multiples of zero converge. -/
theorem eq_zero_of_tendsto_nsmul {G : Type*} [NormedAddCommGroup G] {a c : G}
    (h : Tendsto (fun n : ℕ ↦ n • a) atTop (𝓝 c)) : a = 0 := by
  have h1 : Tendsto (fun n : ℕ ↦ (n + 1) • a - n • a) atTop (𝓝 (c - c)) :=
    (h.comp (tendsto_add_atTop_nat 1)).sub h
  simp only [succ_nsmul, add_sub_cancel_left, sub_self] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- **Uniqueness of the potentials.** Two representations of a function as a sum of potentials,
almost everywhere for the product measure, differ by a change (*). No measurability is needed. -/
theorem potentials_unique [SFinite μ] [SFinite θ] [SFinite ν] [NeZero μ] [NeZero θ]
    (hT : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0)
    {f f' : 𝒳 → ℝ} {g g' : 𝒱 → ℝ} {h h' : 𝒴 → ℝ} {p p' : 𝒳 × 𝒱 → StrongDual ℝ E}
    (hφ : ∀ᵐ ω ∂(μ.prod θ).prod ν,
      f ω.1.1 + g ω.1.2 + h ω.2 + p ω.1 (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2)) =
      f' ω.1.1 + g' ω.1.2 + h' ω.2 + p' ω.1 (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2))) :
    ∃ (α α' : ℝ) (β : StrongDual ℝ E),
      (∀ᵐ x ∂μ, f' x = f x + α + β (s₁ x)) ∧ (∀ᵐ v ∂θ, g' v = g v + α' + β (s₂ v)) ∧
      (∀ᵐ y ∂ν, h' y = h y - α - α' - β (T y)) ∧ ∀ᵐ u ∂μ.prod θ, p' u = p u + β := by
  have : NeZero (μ.prod θ) := neZero_measure_prod
  -- the multiples of the difference are zero almost everywhere, so they converge
  have key := (ae_exists_tendsto_normalised (l := atTop) (f := fun (n : ℕ) x ↦ n • (f' x - f x))
    (g := fun n v ↦ n • (g' v - g v)) (h := fun n y ↦ n • (h' y - h y))
    (p := fun n u ↦ n • (p' u - p u)) (s₁ := s₁) (s₂ := s₂) hT (by
      filter_upwards [hφ] with ω hω
      refine ⟨0, tendsto_const_nhds.congr fun n ↦ ?_⟩
      simp only [nsmul_eq_mul, smul_apply, sub_apply]
      linear_combination (n : ℝ) * hω)).exists
  obtain ⟨u₀, hf, hg, hh, hp⟩ := key
  refine ⟨f' u₀.1 - f u₀.1 - (p' u₀ - p u₀) (s₁ u₀.1), g' u₀.2 - g u₀.2 - (p' u₀ - p u₀) (s₂ u₀.2),
    p' u₀ - p u₀, hf.mono ?_, hg.mono ?_, hh.mono ?_, hp.mono ?_⟩
  · rintro x ⟨c, hc⟩
    have := eq_zero_of_tendsto_nsmul (a := (f' x - f x) - (f' u₀.1 - f u₀.1)
      - (p' u₀ - p u₀) (s₁ x - s₁ u₀.1)) (hc.congr fun n ↦ by
        simp only [nsmul_eq_mul, smul_apply]; ring)
    rw [map_sub] at this
    linarith
  · rintro v ⟨c, hc⟩
    have := eq_zero_of_tendsto_nsmul (a := (g' v - g v) - (g' u₀.2 - g u₀.2)
      - (p' u₀ - p u₀) (s₂ v - s₂ u₀.2)) (hc.congr fun n ↦ by
        simp only [nsmul_eq_mul, smul_apply]; ring)
    rw [map_sub] at this
    linarith
  · rintro y ⟨c, hc⟩
    have := eq_zero_of_tendsto_nsmul (a := (f' u₀.1 - f u₀.1) + (g' u₀.2 - g u₀.2) + (h' y - h y)
      + (p' u₀ - p u₀) (T y - (s₁ u₀.1 + s₂ u₀.2))) (hc.congr fun n ↦ by
        simp only [nsmul_eq_mul, smul_apply]; ring)
    rw [map_sub, map_add] at this
    linarith
  · rintro u ⟨q, hq⟩
    have := eq_zero_of_tendsto_nsmul (a := (p' u - p u) - (p' u₀ - p u₀)) (hq.congr fun n ↦
      (nsmul_sub _ _ _).symm)
    rw [sub_eq_zero.1 this |>.symm]
    abel

variable [MeasurableSpace E] [BorelSpace E]

/-- **Closedness, with the limits of the potentials.** If the sums of measurable potentials converge
almost everywhere to `φ`, then after a change (*) for each `n` the potentials converge almost
everywhere to measurable functions, and these are potentials of `φ`. -/
theorem exists_change_tendsto_measurable [l.NeBot] [l.IsCountablyGenerated] [SFinite μ] [SFinite θ]
    [SFinite ν] [NeZero μ] [NeZero θ]
    (hT : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0) (hTm : AEMeasurable T ν)
    (hs₁ : AEMeasurable s₁ μ) (hs₂ : AEMeasurable s₂ θ) (hf : ∀ n, AEMeasurable (f n) μ)
    (hg : ∀ n, AEMeasurable (g n) θ) (hh : ∀ n, AEMeasurable (h n) ν)
    (hp : ∀ n, AEMeasurable (p n) (μ.prod θ)) {φ : (𝒳 × 𝒱) × 𝒴 → ℝ}
    (hφ : ∀ᵐ ω ∂(μ.prod θ).prod ν, Tendsto (fun n ↦ f n ω.1.1 + g n ω.1.2 + h n ω.2
      + p n ω.1 (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2))) l (𝓝 (φ ω))) :
    ∃ (α α' : ι → ℝ) (β : ι → StrongDual ℝ E) (f' : 𝒳 → ℝ) (g' : 𝒱 → ℝ) (h' : 𝒴 → ℝ)
      (p' : 𝒳 × 𝒱 → StrongDual ℝ E),
      Measurable f' ∧ Measurable g' ∧ Measurable h' ∧ Measurable p' ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x + α n + β n (s₁ x)) l (𝓝 (f' x))) ∧
      (∀ᵐ v ∂θ, Tendsto (fun n ↦ g n v + α' n + β n (s₂ v)) l (𝓝 (g' v))) ∧
      (∀ᵐ y ∂ν, Tendsto (fun n ↦ h n y - α n - α' n - β n (T y)) l (𝓝 (h' y))) ∧
      (∀ᵐ u ∂μ.prod θ, Tendsto (fun n ↦ p n u + β n) l (𝓝 (p' u))) ∧
      ∀ᵐ ω ∂(μ.prod θ).prod ν, φ ω = f' ω.1.1 + g' ω.1.2 + h' ω.2
        + p' ω.1 (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2)) := by
  have : Nonempty ι := l.nonempty_of_neBot
  obtain ⟨α, α', β, h1, h2, h3, h4⟩ := exists_change_tendsto hT (hφ.mono fun ω hω ↦ ⟨_, hω⟩)
  obtain ⟨f', hf'm, hf'⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n ↦ ((hf n).add_const (α n)).add ((β n).continuous.measurable.comp_aemeasurable hs₁)) h1
  obtain ⟨g', hg'm, hg'⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n ↦ ((hg n).add_const (α' n)).add ((β n).continuous.measurable.comp_aemeasurable hs₂)) h2
  obtain ⟨h', hh'm, hh'⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n ↦ (((hh n).sub_const (α n)).sub_const (α' n)).sub
      ((β n).continuous.measurable.comp_aemeasurable hTm)) h3
  obtain ⟨p', hp'm, hp'⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n ↦ (hp n).add_const (β n)) h4
  refine ⟨α, α', β, f', g', h', p', hf'm, hg'm, hh'm, hp'm, hf', hg', hh', hp', ?_⟩
  have e1 : ∀ᵐ ω ∂(μ.prod θ).prod ν, _ :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hf')
  have e2 : ∀ᵐ ω ∂(μ.prod θ).prod ν, _ :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hg')
  have e3 : ∀ᵐ ω ∂(μ.prod θ).prod ν, _ := Measure.quasiMeasurePreserving_snd.ae hh'
  have e4 : ∀ᵐ ω ∂(μ.prod θ).prod ν, _ := Measure.quasiMeasurePreserving_fst.ae hp'
  filter_upwards [hφ, e1, e2, e3, e4] with ω hω w1 w2 w3 w4
  refine tendsto_nhds_unique hω
    ((((w1.add w2).add w3).add (((ContinuousLinearMap.apply ℝ ℝ
      (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2))).continuous.tendsto _).comp w4)).congr fun n ↦ ?_)
  exact potentials_change (f n) (g n) (h n) (p n) s₁ s₂ T (α n) (α' n) (β n) ω.1.1 ω.1.2 ω.2

/-- **Closedness.** An almost everywhere limit of sums of measurable potentials is a sum of
measurable potentials. -/
theorem exists_measurable_potentials_of_tendsto [l.NeBot] [l.IsCountablyGenerated] [SFinite μ]
    [SFinite θ] [SFinite ν]
    (hT : ∀ A : E →ᵃ[ℝ] ℝ, (∀ᵐ y ∂ν, A (T y) = 0) → A = 0) (hTm : AEMeasurable T ν)
    (hs₁ : AEMeasurable s₁ μ) (hs₂ : AEMeasurable s₂ θ) (hf : ∀ n, AEMeasurable (f n) μ)
    (hg : ∀ n, AEMeasurable (g n) θ) (hh : ∀ n, AEMeasurable (h n) ν)
    (hp : ∀ n, AEMeasurable (p n) (μ.prod θ)) {φ : (𝒳 × 𝒱) × 𝒴 → ℝ}
    (hφ : ∀ᵐ ω ∂(μ.prod θ).prod ν, Tendsto (fun n ↦ f n ω.1.1 + g n ω.1.2 + h n ω.2
      + p n ω.1 (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2))) l (𝓝 (φ ω))) :
    ∃ (f' : 𝒳 → ℝ) (g' : 𝒱 → ℝ) (h' : 𝒴 → ℝ) (p' : 𝒳 × 𝒱 → StrongDual ℝ E),
      Measurable f' ∧ Measurable g' ∧ Measurable h' ∧ Measurable p' ∧
      ∀ᵐ ω ∂(μ.prod θ).prod ν, φ ω = f' ω.1.1 + g' ω.1.2 + h' ω.2
        + p' ω.1 (T ω.2 - (s₁ ω.1.1 + s₂ ω.1.2)) := by
  rcases eq_zero_or_neZero μ with rfl | _
  · exact ⟨0, 0, 0, 0, measurable_zero, measurable_zero, measurable_zero, measurable_zero, by simp⟩
  rcases eq_zero_or_neZero θ with rfl | _
  · exact ⟨0, 0, 0, 0, measurable_zero, measurable_zero, measurable_zero, measurable_zero, by simp⟩
  obtain ⟨-, -, -, f', g', h', p', h1, h2, h3, h4, -, -, -, -, h5⟩ :=
    exists_change_tendsto_measurable hT hTm hs₁ hs₂ hf hg hh hp hφ
  exact ⟨f', g', h', p', h1, h2, h3, h4, h5⟩

end Potentials

end MathFinLib
