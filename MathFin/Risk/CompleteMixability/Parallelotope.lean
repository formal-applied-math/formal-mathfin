/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFin.Risk.CompleteMixability
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Products and affine images of complete mixes: the uniform law on a parallelotope

Two operations keep complete mixability.

* **Products.** If each `μ j` is `n`-completely mixable, so is the product law `⨂ⱼ μ j`: take
  independent complete mixes of the coordinates and read them side by side. The `i`-th copy has
  independent coordinates with laws `μ j`, and the sums add up coordinate by coordinate.
* **Affine images.** If `μ` is `n`-completely mixable and `f` is affine, so is the image law
  `f₊μ` (`JointlyMixable.map_affineMap`): the images of a constant-sum coupling add up to
  `f.linear c + n • f 0`.

The uniform law on an interval is `n`-completely mixable for every `n ≥ 2`
(`completelyMixable_uniformIcc`). Hence the uniform law on a box of `ℝᵈ` is, being the product
of uniform laws on intervals, and so is the uniform law on a parallelotope, the image of the unit
cube under an affine bijection: an affine bijection carries the uniform law on a set to the
uniform law on its image (`map_affineEquiv_cond_addHaar`).

This proves the parallelotope case of MF-OP-016 (Wang 2015, Open Problem 5: is the uniform law
on a convex body of `ℝᵈ` `n`-completely mixable for all `n ≥ d + 1`?), for every `n ≥ 2`, odd `n`
included. The other cases stay open, among them a triangle for `n` not a multiple of `3` and a
general convex body at `n = d + 1`.

## Main results

* `CompletelyMixable.pi`: a product of `n`-completely mixable laws is `n`-completely mixable.
* `cond_pi_univ_pi`: the uniform law on a box is the product of the uniform laws on its sides.
* `CompletelyMixable.cond_image_affineEquiv`: if the uniform law on `S` is `n`-completely
  mixable, so is the uniform law on the image of `S` under an affine bijection.
* `completelyMixable_uniform_box`: the uniform law on a box `∏ⱼ [aⱼ, bⱼ]` is `n`-completely mixable
  for every `n ≥ 2`.
* `completelyMixable_parallelotope`: the uniform law on a parallelotope of
  `EuclideanSpace ℝ (Fin d)` is `n`-completely mixable for every `n ≥ 2`.

## References

* [R. Wang, *Current open questions in complete mixability*][Wang2015CompleteMixability],
  §2.5, Open Problem 5

## Tags

complete mixability, uniform distribution, parallelotope, product measure, affine image,
MSC 60E05, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- **A product of complete mixes is a complete mix.** If each `μ j` is `n`-completely mixable,
independent mixes of the coordinates, read side by side, mix `n` copies of the product law. -/
theorem CompletelyMixable.pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, MeasurableSpace (E j)] [∀ j, NormedAddCommGroup (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, SecondCountableTopology (E j)] {n : ℕ} {μ : ∀ j, Measure (E j)}
    [∀ j, SigmaFinite (μ j)] (h : ∀ j, CompletelyMixable n (μ j)) :
    CompletelyMixable n (Measure.pi μ) := by
  choose π hπ hm c hc using h
  have hT : Measurable fun (x : ∀ j, Fin n → E j) (i : Fin n) (j : ι) ↦ x j i := by fun_prop
  refine ⟨(Measure.pi π).map fun x i j ↦ x j i,
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance, fun i ↦ ?_, c, ?_⟩
  · have : ∀ j, SigmaFinite ((π j).map fun y ↦ y i) := fun j ↦ by
      rw [hm j i]; infer_instance
    rw [Measure.map_map (measurable_pi_apply i) hT]
    refine (Measure.pi_map_pi (f := fun j (y : Fin n → E j) ↦ y i)
      fun j ↦ (measurable_pi_apply i).aemeasurable).trans ?_
    simp_rw [hm]
  · rw [ae_map_iff hT.aemeasurable (measurableSet_sum_eq c)]
    filter_upwards [ae_all_iff.2 fun j ↦
      (measurePreserving_eval π j).quasiMeasurePreserving.ae (hc j)] with x hx
    funext j
    simpa [Finset.sum_apply] using hx j

/-- **The uniform law on a box is the product of the uniform laws on its sides.** -/
lemma cond_pi_univ_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ j, MeasurableSpace (α j)]
    {μ : ∀ j, Measure (α j)} [∀ j, SigmaFinite (μ j)] {s : ∀ j, Set (α j)}
    (hs : ∀ j, MeasurableSet (s j)) (h0 : ∀ j, μ j (s j) ≠ 0) :
    (Measure.pi μ)[|Set.pi univ s] = Measure.pi fun j ↦ (μ j)[|s j] := by
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [cond_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi,
    ENNReal.prod_inv_distrib (fun j _ k _ _ ↦ .inl (h0 j)), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ (cond_apply (hs j) _ _).symm

/-- **An affine bijection keeps complete mixability of a uniform law**: it carries the uniform law
on `S` to the uniform law on `f '' S`. -/
theorem CompletelyMixable.cond_image_affineEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {n : ℕ} {S : Set E} (h : CompletelyMixable n μ[|S])
    (f : E ≃ᵃ[ℝ] E) : CompletelyMixable n μ[|f '' S] := by
  have := h.map_affineMap (f : E →ᵃ[ℝ] E) f.toContinuousAffineEquiv.continuous.measurable
  rwa [show ((f : E →ᵃ[ℝ] E) : E → E) = f from rfl, map_affineEquiv_cond_addHaar] at this

/-! ### Boxes and parallelotopes -/

/-- **The uniform law on a box `∏ⱼ [aⱼ, bⱼ]` is `n`-completely mixable for every `n ≥ 2`**: it is
the product of the uniform laws on the sides, each `n`-completely mixable. -/
theorem completelyMixable_uniform_box {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hab : ∀ j, a j < b j) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (volume[|Set.pi univ fun j ↦ Icc (a j) (b j)]) := by
  have h0 (j : ι) : volume (Icc (a j) (b j)) ≠ 0 := by simpa using hab j
  have htop (j : ι) : volume (Icc (a j) (b j)) ≠ ∞ := by simp
  have (j : ι) : IsProbabilityMeasure (volume[|Icc (a j) (b j)]) :=
    cond_isProbabilityMeasure_of_finite (h0 j) (htop j)
  rw [volume_pi, cond_pi_univ_pi (fun _ ↦ measurableSet_Icc) h0]
  exact CompletelyMixable.pi fun j ↦ completelyMixable_uniformIcc (hab j) hn

/-- **The uniform law on a parallelotope is `n`-completely mixable for every `n ≥ 2`.** A
parallelotope of `EuclideanSpace ℝ (Fin d)` is the image of the unit cube under an affine
bijection `f`. The uniform law on the cube is that on a box of `Fin d → ℝ`, carried over by the
volume-preserving `toLp`; `f` carries it to the uniform law on the parallelotope. Both maps are
affine, so they keep complete mixability. For `d ≥ 1` this covers the parallelotope case of
MF-OP-016, and every `n ≥ 2` besides `n ≥ d + 1`. -/
theorem completelyMixable_parallelotope {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 2 ≤ n) :
    CompletelyMixable n (volume[|f '' {x | ∀ j, x j ∈ Icc (0 : ℝ) 1}]) := by
  set e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hbox := completelyMixable_uniform_box (fun _ : Fin d ↦ zero_lt_one (α := ℝ)) hn
  have hcube : e '' Set.pi univ (fun _ : Fin d ↦ Icc (0 : ℝ) 1)
      = {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Icc (0 : ℝ) 1} := by
    rw [e.image_eq_preimage_symm]
    ext x
    simp [e, Pi.le_def, forall_and]
  have hL : CompletelyMixable n
      (volume[|{x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Icc (0 : ℝ) 1}]) := by
    have := hbox.map_affineMap
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toAffineMap e.measurable
    rwa [show ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toAffineMap :
        (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = e from rfl, e.measurableEmbedding.map_cond,
      show (volume : Measure (Fin d → ℝ)).map e = volume from
        (PiLp.volume_preserving_toLp (Fin d)).map_eq, hcube] at this
  exact hL.cond_image_affineEquiv f

end MathFin
