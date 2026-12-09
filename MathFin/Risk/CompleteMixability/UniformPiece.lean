/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Risk.CompleteMixability.QuantileGrid
public import MathFin.Risk.CompleteMixability.Average

/-!
# Laws with a uniform piece are completely mixable in many copies

If a law `G` on an interval of length `R` contains `q` times the uniform law on `[c - H, c + H]`,
then `N` copies of `G` and one copy of any law `E` on an interval of length `L` are jointly
mixable once `N ≥ (2(2R + L)/H + 9)/q`. Nothing is assumed about the rest of `G`.

The construction, for `G = q U + (1 - q) T`:

* `K` copies of `T` on the quantile grid (`QuantileGrid.lean`), with `K` one of the two
  integers next to `N(1 - q)` and mean `N(1 - q)`. Their sum misses its mean by at most `R`.
* The error `C` left for the uniform copies is bounded by `2R + L` and has mean zero. Two
  copies `c + Z` and `c + Z'`, with `Z` uniform on `[-H, H)` and `Z' = wrap (d - Z)` for
  `d = C mod 2H`, absorb it up to a multiple `2H J`: a rotation of the circle keeps `Z'`
  uniform whatever `d` is.
* `4|J|` copies of the half-interval uniform `U[c, c + H]` (or `U[c - H, c]` when `J < 0`),
  completely mixed, and the rest of the copies of `U[c - H, c + H]`, completely mixed, absorb
  `2H J` exactly: each half-interval copy moves the sum by `H/2`.
* A uniform random permutation of the positions.

A position's law is the average of the slots' laws. The half-interval copies enter it
affinely in `J`, as `4J (U[c, c + H] - U)` since `U[c - H, c] = 2U - U[c, c + H]`, and
`E J = 0`, so every position has law `G`.

This replaces the linear tilts of Shmalo's Proposition 3.1, whose complete mixability rests on
Wang and Wang's criterion for monotone densities, and the measurable selection or weak limit his
proof needs: every coupling here is an explicit map of finitely many independent uniforms.

## Main results

* `MathFin.jointlyMixable_of_uniform_piece`: the joint version, with one extra law `E`.
* `MathFin.completelyMixable_of_uniform_piece`: the case `E = δ₀` (Shmalo, Theorem 1.2).

## References

* [Y. Shmalo, *Absolutely continuous laws on a bounded interval are completely mixable for all
  large n*][Shmalo2026CompleteMixability], Proposition 3.1 and Theorem 1.2

## Tags

complete mixability, joint mixability, uniform law, rotation, MSC 60E05, MSC 91G70
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The uniform law on `(0, 1)`. -/
local notation "𝕌" => (volume.restrict (Ioo (0 : ℝ) 1) : Measure ℝ)

/-! ### Uniform laws -/

private lemma measurePreserving_one_sub : MeasurePreserving (fun x : ℝ ↦ 1 - x) 𝕌 𝕌 := by
  have h := (measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rwa [hpre] at h

private lemma map_affine_Ioo (A L : ℝ) (hL : 0 < L) :
    𝕌.map (fun v ↦ A + L * v) = volume[|Icc A (A + L)] := by
  have h := map_affine_uniform (a := A) (b := A + L) (by linarith)
  rw [show (fun x : ℝ ↦ (A + L - A) * x + A) = fun x ↦ A + L * x by funext x; ring] at h
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

private lemma map_affine_Ioo_refl (A L : ℝ) (hL : 0 < L) :
    𝕌.map (fun v ↦ A + L * (1 - v)) = volume[|Icc A (A + L)] := by
  have h1 : 𝕌.map (fun v ↦ A + L * (1 - v)) = (𝕌.map fun v ↦ 1 - v).map fun v ↦ A + L * v :=
    (Measure.map_map (g := fun v : ℝ ↦ A + L * v) (f := fun v : ℝ ↦ 1 - v) (by fun_prop)
      (by fun_prop)).symm
  rw [h1, measurePreserving_one_sub.map_eq, map_affine_Ioo A L hL]

private lemma map_slot {A H : ℝ} (hH : 0 < H) (p : Bool) :
    𝕌.map (fun v ↦ A + H * (if p then 1 - v else v)) = volume[|Icc A (A + H)] := by
  cases p
  · simpa using map_affine_Ioo A H hH
  · simpa using map_affine_Ioo_refl A H hH

/-- The two half-interval uniform laws add up to twice the uniform law on the interval. -/
private lemma cond_add_cond {c H : ℝ} (hH : 0 < H) :
    volume[|Icc c (c + H)] + volume[|Icc (c - H) (c - H + H)] =
      (2 : ℝ≥0∞) • volume[|Icc (c - H) (c + H)] := by
  rw [sub_add_cancel]
  have hU : volume.restrict (Icc (c - H) (c + H)) =
      volume.restrict (Icc (c - H) c) + volume.restrict (Icc c (c + H)) := by
    have := Measure.restrict_union_add_inter (μ := (volume : Measure ℝ)) (Icc (c - H) c)
      (measurableSet_Icc : MeasurableSet (Icc c (c + H)))
    rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith),
      Icc_inter_Icc_eq_singleton (by linarith) (by linarith),
      Measure.restrict_eq_zero.2 (Real.volume_singleton), add_zero] at this
  have h1 : volume (Icc c (c + H)) = ENNReal.ofReal H := by simp
  have h2 : volume (Icc (c - H) c) = ENNReal.ofReal H := by simp
  have h3 : volume (Icc (c - H) (c + H)) = 2 * ENNReal.ofReal H := by
    rw [Real.volume_Icc, show c + H - (c - H) = 2 * H by ring, ENNReal.ofReal_mul (by norm_num)]
    simp
  have h4 : (2 : ℝ≥0∞) * (2 * ENNReal.ofReal H)⁻¹ = (ENNReal.ofReal H)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, ProbabilityTheory.cond, h1, h2, h3, hU]
  simp only [smul_add, smul_smul, h4]
  exact add_comm _ _

/-- The rotation `u ↦ frac (r - u)` preserves the uniform law on `(0, 1)`. -/
private lemma map_fract_sub (r : ℝ) : 𝕌.map (fun u ↦ Int.fract (r - u)) = 𝕌 := by
  have h := (measurePreserving_fract_add (c := Int.fract r) (Int.fract_nonneg r)
    (Int.fract_lt_one r)).comp measurePreserving_one_sub
  have hfun : (fun u : ℝ ↦ Int.fract (r - u)) =
      (fun w ↦ Int.fract (w + Int.fract r)) ∘ fun u ↦ 1 - u := by
    funext u
    simp only [Function.comp]
    rw [Int.fract_eq_fract]
    exact ⟨⌊r⌋ - 1, by push_cast; linarith [Int.self_sub_floor r]⟩
  rw [hfun]
  exact h.map_eq

/-- The rotation, with the angle depending measurably on an independent parameter, still gives
a uniform variable. -/
private lemma map_fract_sub_prod {β : Type*} [MeasurableSpace β] (Pβ : Measure β)
    [IsProbabilityMeasure Pβ] {δ : β → ℝ} (hδ : Measurable δ) :
    (Pβ.prod 𝕌).map (fun p ↦ Int.fract (δ p.1 - p.2)) = 𝕌 := by
  have h := (MeasurePreserving.id Pβ).skew_product (μc := 𝕌) (μd := 𝕌)
    (g := fun b u ↦ Int.fract (δ b - u))
    (measurable_fract.comp ((hδ.comp measurable_fst).sub measurable_snd))
    (Filter.Eventually.of_forall fun b ↦ map_fract_sub (δ b))
  exact ((Measure.measurePreserving_snd (μ := Pβ) (ν := 𝕌)).comp h).map_eq

private lemma integral_id_unif : ∫ x, x ∂𝕌 = 1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  norm_num [integral_id]

/-! ### Projections of product measures -/

private lemma map_comp_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (F : α → γ) (hF : Measurable F) :
    (μ.prod ν).map (fun z ↦ F z.1) = μ.map F := by
  have h := Measure.map_map (μ := μ.prod ν) hF measurable_fst
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

private lemma map_comp_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (F : β → γ) (hF : Measurable F) :
    (μ.prod ν).map (fun z ↦ F z.2) = ν.map F := by
  have h := Measure.map_map (μ := μ.prod ν) hF measurable_snd
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h.symm

private lemma integral_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : α → ℝ) (hg : Measurable g) : ∫ z, g z.1 ∂(μ.prod ν) = ∫ x, g x ∂μ := by
  have h := integral_map (μ := μ.prod ν) measurable_fst.aemeasurable (f := g)
    hg.aestronglyMeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

private lemma integral_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : β → ℝ) (hg : Measurable g) : ∫ z, g z.2 ∂(μ.prod ν) = ∫ x, g x ∂ν := by
  have h := integral_map (μ := μ.prod ν) measurable_snd.aemeasurable (f := g)
    hg.aestronglyMeasurable
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h.symm

/-! ### The half-interval pairs -/

/-- The sums over `ℓ < a` and `ℓ ≥ a` of a function of whether `ℓ < a`. -/
private lemma sum_ite_lt {n a : ℕ} (h : a ≤ n) {M : Type*} [AddCommMonoid M] (x y : M) :
    ∑ ℓ : Fin n, (if ℓ.val < a then x else y) = a • x + (n - a) • y := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < a then x else y) n, Finset.sum_ite,
    Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.range n).filter (fun i ↦ i < a) = Finset.range a := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : (Finset.range n).filter (fun i ↦ ¬ i < a) = Finset.Ico a n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, h2, Finset.card_range, Nat.card_Ico]

/-- The values of the half-interval pairs: pair `ℓ` is `A + H v`, `A + H (1 - v)` with `A = c`
for `ℓ < a` and `A = c - H` otherwise. -/
private noncomputable def blk {Ω₀ : Type*} (c H : ℝ) (a : Ω₀ → ℕ) {s : ℕ} (ℓ : Fin (2 * s))
    (p : Bool) (ω : Ω₀ × ℝ) : ℝ :=
  (if ℓ.val < a ω.1 then c else c - H) + H * (if p then 1 - ω.2 else ω.2)

private lemma measurable_blk {Ω₀ : Type*} [MeasurableSpace Ω₀] {c H : ℝ} {a : Ω₀ → ℕ}
    (ha : Measurable a) {s : ℕ} (ℓ : Fin (2 * s)) (p : Bool) : Measurable (blk c H a ℓ p) := by
  have h1 : Measurable fun ω : Ω₀ × ℝ ↦ if ℓ.val < a ω.1 then c else c - H :=
    Measurable.ite ((ha.comp measurable_fst)
      (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | ℓ.val < n})) measurable_const
      measurable_const
  cases p
  · simpa [blk] using h1.add (measurable_const.mul measurable_snd)
  · simpa [blk] using h1.add (measurable_const.mul (measurable_const.sub measurable_snd))

end MathFin
