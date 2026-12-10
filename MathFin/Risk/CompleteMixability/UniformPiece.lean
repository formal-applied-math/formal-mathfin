/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Risk.CompleteMixability.QuantileGrid
public import MathFin.Risk.CompleteMixability.Average

/-!
# Laws with a uniform piece are jointly mixable in many copies

If a law `G` carried by an interval contains `q` times the uniform law on `[c - H, c + H]`, then
`N` copies of `G` and one copy of any law `E` carried by an interval are jointly mixable for all
large `N`. No density bound is assumed.

The construction, for `N = k + 4 s + 2` and `G = (k T + (4 s + 2) U) / N` with `U` the uniform law
on `[c - H, c + H]`:

* `k` copies of `T` on the quantile grid (`QuantileGrid.lean`), driven by a uniform variable `w`.
  Their sum differs from `k` times the mean of `T` by at most the length of an interval carrying
  `T`.
* One copy of `E`, `y`. Together with the grid it leaves the shortfall `δ`, bounded by the lengths
  of the two intervals, and of mean zero.
* Two copies of `U`: `c - H + 2 H u` and the same with the rotated variable `fract (δ / (2 H) - u)`.
  The rotation of the circle keeps it uniform whatever `δ` is, and the pair has sum
  `2 c - 2 H + 2 H (δ / (2 H) - ⌊δ / (2 H) - u⌋)`, so it absorbs `δ` up to a whole multiple of
  `2 H`.
* `2 s` pairs of half-interval uniforms `A + H v` and `A + H (1 - v)`, with `A = c` for the first
  `a` pairs and `A = c - H` for the others. A pair has sum `2 c ± H`, so the pairs absorb a whole
  multiple of `2 H` exactly. With `a = s + ⌊δ / (2 H) - u⌋ + 1`, which has mean `s`, the total sum
  is constant, and the laws of the `4 s` half-interval slots add up to `4 s` times `U` because
  `U[c, c + H] + U[c - H, c] = 2 U`.
* A random cyclic shift of the positions (`Average.lean`) makes every coordinate have law `G`.

This replaces the linear tilts of Shmalo's Proposition 3.1, whose complete mixability rests on
Wang and Wang's criterion for monotone densities, and the measurable selection or weak limit his
proof needs: before the random cyclic shift, every coupling here is an explicit map of four
independent uniform variables and `E`.

## Main results

* `MathFin.jointlyMixable_of_uniform_piece`: `N` copies of `G` and one of `E`, for all large `N`.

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

private instance : IsProbabilityMeasure 𝕌 := ⟨by simp⟩

/-! ### Uniform laws -/

private lemma measurePreserving_one_sub : MeasurePreserving (fun x : ℝ ↦ 1 - x) 𝕌 𝕌 := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rwa [hpre] at h

private lemma map_affine_Ioo (A L : ℝ) (hL : 0 < L) :
    (𝕌).map (fun v ↦ A + L * v) = volume[|Icc A (A + L)] := by
  have h := map_affine_uniform (a := A) (b := A + L) (by linarith)
  rw [show (fun x : ℝ ↦ (A + L - A) * x + A) = fun x ↦ A + L * x by funext x; ring] at h
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

private lemma map_affine_Ioo_refl (A L : ℝ) (hL : 0 < L) :
    (𝕌).map (fun v ↦ A + L * (1 - v)) = volume[|Icc A (A + L)] := by
  have h1 : (𝕌).map (fun v ↦ A + L * (1 - v)) = ((𝕌).map fun v ↦ 1 - v).map fun v ↦ A + L * v :=
    (Measure.map_map (g := fun v : ℝ ↦ A + L * v) (f := fun v : ℝ ↦ 1 - v) (by fun_prop)
      (by fun_prop)).symm
  rw [h1, measurePreserving_one_sub.map_eq, map_affine_Ioo A L hL]

private lemma map_slot {A H : ℝ} (hH : 0 < H) (p : Bool) :
    (𝕌).map (fun v ↦ A + H * (if p then 1 - v else v)) = volume[|Icc A (A + H)] := by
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
private lemma map_fract_sub (r : ℝ) : (𝕌).map (fun u ↦ Int.fract (r - u)) = 𝕌 := by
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
  exact ((measurePreserving_snd (μ := Pβ) (ν := 𝕌)).comp h).map_eq

private lemma integral_id_unif : ∫ x, x ∂𝕌 = 1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  norm_num [integral_id]

/-! ### Projections of product measures -/

private lemma map_comp_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] (F : α → γ)
    (hF : Measurable F) : (μ.prod ν).map (fun z ↦ F z.1) = μ.map F := by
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
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] (g : α → ℝ) (hg : Measurable g) :
    ∫ z, g z.1 ∂(μ.prod ν) = ∫ x, g x ∂μ := by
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
  · exact h1.add (measurable_const.mul measurable_snd)
  · exact h1.add (measurable_const.mul (measurable_const.sub measurable_snd))

/-- The law of a half-interval pair slot: the uniform law on `[c, c + H]` when `ℓ < a` and on
`[c - H, c]` otherwise. -/
private lemma map_blk {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) {c H : ℝ} (hH : 0 < H)
    {a : Ω₀ → ℕ} (ha : Measurable a) {s : ℕ}
    (ℓ : Fin (2 * s)) (p : Bool) :
    (P₀.prod 𝕌).map (blk c H a ℓ p) =
      P₀ {ω | ℓ.val < a ω} • volume[|Icc c (c + H)] +
        P₀ {ω | ℓ.val < a ω}ᶜ • volume[|Icc (c - H) (c - H + H)] := by
  have hA : MeasurableSet {ω | ℓ.val < a ω} :=
    ha (MeasurableSet.of_discrete (s := {n : ℕ | ℓ.val < n}))
  ext B hB
  have hm := measurable_blk (c := c) (H := H) ha ℓ p
  have hmv (A : ℝ) : Measurable fun v : ℝ ↦ A + H * (if p then 1 - v else v) := by
    cases p
    · exact measurable_const.add (measurable_const.mul measurable_id)
    · exact measurable_const.add (measurable_const.mul (measurable_const.sub measurable_id))
  have hin (ω₀ : Ω₀) : 𝕌 (Prod.mk ω₀ ⁻¹' (blk c H a ℓ p ⁻¹' B)) =
      {ω | ℓ.val < a ω}.indicator (fun _ ↦ volume[|Icc c (c + H)] B) ω₀ +
        {ω | ℓ.val < a ω}ᶜ.indicator (fun _ ↦ volume[|Icc (c - H) (c - H + H)] B) ω₀ := by
    by_cases h : ℓ.val < a ω₀
    · have : Prod.mk ω₀ ⁻¹' (blk c H a ℓ p ⁻¹' B) =
          (fun v ↦ c + H * (if p then 1 - v else v)) ⁻¹' B := by
        ext v; simp [blk, h]
      rw [this, ← Measure.map_apply (hmv c) hB, map_slot hH p]
      simp [h]
    · have : Prod.mk ω₀ ⁻¹' (blk c H a ℓ p ⁻¹' B) =
          (fun v ↦ (c - H) + H * (if p then 1 - v else v)) ⁻¹' B := by
        ext v; simp [blk, h]
      rw [this, ← Measure.map_apply (hmv (c - H)) hB, map_slot hH p]
      simp [h]
  rw [Measure.map_apply hm hB, Measure.prod_apply (hm hB), lintegral_congr hin,
    lintegral_add_left (measurable_const.indicator hA), lintegral_indicator_const hA,
    lintegral_indicator_const hA.compl, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **The half-interval pairs have, on average, the uniform law.** If the number `a` of pairs
`[c, c + H]` has mean `s` among `2 s` pairs, the other pairs being `[c - H, c]`, the laws of the
`4 s` slots add up to `4 s` times the uniform law on `[c - H, c + H]`. -/
private lemma sum_map_blk {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {c H : ℝ} (hH : 0 < H) {a : Ω₀ → ℕ} (ha : Measurable a) {s : ℕ}
    (ha2 : ∀ᵐ ω ∂P₀, a ω ≤ 2 * s) (hmean : ∫⁻ ω, (a ω : ℝ≥0∞) ∂P₀ = s) :
    ∑ q : Fin (2 * s) × Bool, (P₀.prod 𝕌).map (blk c H a q.1 q.2) =
      ((4 * s : ℕ) : ℝ≥0∞) • volume[|Icc (c - H) (c + H)] := by
  have hA (ℓ : Fin (2 * s)) : MeasurableSet {ω | ℓ.val < a ω} :=
    ha (MeasurableSet.of_discrete (s := {n : ℕ | ℓ.val < n}))
  have hσ : ∑ ℓ : Fin (2 * s), P₀ {ω | ℓ.val < a ω} = s := by
    have h1 (ℓ : Fin (2 * s)) : P₀ {ω | ℓ.val < a ω} =
        ∫⁻ ω, (if ℓ.val < a ω then (1 : ℝ≥0∞) else 0) ∂P₀ := by
      rw [← lintegral_indicator_one (hA ℓ)]
      exact lintegral_congr fun ω ↦ by by_cases h : ℓ.val < a ω <;> simp [h]
    simp_rw [h1]
    rw [← lintegral_finsetSum Finset.univ fun ℓ _ ↦
      Measurable.ite (hA ℓ) measurable_const measurable_const, ← hmean]
    refine lintegral_congr_ae ?_
    filter_upwards [ha2] with ω hω
    rw [sum_ite_lt hω]
    simp
  have hσ' : ∑ ℓ : Fin (2 * s), P₀ {ω | ℓ.val < a ω}ᶜ = s := by
    have h2 : ∑ ℓ : Fin (2 * s), (P₀ {ω | ℓ.val < a ω} + P₀ {ω | ℓ.val < a ω}ᶜ) =
        ((2 * s : ℕ) : ℝ≥0∞) := by
      rw [Finset.sum_congr rfl fun ℓ _ ↦ by rw [measure_add_measure_compl (hA ℓ), measure_univ]]
      simp
    rw [Finset.sum_add_distrib, hσ] at h2
    refine (ENNReal.add_right_inj (ENNReal.natCast_ne_top s)).1 (h2.trans ?_)
    push_cast
    ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, map_blk P₀ hH ha]
  simp only [← two_smul ℝ≥0∞, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul, hσ,
    hσ']
  rw [← smul_add, cond_add_cond hH, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-! ### Laws carried by an interval -/

private lemma ae_mem_Icc_of_carried {T : Measure ℝ} {α R : ℝ} (hT : T (Icc α (α + R))ᶜ = 0) :
    ∀ᵐ x ∂T, x ∈ Icc α (α + R) :=
  ae_iff.2 hT

private lemma integrable_id_of_carried {T : Measure ℝ} [IsFiniteMeasure T] {α R : ℝ}
    (hT : T (Icc α (α + R))ᶜ = 0) : Integrable (fun x : ℝ ↦ x) T :=
  Integrable.of_bound aestronglyMeasurable_id (|α| + |α + R|)
    ((ae_mem_Icc_of_carried hT).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;>
        linarith [abs_nonneg α, abs_nonneg (α + R), neg_abs_le α, le_abs_self (α + R), hx.1, hx.2])

private lemma integral_mem_Icc_of_carried {T : Measure ℝ} [IsProbabilityMeasure T] {α R : ℝ}
    (hT : T (Icc α (α + R))ᶜ = 0) : ∫ x, x ∂T ∈ Icc α (α + R) := by
  have hint := integrable_id_of_carried hT
  have hae := ae_mem_Icc_of_carried hT
  constructor
  · simpa using integral_mono_ae (integrable_const α) hint (hae.mono fun x hx ↦ hx.1)
  · simpa using integral_mono_ae hint (integrable_const (α + R)) (hae.mono fun x hx ↦ hx.2)

/-! ### A measurable quantile grid -/

/-- A measurable version of the quantile function, `0` outside `(0, 1)`. -/
private noncomputable def qT (T : Measure ℝ) (p : ℝ) : ℝ :=
  if p ∈ Ioo (0 : ℝ) 1 then quantile T p else 0

private lemma measurable_qT (T : Measure ℝ) [IsProbabilityMeasure T] : Measurable (qT T) :=
  (measurable_quantile_param (fun _ : Unit ↦ T) fun x ↦ measurable_const).comp
    (measurable_prodMk_left (x := ()))

private lemma ae_qT_eq (T : Measure ℝ) (k j : ℕ) :
    ∀ᵐ w ∂𝕌, qT T (Int.fract (w + j / k)) = quantile T (Int.fract (w + j / k)) := by
  have hnull : ∀ᵐ w ∂(volume : Measure ℝ), w ∉ range fun n : ℤ ↦ (n : ℝ) - j / k :=
    (countable_range _).ae_notMem _
  filter_upwards [ae_restrict_of_ae hnull] with w hw
  have h0 : 0 < Int.fract (w + j / k) := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h ↦ hw ⟨⌊w + j / k⌋, ?_⟩
    have h' := h.symm
    rw [Int.fract, sub_eq_zero] at h'
    simp only
    linarith
  simp [qT, h0, Int.fract_lt_one]

private lemma map_qT_fract (T : Measure ℝ) [IsProbabilityMeasure T] (k j : ℕ) :
    (𝕌).map (fun w ↦ qT T (Int.fract (w + j / k))) = T :=
  (Measure.map_congr (ae_qT_eq T k j)).trans (hasLaw_quantile_fract (T := T) k j).map_eq

/-- The grid values of the quantile function, summed. -/
private noncomputable def gridSum (T : Measure ℝ) (k : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, qT T (Int.fract (w + j / k))

private lemma measurable_gridSum (T : Measure ℝ) [IsProbabilityMeasure T] (k : ℕ) :
    Measurable (gridSum T k) :=
  Finset.measurable_sum _ fun j _ ↦
    (measurable_qT T).comp (measurable_fract.comp (measurable_add_const _))

private lemma integrable_qT_fract (T : Measure ℝ) [IsProbabilityMeasure T] {α R : ℝ}
    (hT : T (Icc α (α + R))ᶜ = 0) (k j : ℕ) :
    Integrable (fun w ↦ qT T (Int.fract (w + j / k))) 𝕌 := by
  have hm : Measurable fun w : ℝ ↦ qT T (Int.fract (w + j / k)) :=
    (measurable_qT T).comp (measurable_fract.comp (measurable_add_const _))
  have := (integrable_map_measure (μ := 𝕌) (f := fun w : ℝ ↦ qT T (Int.fract (w + j / k)))
    (g := fun x : ℝ ↦ x) aestronglyMeasurable_id hm.aemeasurable).1
  rw [map_qT_fract] at this
  exact this (integrable_id_of_carried hT)

private lemma integral_qT_fract (T : Measure ℝ) [IsProbabilityMeasure T] (k j : ℕ) :
    ∫ w, qT T (Int.fract (w + j / k)) ∂𝕌 = ∫ x, x ∂T := by
  have hm : Measurable fun w : ℝ ↦ qT T (Int.fract (w + j / k)) :=
    (measurable_qT T).comp (measurable_fract.comp (measurable_add_const _))
  have := integral_map (μ := 𝕌) hm.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  rw [map_qT_fract] at this
  exact this.symm

private lemma integrable_gridSum (T : Measure ℝ) [IsProbabilityMeasure T] {α R : ℝ}
    (hT : T (Icc α (α + R))ᶜ = 0) (k : ℕ) : Integrable (gridSum T k) 𝕌 :=
  integrable_finsetSum _ fun j _ ↦ integrable_qT_fract T hT k j

private lemma integral_gridSum (T : Measure ℝ) [IsProbabilityMeasure T] {α R : ℝ}
    (hT : T (Icc α (α + R))ᶜ = 0) (k : ℕ) : ∫ w, gridSum T k w ∂𝕌 = k * ∫ x, x ∂T := by
  unfold gridSum
  rw [integral_finsetSum _ fun j _ ↦ integrable_qT_fract T hT k j]
  simp [integral_qT_fract]

private lemma abs_gridSum_sub_le (T : Measure ℝ) [IsProbabilityMeasure T] {α R : ℝ}
    (hT : T (Icc α (α + R))ᶜ = 0) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ w ∂𝕌, |gridSum T k w - k * ∫ x, x ∂T| ≤ R := by
  have hall : ∀ᵐ w ∂𝕌, ∀ j ∈ Finset.range k,
      qT T (Int.fract (w + j / k)) = quantile T (Int.fract (w + j / k)) :=
    (Filter.eventually_all_finset _).2 fun j _ ↦ ae_qT_eq T k j
  filter_upwards [hall, abs_sum_quantile_fract_sub_le hT hk] with w h1 h2
  rwa [gridSum, Finset.sum_congr rfl h1]

/-! ### The error to be absorbed and the number of upward pairs -/

/-- The error of the grid and of the last coordinate against their means: what the uniform
slots have to make up. -/
private noncomputable def shortfall (T E : Measure ℝ) (k : ℕ) (b : ℝ × ℝ) : ℝ :=
  k * ∫ x, x ∂T - gridSum T k b.1 + ∫ x, x ∂E - b.2

/-- The angle of the rotation, `δ - u`, where `δ` is the shortfall in units of `2 H`. -/
private noncomputable def shiftOf (T E : Measure ℝ) (k : ℕ) (H : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  shortfall T E k ω.1 / (2 * H) - ω.2

/-- The number of half-interval pairs sent up: `s + J`, with `J = ⌊δ - u⌋ + 1`. -/
private noncomputable def posCount (T E : Measure ℝ) (k : ℕ) (H : ℝ) (s : ℕ)
    (ω : (ℝ × ℝ) × ℝ) : ℕ :=
  ((s : ℤ) + (⌊shiftOf T E k H ω⌋ + 1)).toNat

section Core

variable (T E : Measure ℝ) [IsProbabilityMeasure T] [IsProbabilityMeasure E]

omit [IsProbabilityMeasure E] in
private lemma measurable_shortfall (k : ℕ) : Measurable (shortfall T E k) :=
  (((measurable_const.sub ((measurable_gridSum T k).comp measurable_fst)).add
    measurable_const).sub measurable_snd)

omit [IsProbabilityMeasure E] in
private lemma measurable_shiftOf (k : ℕ) (H : ℝ) : Measurable (shiftOf T E k H) :=
  (((measurable_shortfall T E k).comp measurable_fst).div_const _).sub measurable_snd

omit [IsProbabilityMeasure E] in
private lemma measurable_posCount (k : ℕ) (H : ℝ) (s : ℕ) : Measurable (posCount T E k H s) :=
  Measurable.of_discrete.comp (measurable_const.add
    ((Int.measurable_floor.comp (measurable_shiftOf T E k H)).add measurable_const))

variable {T E}

private lemma ae_shortfall_le {α R β L : ℝ} (hT : T (Icc α (α + R))ᶜ = 0)
    (hE : E (Icc β (β + L))ᶜ = 0) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ b ∂((𝕌).prod E), |shortfall T E k b| ≤ R + L := by
  have h1 : ∀ᵐ w ∂𝕌, |gridSum T k w - k * ∫ x, x ∂T| ≤ R := abs_gridSum_sub_le T hT hk
  have h2 : ∀ᵐ y ∂E, |y - ∫ x, x ∂E| ≤ L := by
    have hm := integral_mem_Icc_of_carried hE
    filter_upwards [ae_mem_Icc_of_carried hE] with y hy
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, hm.1, hm.2]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h2] with b hb1 hb2
  have h1' := abs_le.1 hb1
  have h2' := abs_le.1 hb2
  unfold shortfall
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

omit [IsProbabilityMeasure T] [IsProbabilityMeasure E] in
private lemma posCount_facts {H R L : ℝ} (hH : 0 < H) {k s : ℕ} (hs : (R + L) / (2 * H) + 1 ≤ s)
    (ω : (ℝ × ℝ) × ℝ) (hb : |shortfall T E k ω.1| ≤ R + L) (hu : ω.2 ∈ Ioo (0 : ℝ) 1) :
    posCount T E k H s ω ≤ 2 * s ∧
      ((posCount T E k H s ω : ℕ) : ℝ) = s + ⌊shiftOf T E k H ω⌋ + 1 := by
  have hδ : |shortfall T E k ω.1 / (2 * H)| ≤ (R + L) / (2 * H) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * H)]
    gcongr
  have hδ' := abs_le.1 hδ
  have hxdef : shiftOf T E k H ω = shortfall T E k ω.1 / (2 * H) - ω.2 := rfl
  have hfl1 : (⌊shiftOf T E k H ω⌋ : ℝ) ≤ shiftOf T E k H ω := Int.floor_le _
  have hfl2 : shiftOf T E k H ω < ⌊shiftOf T E k H ω⌋ + 1 := Int.lt_floor_add_one _
  have hup : (⌊shiftOf T E k H ω⌋ : ℝ) < s - 1 := by linarith [hu.1]
  have hlo : -(s : ℝ) - 1 < ⌊shiftOf T E k H ω⌋ := by linarith [hu.2]
  have hup' : ⌊shiftOf T E k H ω⌋ < (s : ℤ) - 1 := by exact_mod_cast hup
  have hlo' : -(s : ℤ) - 1 < ⌊shiftOf T E k H ω⌋ := by exact_mod_cast hlo
  have h0 : 0 ≤ (s : ℤ) + (⌊shiftOf T E k H ω⌋ + 1) := by omega
  have hcast : ((posCount T E k H s ω : ℕ) : ℤ) = s + (⌊shiftOf T E k H ω⌋ + 1) :=
    Int.toNat_of_nonneg h0
  refine ⟨?_, ?_⟩
  · have : ((posCount T E k H s ω : ℕ) : ℤ) ≤ ((2 * s : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast this
  · have := congrArg (Int.cast : ℤ → ℝ) hcast
    push_cast at this
    linarith

private lemma ae_posCount {H R L : ℝ} (hH : 0 < H) {α β : ℝ} (hT : T (Icc α (α + R))ᶜ = 0)
    (hE : E (Icc β (β + L))ᶜ = 0) {k s : ℕ} (hk : 0 < k) (hs : (R + L) / (2 * H) + 1 ≤ s) :
    ∀ᵐ ω ∂(((𝕌).prod E).prod 𝕌), posCount T E k H s ω ≤ 2 * s ∧
      ((posCount T E k H s ω : ℕ) : ℝ) = s + ⌊shiftOf T E k H ω⌋ + 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_shortfall_le hT hE hk),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1)))] with ω h1 h2
  exact posCount_facts hH hs ω h1 h2

end Core

/-! ### The mean of the number of upward pairs -/

private lemma map_fract_shiftOf (T E : Measure ℝ) [IsProbabilityMeasure T]
    [IsProbabilityMeasure E] (k : ℕ) (H : ℝ) :
    (((𝕌).prod E).prod 𝕌).map (fun ω ↦ Int.fract (shiftOf T E k H ω)) = 𝕌 :=
  map_fract_sub_prod ((𝕌).prod E) (δ := fun b ↦ shortfall T E k b / (2 * H))
    ((measurable_shortfall T E k).div_const _)

private lemma integrable_id_unif : Integrable (fun x : ℝ ↦ x) 𝕌 :=
  Integrable.of_bound aestronglyMeasurable_id 1
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2])

section Mean

variable {T E : Measure ℝ} [IsProbabilityMeasure T] [IsProbabilityMeasure E]
  {α R β L : ℝ} (hT : T (Icc α (α + R))ᶜ = 0) (hE : E (Icc β (β + L))ᶜ = 0)

include hT hE

private lemma integrable_shortfall {k : ℕ} (hk : 0 < k) :
    Integrable (shortfall T E k) ((𝕌).prod E) :=
  Integrable.of_bound (measurable_shortfall T E k).aestronglyMeasurable (R + L)
    ((ae_shortfall_le hT hE hk).mono fun b hb ↦ by rwa [Real.norm_eq_abs])

private lemma integral_shortfall {k : ℕ} :
    ∫ b, shortfall T E k b ∂((𝕌).prod E) = 0 := by
  have h1 : Integrable (fun b : ℝ × ℝ ↦ gridSum T k b.1) ((𝕌).prod E) :=
    (measurePreserving_fst (μ := 𝕌) (ν := E)).integrable_comp_of_integrable
      (integrable_gridSum T hT k)
  have h2 : Integrable (fun b : ℝ × ℝ ↦ b.2) ((𝕌).prod E) :=
    (measurePreserving_snd (μ := 𝕌) (ν := E)).integrable_comp_of_integrable
      (integrable_id_of_carried hE)
  have e1 : ∫ b : ℝ × ℝ, gridSum T k b.1 ∂((𝕌).prod E) = k * ∫ x, x ∂T :=
    (integral_prod_fst 𝕌 E (gridSum T k) (measurable_gridSum T k)).trans (integral_gridSum T hT k)
  have e2 : ∫ b : ℝ × ℝ, b.2 ∂((𝕌).prod E) = ∫ x, x ∂E :=
    integral_prod_snd 𝕌 E (fun y ↦ y) measurable_id
  have hA : Integrable (fun b : ℝ × ℝ ↦ (k : ℝ) * ∫ x, x ∂T - gridSum T k b.1) ((𝕌).prod E) :=
    (integrable_const _).sub h1
  have hB : Integrable
      (fun b : ℝ × ℝ ↦ (k : ℝ) * ∫ x, x ∂T - gridSum T k b.1 + ∫ x, x ∂E) ((𝕌).prod E) :=
    hA.add (integrable_const _)
  unfold shortfall
  rw [integral_sub hB h2, integral_add hA (integrable_const _),
    integral_sub (integrable_const _) h1, e1, e2]
  simp

private lemma integrable_shiftOf {k : ℕ} (hk : 0 < k) (H : ℝ) :
    Integrable (shiftOf T E k H) (((𝕌).prod E).prod 𝕌) :=
  (((measurePreserving_fst (μ := (𝕌).prod E) (ν := 𝕌)).integrable_comp_of_integrable
    (integrable_shortfall hT hE hk)).div_const _).sub
    ((measurePreserving_snd (μ := (𝕌).prod E) (ν := 𝕌)).integrable_comp_of_integrable
      integrable_id_unif)

private lemma integral_shiftOf {k : ℕ} (hk : 0 < k) (H : ℝ) :
    ∫ ω, shiftOf T E k H ω ∂(((𝕌).prod E).prod 𝕌) = -(1 / 2) := by
  have h1 : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ shortfall T E k ω.1) (((𝕌).prod E).prod 𝕌) :=
    (measurePreserving_fst (μ := (𝕌).prod E) (ν := 𝕌)).integrable_comp_of_integrable
      (integrable_shortfall hT hE hk)
  have h2 : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ ω.2) (((𝕌).prod E).prod 𝕌) :=
    (measurePreserving_snd (μ := (𝕌).prod E) (ν := 𝕌)).integrable_comp_of_integrable
      integrable_id_unif
  have e1 : ∫ ω : (ℝ × ℝ) × ℝ, shortfall T E k ω.1 ∂(((𝕌).prod E).prod 𝕌) = 0 :=
    (integral_prod_fst ((𝕌).prod E) 𝕌 (shortfall T E k) (measurable_shortfall T E k)).trans
      (integral_shortfall hT hE)
  have e2 : ∫ ω : (ℝ × ℝ) × ℝ, ω.2 ∂(((𝕌).prod E).prod 𝕌) = 1 / 2 :=
    (integral_prod_snd ((𝕌).prod E) 𝕌 (fun y ↦ y) measurable_id).trans integral_id_unif
  unfold shiftOf
  rw [integral_sub (h1.div_const _) h2, integral_div, e1, e2]
  simp

omit hT hE in
private lemma integral_fract_shiftOf (k : ℕ) (H : ℝ) :
    ∫ ω, Int.fract (shiftOf T E k H ω) ∂(((𝕌).prod E).prod 𝕌) = 1 / 2 := by
  have hm : Measurable fun ω : (ℝ × ℝ) × ℝ ↦ Int.fract (shiftOf T E k H ω) :=
    measurable_fract.comp (measurable_shiftOf T E k H)
  have h := integral_map (μ := ((𝕌).prod E).prod 𝕌) hm.aemeasurable (f := fun x : ℝ ↦ x)
    aestronglyMeasurable_id
  rw [map_fract_shiftOf] at h
  exact h.symm.trans integral_id_unif

/-- The number of upward pairs has mean `s`. -/
private lemma lintegral_posCount {H : ℝ} (hH : 0 < H) {k s : ℕ} (hk : 0 < k)
    (hs : (R + L) / (2 * H) + 1 ≤ s) :
    ∫⁻ ω, (posCount T E k H s ω : ℝ≥0∞) ∂(((𝕌).prod E).prod 𝕌) = s := by
  have hm : Measurable fun ω : (ℝ × ℝ) × ℝ ↦ Int.fract (shiftOf T E k H ω) :=
    measurable_fract.comp (measurable_shiftOf T E k H)
  have hx := integrable_shiftOf hT hE hk H
  have hfr : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ Int.fract (shiftOf T E k H ω))
      (((𝕌).prod E).prod 𝕌) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le)
  have heq : (fun ω ↦ (posCount T E k H s ω : ℝ)) =ᵐ[((𝕌).prod E).prod 𝕌]
      fun ω ↦ (s : ℝ) + shiftOf T E k H ω - Int.fract (shiftOf T E k H ω) + 1 :=
    (ae_posCount hH hT hE hk hs).mono fun ω h ↦ by
      dsimp only
      rw [h.2]
      simp only [Int.fract]
      ring
  have hA : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ (s : ℝ) + shiftOf T E k H ω)
      (((𝕌).prod E).prod 𝕌) := (integrable_const _).add hx
  have hB : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦
      (s : ℝ) + shiftOf T E k H ω - Int.fract (shiftOf T E k H ω)) (((𝕌).prod E).prod 𝕌) :=
    hA.sub hfr
  have hint : Integrable (fun ω ↦ (posCount T E k H s ω : ℝ)) (((𝕌).prod E).prod 𝕌) :=
    (hB.add (integrable_const (1 : ℝ))).congr heq.symm
  have hmean : ∫ ω, (posCount T E k H s ω : ℝ) ∂(((𝕌).prod E).prod 𝕌) = s := by
    rw [integral_congr_ae heq,
      integral_add hB (integrable_const _), integral_sub hA hfr,
      integral_add (integrable_const _) hx,
      integral_shiftOf hT hE hk, integral_fract_shiftOf]
    simp
    ring
  have h := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
  simpa [hmean] using h.symm

end Mean

/-! ### The coupling -/

/-- **The core.** With `k` copies of `T`, `4 s + 2` uniform copies and one copy of `E` realised
on four independent uniform coordinates: the grid of quantiles of `T`, a rotation pair, and
`2 s` half-interval pairs, whose number of upward pairs absorbs the error of the grid and `E`. -/
private theorem jointlyMixable_core {T E : Measure ℝ} [IsProbabilityMeasure T]
    [IsProbabilityMeasure E] {α R β L c H : ℝ} (hT : T (Icc α (α + R))ᶜ = 0)
    (hE : E (Icc β (β + L))ᶜ = 0) (hH : 0 < H) {k s : ℕ} (hk : 0 < k)
    (hs : (R + L) / (2 * H) + 1 ≤ s) {G : Measure ℝ}
    (hG : (k : ℝ≥0∞) • T + ((4 * s + 2 : ℕ) : ℝ≥0∞) • volume[|Icc (c - H) (c + H)] =
      ((k + (4 * s + 2) : ℕ) : ℝ≥0∞) • G) :
    JointlyMixable (Fin.snoc (α := fun _ ↦ Measure ℝ) (fun _ : Fin (k + (4 * s + 2)) ↦ G) E) := by
  set P₁ : Measure (ℝ × ℝ) := (𝕌).prod E
  set P₀ : Measure ((ℝ × ℝ) × ℝ) := P₁.prod 𝕌
  set P : Measure (((ℝ × ℝ) × ℝ) × ℝ) := P₀.prod 𝕌
  let U : Measure ℝ := volume[|Icc (c - H) (c + H)]
  have hmU : (𝕌).map (fun v ↦ c - H + 2 * H * v) = U := by
    have := map_affine_Ioo (c - H) (2 * H) (by linarith)
    rwa [show c - H + 2 * H = c + H by ring] at this
  let X : ((Fin k ⊕ Bool) ⊕ (Fin (2 * s) × Bool)) → (((ℝ × ℝ) × ℝ) × ℝ) → ℝ :=
    Sum.elim (Sum.elim (fun j ω ↦ qT T (Int.fract (ω.1.1.1 + ((j : ℕ) : ℝ) / k)))
      fun p ω ↦ c - H + 2 * H * cond p (Int.fract (shiftOf T E k H ω.1)) ω.1.2)
      fun q ω ↦ blk c H (posCount T E k H s) q.1 q.2 ω
  have hqT := measurable_qT T
  have hgrid_m (j : Fin k) : Measurable fun z : ℝ ↦ qT T (Int.fract (z + ((j : ℕ) : ℝ) / k)) :=
    hqT.comp (measurable_fract.comp (measurable_add_const _))
  have hX : ∀ i, Measurable (X i) := by
    rintro ((j | p) | q)
    · exact (hgrid_m j).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
    · cases p
      · exact measurable_const.add (measurable_const.mul (measurable_snd.comp measurable_fst))
      · exact measurable_const.add (measurable_const.mul
          (measurable_fract.comp ((measurable_shiftOf T E k H).comp measurable_fst)))
    · exact measurable_blk (measurable_posCount T E k H s) q.1 q.2
  have hYm : Measurable fun ω : (((ℝ × ℝ) × ℝ) × ℝ) ↦ ω.1.1.2 := by fun_prop
  have hYlaw : P.map (fun ω ↦ ω.1.1.2) = E := by
    rw [map_comp_fst P₀ 𝕌 (fun z ↦ z.1.2) (by fun_prop),
      map_comp_fst P₁ 𝕌 (fun z ↦ z.2) (by fun_prop),
      map_comp_snd 𝕌 E (fun y ↦ y) measurable_id, Measure.map_id']
  have hgl (j : Fin k) : P.map (X (Sum.inl (Sum.inl j))) = T := by
    show P.map (fun ω ↦ qT T (Int.fract (ω.1.1.1 + ((j : ℕ) : ℝ) / k))) = T
    rw [map_comp_fst P₀ 𝕌 (fun z ↦ qT T (Int.fract (z.1.1 + ((j : ℕ) : ℝ) / k)))
        ((hgrid_m j).comp (measurable_fst.comp measurable_fst)),
      map_comp_fst P₁ 𝕌 (fun b ↦ qT T (Int.fract (b.1 + ((j : ℕ) : ℝ) / k)))
        ((hgrid_m j).comp measurable_fst),
      map_comp_fst 𝕌 E (fun w ↦ qT T (Int.fract (w + ((j : ℕ) : ℝ) / k))) (hgrid_m j)]
    exact map_qT_fract T k j
  have hrot (p : Bool) : P.map (X (Sum.inl (Sum.inr p))) = U := by
    cases p
    · show P.map (fun ω ↦ c - H + 2 * H * ω.1.2) = U
      rw [map_comp_fst P₀ 𝕌 (fun z ↦ c - H + 2 * H * z.2) (by fun_prop),
        map_comp_snd P₁ 𝕌 (fun u ↦ c - H + 2 * H * u) (by fun_prop)]
      exact hmU
    · show P.map (fun ω ↦ c - H + 2 * H * Int.fract (shiftOf T E k H ω.1)) = U
      have hf : Measurable fun z : (ℝ × ℝ) × ℝ ↦ Int.fract (shiftOf T E k H z) :=
        measurable_fract.comp (measurable_shiftOf T E k H)
      have hg : Measurable fun v : ℝ ↦ c - H + 2 * H * v := by fun_prop
      rw [map_comp_fst P₀ 𝕌 (fun z ↦ c - H + 2 * H * Int.fract (shiftOf T E k H z))
        (hg.comp hf),
        show (fun z : (ℝ × ℝ) × ℝ ↦ c - H + 2 * H * Int.fract (shiftOf T E k H z)) =
          (fun v : ℝ ↦ c - H + 2 * H * v) ∘ fun z ↦ Int.fract (shiftOf T E k H z) from rfl,
        ← Measure.map_map hg hf, map_fract_shiftOf, hmU]
  have hblk := sum_map_blk P₀ (c := c) hH (measurable_posCount T E k H s)
    ((ae_posCount hH hT hE hk hs).mono fun ω h ↦ h.1) (lintegral_posCount hT hE hH hk hs)
  have havg : ∑ i, P.map (X i) = ((k + (4 * s + 2) : ℕ) : ℝ≥0∞) • G := by
    have e1 : ∑ j : Fin k, P.map (X (Sum.inl (Sum.inl j))) = (k : ℝ≥0∞) • T := by
      rw [Finset.sum_congr rfl fun j _ ↦ hgl j]
      simp
      exact (Nat.cast_smul_eq_nsmul ℝ≥0∞ k T).symm
    have e2 : ∑ p : Bool, P.map (X (Sum.inl (Sum.inr p))) = (2 : ℝ≥0∞) • U := by
      rw [Fintype.sum_bool, hrot true, hrot false, two_smul]
    have e3 : ∑ q : Fin (2 * s) × Bool, P.map (X (Sum.inr q)) =
        ((4 * s : ℕ) : ℝ≥0∞) • U := hblk
    have h2 : (2 : ℝ≥0∞) + ((4 * s : ℕ) : ℝ≥0∞) = ((4 * s + 2 : ℕ) : ℝ≥0∞) := by
      push_cast
      ring
    rw [← hG, Fintype.sum_sum_type, Fintype.sum_sum_type, e1, e2, e3, add_assoc, ← add_smul, h2]
  have hsum : ∀ᵐ ω ∂P, ∑ i, X i ω + ω.1.1.2 =
      ((4 * s + 2 : ℕ) : ℝ) * c + k * ∫ x, x ∂T + ∫ x, x ∂E := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_posCount hH hT hE hk hs)] with
      ω hω
    obtain ⟨hle, hcast⟩ := hω
    have e1 : ∑ j : Fin k, X (Sum.inl (Sum.inl j)) ω = gridSum T k ω.1.1.1 :=
      Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ qT T (Int.fract (ω.1.1.1 + (j : ℝ) / k))) k
    have e2 : ∑ p : Bool, X (Sum.inl (Sum.inr p)) ω =
        (c - H + 2 * H * Int.fract (shiftOf T E k H ω.1)) + (c - H + 2 * H * ω.1.2) := by
      rw [Fintype.sum_bool]
      rfl
    have e3 : ∑ q : Fin (2 * s) × Bool, X (Sum.inr q) ω =
        (posCount T E k H s ω.1 : ℝ) * (2 * c + H) +
          ((2 * s - posCount T E k H s ω.1 : ℕ) : ℝ) * (2 * c - H) := by
      show ∑ q : Fin (2 * s) × Bool, blk c H (posCount T E k H s) q.1 q.2 ω = _
      rw [Fintype.sum_prod_type]
      have h (ℓ : Fin (2 * s)) : ∑ p : Bool, blk c H (posCount T E k H s) ℓ p ω =
          if ℓ.val < posCount T E k H s ω.1 then 2 * c + H else 2 * c - H := by
        rw [Fintype.sum_bool]
        by_cases h : ℓ.val < posCount T E k H s ω.1 <;> simp [blk, h] <;> ring
      rw [Finset.sum_congr rfl fun ℓ _ ↦ h ℓ, sum_ite_lt hle, nsmul_eq_mul, nsmul_eq_mul]
    have hH0 : H ≠ 0 := hH.ne'
    have hx : 2 * H * shiftOf T E k H ω.1 =
        (k * ∫ x, x ∂T - gridSum T k ω.1.1.1 + ∫ x, x ∂E - ω.1.1.2) - 2 * H * ω.1.2 := by
      unfold shiftOf shortfall
      field_simp
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, e1, e2, e3, Nat.cast_sub hle]
    simp only [Int.fract]
    push_cast
    linear_combination hx + (2 * H) * hcast
  exact JointlyMixable.of_average_snoc
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring)
    (by omega) hX hYm hsum hYlaw havg

/-- **Laws with a uniform piece.** If `G` carries `q` times the uniform law on `[c - H, c + H]`,
then `N` copies of `G` and one copy of any law `E` carried by an interval are jointly mixable
for all large `N`. -/
theorem jointlyMixable_of_uniform_piece {G E : Measure ℝ} [IsProbabilityMeasure G]
    [IsProbabilityMeasure E] {α R β L c H q : ℝ} (hG : G (Icc α (α + R))ᶜ = 0)
    (hE : E (Icc β (β + L))ᶜ = 0) (hH : 0 < H) (hq : 0 < q)
    (hGU : ENNReal.ofReal q • volume[|Icc (c - H) (c + H)] ≤ G) :
    ∀ᶠ N in Filter.atTop,
      JointlyMixable (Fin.snoc (α := fun _ ↦ Measure ℝ) (fun _ : Fin N ↦ G) E) := by
  set s : ℕ := ⌈(R + L) / (2 * H) + 1⌉₊
  have hs : (R + L) / (2 * H) + 1 ≤ s := Nat.le_ceil _
  have hU : IsProbabilityMeasure (volume[|Icc (c - H) (c + H)] : Measure ℝ) :=
    cond_isProbabilityMeasure_of_finite
      (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne') (by simp)
  have hm : 0 < 4 * s + 2 := by omega
  filter_upwards [Filter.eventually_ge_atTop ⌈((4 * s + 2 : ℕ) : ℝ) / q⌉₊,
    Filter.eventually_ge_atTop (4 * s + 3)] with N hN1 hN2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 * s + 2 ≤ N by omega)
  have hk : 0 < k := by omega
  have hmq : ((4 * s + 2 : ℕ) : ℝ) ≤ q * ((k + (4 * s + 2) : ℕ) : ℝ) := by
    have := (div_le_iff₀ hq).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hN1))
    linarith
  have hmq' : ((4 * s + 2 : ℕ) : ℝ≥0∞) ≤
      ((k + (4 * s + 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal q :=
    calc ((4 * s + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((4 * s + 2 : ℕ) : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (q * ((k + (4 * s + 2) : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hmq
      _ = _ := by
          rw [ENNReal.ofReal_mul hq.le, ENNReal.ofReal_natCast]
          exact mul_comm _ _
  set U : Measure ℝ := volume[|Icc (c - H) (c + H)]
  set m : ℝ≥0∞ := ((4 * s + 2 : ℕ) : ℝ≥0∞)
  set n : ℝ≥0∞ := ((k + (4 * s + 2) : ℕ) : ℝ≥0∞)
  haveI : IsFiniteMeasure (m • U) :=
    ⟨by
      rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact (ENNReal.natCast_ne_top _).lt_top⟩
  have hle : m • U ≤ n • G := by
    refine Measure.le_iff'.2 fun B ↦ ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    calc m * U B ≤ (n * ENNReal.ofReal q) * U B := mul_le_mul' hmq' le_rfl
      _ = n * ((ENNReal.ofReal q • U) B) := by rw [Measure.smul_apply, smul_eq_mul, mul_assoc]
      _ ≤ n * G B := mul_le_mul' le_rfl (hGU B)
  set T : Measure ℝ := (k : ℝ≥0∞)⁻¹ • (n • G - m • U)
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hkt : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
  have hkT : (k : ℝ≥0∞) • T = n • G - m • U := by
    rw [smul_smul, ENNReal.mul_inv_cancel hk0 hkt, one_smul]
  have hTprob : IsProbabilityMeasure T := by
    refine ⟨?_⟩
    have : (n • G - m • U) univ = k := by
      rw [Measure.sub_apply MeasurableSet.univ hle]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, n, m]
      rw [Nat.cast_add]
      exact ENNReal.add_sub_cancel_right (ENNReal.natCast_ne_top _)
    rw [Measure.smul_apply, this, smul_eq_mul, ENNReal.inv_mul_cancel hk0 hkt]
  have hTc : T (Icc α (α + R))ᶜ = 0 := by
    have h0 : (n • G) (Icc α (α + R))ᶜ = 0 := by simp [hG]
    have h1 : (n • G - m • U) (Icc α (α + R))ᶜ = 0 :=
      le_antisymm ((Measure.le_iff'.1 Measure.sub_le _).trans h0.le) zero_le
    simp [T, h1]
  have hG' : (k : ℝ≥0∞) • T + m • U = n • G := by
    rw [hkT, Measure.sub_add_cancel_of_le hle]
  exact jointlyMixable_core hTc hE hH hk hs hG'

end MathFin
