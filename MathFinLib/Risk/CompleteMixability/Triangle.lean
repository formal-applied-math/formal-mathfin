/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Risk.CompleteMixability.SelfSimilar
public import MathFinLib.Risk.CompleteMixability.Parallelotope
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Complete mixability of the uniform law on a triangle

The uniform law on a triangle is `n`-completely mixable for every `n ≥ 3`: there are `n` random
points, each uniform on the triangle, whose sum is almost surely constant. This is the triangle
case of Wang's Open Problem 5 (MF-OP-016), for every `n ≥ d + 1 = 3`.

For `n = 3` the cyclic vertex shifts give a mix (`completelyMixable_simplex`), and complete
mixability is kept by concatenation, so the cases `n = 4` and `n = 5` give the rest. For them the
triangle, put with its centroid at `0`, is self-similar (`SelfSimilarMix.IsSelfSimilar`): its
uniform law is the average of its images under the four midpoint homotheties, the three corner
triangles with ratio `1/2` and the middle one with ratio `-1/2`. Iterated once, this gives sixteen
two-level cells with ratio `1/4`. For every pattern of signs, a table of weighted cell choices
puts each point in each cell with weight `1/16` while the signed centres of the chosen cells
cancel; `SelfSimilarMix.completelyMixable_of_hasScheme` turns the tables into a complete mix.
The tables have integer weights and are checked by the kernel (`decide +kernel`) in integer
coordinates against two of the vertices. A sign pattern is a relabelling of one with its pluses
first, so `n + 1` tables suffice for `n` points.

## Main definitions

* `TriangleMix.piece`: the four midpoint homotheties.
* `TriangleMix.TableOK`: the checks on a mixing table.

## Main results

* `TriangleMix.isSelfSimilar`: the uniform law on a triangle with centroid `0` is self-similar
  under the midpoint homotheties.
* `TriangleMix.hasScheme_of_tableOK`: a checked table is a mixing scheme.
* `completelyMixable_triangle`: the uniform law on a triangle is `n`-completely mixable for
  every `n ≥ 3`.

## References

* [R. Wang, *Current open questions in complete mixability*][Wang2015CompleteMixability],
  §2.5, Open Problem 5

## Tags

complete mixability, uniform distribution, triangle, self-similar measure, risk aggregation,
MSC 60E05, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace TriangleMix

open SelfSimilarMix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (b : AffineBasis (Fin 3) ℝ E)

/-- The centres of the four midpoint homotheties: the three vertices and the origin. -/
def centre : Fin 4 → E := ![b 0, b 1, b 2, 0]

/-- Their ratios: `1/2` at the vertices, `-1/2` at the origin. -/
noncomputable def ratio : Fin 4 → ℝˣ :=
  ![Units.mk0 2⁻¹ (by norm_num), Units.mk0 2⁻¹ (by norm_num), Units.mk0 2⁻¹ (by norm_num),
    Units.mk0 (-2⁻¹) (by norm_num)]

/-- **The four midpoint homotheties** of the triangle with vertices `b` and centroid `0`: they
map it onto its three corner triangles and its reflected middle triangle. -/
noncomputable def piece (c : Fin 4) : E ≃ᵃ[ℝ] E :=
  AffineEquiv.homothetyUnitsMulHom (centre b c) (ratio c)

/-- The four midpoint triangles, in barycentric coordinates. -/
def cell : Fin 4 → Set E :=
  ![{x | 2⁻¹ ≤ b.coord 0 x ∧ 0 ≤ b.coord 1 x ∧ 0 ≤ b.coord 2 x},
    {x | 0 ≤ b.coord 0 x ∧ 2⁻¹ ≤ b.coord 1 x ∧ 0 ≤ b.coord 2 x},
    {x | 0 ≤ b.coord 0 x ∧ 0 ≤ b.coord 1 x ∧ 2⁻¹ ≤ b.coord 2 x},
    {x | b.coord 0 x ≤ 2⁻¹ ∧ b.coord 1 x ≤ 2⁻¹ ∧ b.coord 2 x ≤ 2⁻¹}]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coord_piece_symm (c : Fin 4) (i : Fin 3) (x : E) :
    b.coord i ((piece b c).symm x) =
      (ratio c : ℝ)⁻¹ * (b.coord i x - b.coord i (centre b c)) + b.coord i (centre b c) := by
  rw [piece, AffineEquiv.coe_homothetyUnitsMulHom_apply_symm, AffineMap.homothety_eq_lineMap,
    AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring', Units.val_inv_eq_inv_val]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The midpoint homotheties map the triangle onto the four midpoint triangles.** -/
lemma image_piece (hb : ∑ j, b j = 0) (c : Fin 4) :
    piece b c '' convexHull ℝ (range b) = cell b c := by
  have forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  -- the centroid `0` has barycentric coordinates `1/3`
  have coord_zero (i : Fin 3) : b.coord i 0 = 3⁻¹ := by
    have h3 : ∑ _j : Fin 3, (3 : ℝ)⁻¹ = 1 := by norm_num
    have h0 : (0 : E) = Finset.univ.affineCombination ℝ b fun _ ↦ (3 : ℝ)⁻¹ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ h3, ← Finset.smul_sum, hb,
        smul_zero]
    rw [h0, b.coord_apply_combination_of_mem (Finset.mem_univ i) h3]
  ext x
  have hmem : x ∈ piece b c '' convexHull ℝ (range b) ↔
      (piece b c).symm x ∈ convexHull ℝ (range b) :=
    ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h ↦ ⟨_, h, by simp⟩⟩
  rw [hmem, b.convexHull_eq_nonneg_coord]
  change (∀ i, 0 ≤ b.coord i _) ↔ _
  rw [forall_fin_three]
  simp only [coord_piece_symm]
  fin_cases c <;>
    simp only [ratio, centre, cell, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_mk0, inv_inv, inv_neg,
      b.coord_apply, coord_zero, ↓reduceIte, Fin.reduceEq, mem_ofPred_eq] <;>
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Two midpoint triangles meet in a null set when their intersection lies on a line
`{λₖ = 1/2}`. -/
private lemma aeDisjoint_cell {c d : Fin 4} (k : Fin 3)
    (h : ∀ x ∈ cell b c, x ∈ cell b d → b.coord k x = 2⁻¹) :
    AEDisjoint μ (cell b c) (cell b d) := by
  refine measure_mono_null (t := {x | b.coord k x = 2⁻¹}) (fun x hx ↦ h x hx.1 hx.2) ?_
  set s : AffineSubspace ℝ E := (AffineSubspace.mk' (2⁻¹ : ℝ) ⊥).comap (b.coord k)
  have hs : (s : Set E) = {x | b.coord k x = 2⁻¹} := by
    ext x
    simp [s, AffineSubspace.mem_mk', sub_eq_zero]
  rw [← hs]
  refine Measure.addHaar_affineSubspace μ s fun htop ↦ ?_
  have : b k ∈ s := htop ▸ AffineSubspace.mem_top ℝ E (b k)
  rw [← SetLike.mem_coe, hs, mem_ofPred_eq, b.coord_apply_eq] at this
  norm_num at this

private lemma measurableSet_cell (c : Fin 4) : MeasurableSet (cell b c) := by
  have hm (i : Fin 3) : Measurable (b.coord i) :=
    (b.coord i).continuous_of_finiteDimensional.measurable
  have hle (i : Fin 3) (a : ℝ) : MeasurableSet {x | a ≤ b.coord i x} :=
    measurableSet_le measurable_const (hm i)
  have hge (i : Fin 3) (a : ℝ) : MeasurableSet {x | b.coord i x ≤ a} :=
    measurableSet_le (hm i) measurable_const
  fin_cases c <;> first
    | exact (hle 0 _).inter ((hle 1 _).inter (hle 2 _))
    | exact (hge 0 _).inter ((hge 1 _).inter (hge 2 _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The midpoint triangles tile the triangle**, up to their shared edges. -/
lemma iUnion_cell : ⋃ c, cell b c = convexHull ℝ (range b) := by
  ext x
  rw [b.convexHull_eq_nonneg_coord, mem_iUnion]
  change _ ↔ ∀ i, 0 ≤ b.coord i x
  have forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [forall_fin_three]
  have hs : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
    have := b.sum_coord_apply_eq_one x
    rwa [Fin.sum_univ_three] at this
  constructor
  · rintro ⟨c, hc⟩
    fin_cases c <;> simp only [cell] at hc <;> simp at hc <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2⟩
    by_cases k0 : 2⁻¹ ≤ b.coord 0 x
    · exact ⟨0, by simpa [cell] using ⟨k0, h1, h2⟩⟩
    by_cases k1 : 2⁻¹ ≤ b.coord 1 x
    · exact ⟨1, by simpa [cell] using ⟨h0, k1, h2⟩⟩
    by_cases k2 : 2⁻¹ ≤ b.coord 2 x
    · exact ⟨2, by simpa [cell] using ⟨h0, h1, k2⟩⟩
    exact ⟨3, by simpa [cell] using ⟨(not_le.1 k0).le, (not_le.1 k1).le, (not_le.1 k2).le⟩⟩

private lemma pairwise_aeDisjoint_cell : Pairwise (Function.onFun (AEDisjoint μ) (cell b)) := by
  have coord_sum (x : E) : b.coord 0 x + b.coord 1 x + b.coord 2 x = 1 := by
    have := b.sum_coord_apply_eq_one x
    rwa [Fin.sum_univ_three] at this
  intro c d hcd
  fin_cases c <;> fin_cases d <;> simp at hcd <;>
    first
    | exact aeDisjoint_cell μ b 0 fun x hc hd ↦ by
        simp [cell] at hc hd; have := coord_sum x; linarith
    | exact aeDisjoint_cell μ b 1 fun x hc hd ↦ by
        simp [cell] at hc hd; have := coord_sum x; linarith
    | exact aeDisjoint_cell μ b 2 fun x hc hd ↦ by
        simp [cell] at hc hd; have := coord_sum x; linarith

/-! ### Self-similarity -/

/-- The translations of the midpoint maps `y ↦ shift c + ½ (flip c) y`. -/
noncomputable def shift (c : Fin 4) : E := (2 : ℝ)⁻¹ • centre b c

/-- Their signs: the middle triangle is the reflected copy. -/
def flip : Fin 4 → ℤˣ := ![1, 1, 1, -1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma piece_eq (c : Fin 4) :
    (fun y ↦ shift b c + (2 : ℝ)⁻¹ • sgn (flip c) • y) = piece b c := by
  funext y
  fin_cases c <;>
    simp [shift, flip, piece, centre, ratio, sgn, AffineMap.homothety_apply] <;> module

/-- Each midpoint triangle has a quarter of the area. -/
private lemma measure_cell (hb : ∑ j, b j = 0) (c : Fin 4) :
    μ (cell b c) = 4⁻¹ * μ (convexHull ℝ (range b)) := by
  have finrank_eq_two : Module.finrank ℝ E = 2 := by
    have := b.card_eq_finrank_add_one
    simp only [Fintype.card_fin] at this
    omega
  rw [← image_piece b hb c, piece, AffineEquiv.coe_homothetyUnitsMulHom_apply,
    Measure.addHaar_image_homothety, finrank_eq_two]
  congr 1
  rw [show |(ratio c : ℝ) ^ 2| = 4⁻¹ by fin_cases c <;> norm_num [ratio],
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- **The uniform law on a triangle is self-similar**: it is the average of its images under the
four midpoint homotheties, with ratio `1/2` and the middle copy reflected. -/
theorem isSelfSimilar (hb : ∑ j, b j = 0) :
    IsSelfSimilar (μ[|convexHull ℝ (range b)]) (shift b) flip 2⁻¹ := by
  unfold IsSelfSimilar
  simp_rw [piece_eq b, map_affineEquiv_cond_addHaar, image_piece b hb]
  have hres : μ.restrict (convexHull ℝ (range b)) = ∑ c, μ.restrict (cell b c) := by
    rw [← iUnion_cell b, Measure.restrict_iUnion_ae (pairwise_aeDisjoint_cell μ b)
      fun c ↦ (measurableSet_cell b c).nullMeasurableSet, Measure.sum_fintype]
  simp only [ProbabilityTheory.cond, measure_cell μ b hb]
  rw [hres, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_inv, ← mul_assoc]
  simp [ENNReal.inv_mul_cancel]

/-! ### Mixing tables -/

/-- Integer coordinates of the centres `2 · shift c` against `b 1`, `b 2`. -/
def vtx : Fin 4 → ℤ × ℤ := ![(-1, -1), (1, 0), (0, 1), (0, 0)]

/-- The signs `flip` as integers. -/
def flipZ : Fin 4 → ℤ := ![1, 1, 1, -1]

/-- Integer coordinates of the two-level centres, scaled by `4`. -/
def tz (k : Fin 4 × Fin 4) : ℤ × ℤ := 2 • vtx k.1 + flipZ k.1 • vtx k.2

/-- The two-level cell `(c, d)` numbered `k = 4 c + d`. -/
def cellOf (k : ℕ) : Fin 4 × Fin 4 := (Fin.ofNat 4 (k / 4), Fin.ofNat 4 k)

/-- The canonical sign pattern, as integers. -/
def canonZ (p i : ℕ) : ℤ := if i < p then 1 else -1

/-- **The checks on a mixing table** for `n` points with `p` pluses: total weight `D`, each
coordinate on each of the `16` cells with weight `D / 16`, and every choice centred. -/
abbrev TableOK (n p : ℕ) (L : List (ℕ × (Fin n → ℕ))) (D : ℕ) : Prop :=
  (L.map Prod.fst).sum = D ∧ D ≠ 0 ∧
    (∀ i c, (((L.map fun e ↦ (e.1, fun i ↦ cellOf (e.2 i))).filter fun e ↦ e.2 i = c).map
      Prod.fst).sum * 16 = D) ∧
    ∀ e ∈ L, ∑ i : Fin n, canonZ p i • tz (cellOf (e.2 i)) = 0

/-- Integer vectors against `b 1`, `b 2`. -/
noncomputable def vecZ : ℤ × ℤ →+ E := (zmultiplesHom E (b 1)).coprod (zmultiplesHom E (b 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma centre_eq (hb : ∑ j, b j = 0) (c : Fin 4) : centre b c = vecZ b (vtx c) := by
  have h0 : b 0 = -b 1 - b 2 :=
    eq_of_sub_eq_zero (by rw [Fin.sum_univ_three] at hb; rw [← hb]; abel)
  fin_cases c <;> simp [centre, vecZ, vtx, h0, sub_eq_add_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shift_two (hb : ∑ j, b j = 0) (k : Fin 4 × Fin 4) :
    shift b k.1 + (2 : ℝ)⁻¹ • sgn (flip k.1) • shift b k.2 = (4 : ℝ)⁻¹ • vecZ b (tz k) := by
  obtain ⟨c, d⟩ := k
  have hs : sgn (flip c) = flipZ c := by fin_cases c <;> simp [flip, flipZ, sgn]
  simp only [shift, centre_eq b hb, tz, map_add, map_zsmul, map_nsmul, hs,
    ← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **A checked table is a mixing scheme** for the two-level midpoint cells. -/
theorem hasScheme_of_tableOK (hb : ∑ j, b j = 0) {n p : ℕ} {L : List (ℕ × (Fin n → ℕ))} {D : ℕ}
    (h : TableOK n p L D) :
    HasScheme (fun k : Fin 4 × Fin 4 ↦ shift b k.1 + (2 : ℝ)⁻¹ • sgn (flip k.1) • shift b k.2)
      (canon n p) := by
  obtain ⟨hsum, hD, hmarg, hcent⟩ := h
  refine hasScheme_of_table _ D 16 (by simp) (by rw [List.map_map]; exact hsum) hD hmarg ?_
  intro e he
  obtain ⟨e, heL, rfl⟩ := List.mem_map.1 he
  have hσ (i : Fin n) : sgn (canon n p i) = canonZ p i := by
    unfold canon canonZ; split_ifs <;> simp [sgn]
  simp only [shift_two b hb, hσ]
  have (i : Fin n) : ((canonZ p i : ℤ) : ℝ) • (4 : ℝ)⁻¹ • vecZ b (tz (cellOf (e.2 i))) =
      (4 : ℝ)⁻¹ • vecZ b (canonZ p i • tz (cellOf (e.2 i))) := by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
  simp only [this, ← Finset.smul_sum, ← map_sum]
  rw [hcent e heL, map_zero, smul_zero]

/-- Mixing tables for 4 points: for `p` pluses, the weighted choices of two-level cells
`k = 4 c + d` of the points. -/
def table4 : ℕ → List (ℕ × (Fin 4 → ℕ))
  | 0 =>
    [(2, ![0, 5, 15, 10]), (1, ![0, 12, 11, 7]), (2, ![1, 4, 10, 15]), (1, ![1, 6, 9, 2]),
    (1, ![2, 2, 5, 9]), (2, ![2, 9, 1, 6]), (2, ![3, 11, 6, 14]), (1, ![3, 12, 7, 8]),
    (1, ![4, 1, 10, 15]), (1, ![4, 1, 15, 10]), (1, ![4, 13, 13, 12]), (2, ![5, 2, 2, 9]),
    (1, ![5, 9, 2, 2]), (1, ![6, 1, 9, 2]), (1, ![6, 11, 3, 14]), (1, ![6, 14, 11, 3]),
    (2, ![7, 8, 14, 13]), (1, ![7, 12, 3, 8]), (2, ![8, 3, 12, 7]), (1, ![8, 5, 9, 0]),
    (3, ![9, 0, 8, 5]), (3, ![10, 15, 4, 1]), (1, ![11, 3, 14, 6]), (1, ![11, 7, 0, 12]),
    (1, ![11, 14, 6, 3]), (2, ![12, 7, 0, 11]), (1, ![12, 13, 13, 4]), (1, ![13, 4, 13, 12]),
    (1, ![13, 13, 12, 4]), (1, ![13, 14, 7, 8]), (1, ![14, 6, 3, 11]), (1, ![14, 6, 11, 3]),
    (1, ![14, 8, 7, 13]), (1, ![15, 10, 1, 4]), (2, ![15, 10, 5, 0])]
  | 1 =>
    [(2, ![0, 4, 0, 8]), (2, ![1, 2, 1, 6]), (2, ![2, 0, 10, 4]), (1, ![3, 1, 12, 2]),
    (1, ![3, 15, 3, 15]), (1, ![4, 7, 13, 14]), (1, ![4, 7, 14, 13]), (1, ![5, 1, 5, 9]),
    (1, ![5, 14, 12, 7]), (1, ![6, 5, 2, 9]), (1, ![6, 12, 14, 12]), (2, ![7, 6, 6, 3]),
    (1, ![8, 13, 11, 14]), (1, ![8, 14, 11, 13]), (2, ![9, 9, 9, 1]), (2, ![10, 8, 4, 10]),
    (1, ![11, 11, 15, 15]), (1, ![11, 15, 15, 11]), (1, ![12, 5, 2, 11]), (1, ![12, 11, 5, 2]),
    (2, ![13, 10, 7, 0]), (2, ![14, 3, 8, 5]), (1, ![15, 12, 3, 12]), (1, ![15, 13, 13, 7])]
  | 2 =>
    [(1, ![0, 7, 4, 3]), (1, ![0, 10, 8, 2]), (1, ![1, 9, 1, 9]), (1, ![1, 11, 3, 9]),
    (1, ![2, 12, 13, 15]), (1, ![2, 14, 0, 12]), (1, ![3, 0, 3, 0]), (1, ![3, 10, 11, 2]),
    (1, ![4, 4, 1, 5]), (1, ![4, 4, 5, 1]), (1, ![5, 5, 5, 5]), (1, ![5, 11, 12, 6]),
    (1, ![6, 2, 8, 4]), (1, ![6, 7, 6, 7]), (1, ![7, 0, 7, 0]), (1, ![7, 15, 7, 15]),
    (1, ![8, 6, 4, 10]), (1, ![8, 6, 10, 4]), (1, ![9, 1, 9, 1]), (1, ![9, 13, 14, 10]),
    (2, ![10, 3, 2, 11]), (1, ![11, 1, 9, 3]), (1, ![11, 5, 12, 6]), (1, ![12, 12, 11, 7]),
    (1, ![12, 15, 6, 13]), (1, ![13, 9, 10, 14]), (1, ![13, 13, 13, 13]), (1, ![14, 2, 0, 12]),
    (1, ![14, 14, 14, 14]), (2, ![15, 8, 15, 8])]
  | 3 =>
    [(3, ![0, 6, 10, 8]), (3, ![0, 8, 4, 0]), (1, ![0, 9, 4, 1]), (3, ![1, 6, 11, 12]),
    (2, ![1, 9, 7, 7]), (2, ![1, 11, 6, 12]), (1, ![2, 1, 9, 2]), (2, ![2, 5, 9, 6]),
    (4, ![2, 13, 5, 14]), (3, ![3, 7, 11, 15]), (2, ![3, 11, 7, 15]), (2, ![3, 12, 7, 4]),
    (2, ![4, 8, 0, 0]), (2, ![4, 8, 5, 5]), (3, ![4, 13, 10, 11]), (2, ![5, 2, 9, 6]),
    (3, ![5, 3, 8, 14]), (2, ![5, 9, 2, 6]), (1, ![6, 0, 8, 2]), (1, ![6, 1, 11, 12]),
    (4, ![6, 4, 15, 5]), (1, ![6, 15, 4, 5]), (2, ![7, 3, 12, 4]), (5, ![7, 10, 0, 13]),
    (5, ![8, 0, 6, 2]), (2, ![8, 10, 4, 10]), (1, ![9, 1, 9, 9]), (1, ![9, 2, 5, 6]),
    (2, ![9, 9, 2, 10]), (3, ![9, 15, 15, 9]), (1, ![10, 0, 7, 13]), (3, ![10, 1, 12, 11]),
    (3, ![10, 4, 8, 10]), (5, ![11, 5, 1, 7]), (1, ![11, 6, 1, 12]), (1, ![11, 7, 3, 15]),
    (1, ![12, 1, 10, 11]), (2, ![12, 3, 3, 0]), (3, ![12, 7, 3, 4]), (1, ![12, 12, 3, 15]),
    (4, ![13, 12, 13, 8]), (3, ![13, 14, 14, 1]), (2, ![14, 11, 12, 9]), (3, ![14, 14, 13, 1]),
    (2, ![14, 15, 2, 3]), (4, ![15, 2, 14, 3]), (1, ![15, 11, 1, 13]), (1, ![15, 14, 2, 3]),
    (1, ![15, 15, 9, 9])]
  | 4 =>
    [(2, ![0, 5, 15, 10]), (1, ![0, 12, 11, 7]), (2, ![1, 4, 10, 15]), (1, ![1, 6, 9, 2]),
    (1, ![2, 2, 5, 9]), (2, ![2, 9, 1, 6]), (2, ![3, 11, 6, 14]), (1, ![3, 12, 7, 8]),
    (1, ![4, 1, 10, 15]), (1, ![4, 1, 15, 10]), (1, ![4, 13, 13, 12]), (2, ![5, 2, 2, 9]),
    (1, ![5, 9, 2, 2]), (1, ![6, 1, 9, 2]), (1, ![6, 11, 3, 14]), (1, ![6, 14, 11, 3]),
    (2, ![7, 8, 14, 13]), (1, ![7, 12, 3, 8]), (2, ![8, 3, 12, 7]), (1, ![8, 5, 9, 0]),
    (3, ![9, 0, 8, 5]), (3, ![10, 15, 4, 1]), (1, ![11, 3, 14, 6]), (1, ![11, 7, 0, 12]),
    (1, ![11, 14, 6, 3]), (2, ![12, 7, 0, 11]), (1, ![12, 13, 13, 4]), (1, ![13, 4, 13, 12]),
    (1, ![13, 13, 12, 4]), (1, ![13, 14, 7, 8]), (1, ![14, 6, 3, 11]), (1, ![14, 6, 11, 3]),
    (1, ![14, 8, 7, 13]), (1, ![15, 10, 1, 4]), (2, ![15, 10, 5, 0])]
  | _ => []

/-- The total weights of the tables for 4 points. -/
def denom4 : ℕ → ℕ
  | 0 => 48
  | 1 => 32
  | 2 => 32
  | 3 => 112
  | 4 => 48
  | _ => 0

/-- Mixing tables for 5 points: for `p` pluses, the weighted choices of two-level cells
`k = 4 c + d` of the points. -/
def table5 : ℕ → List (ℕ × (Fin 5 → ℕ))
  | 0 =>
    [(7482, ![0, 2, 10, 5, 6]), (147, ![0, 5, 6, 8, 8]), (3106, ![0, 5, 10, 6, 2]),
    (2881, ![0, 8, 8, 5, 6]), (7984, ![0, 15, 9, 9, 4]), (7136, ![1, 2, 12, 12, 12]),
    (11180, ![1, 7, 14, 13, 10]), (3284, ![1, 13, 13, 11, 5]), (5415, ![2, 10, 6, 5, 0]),
    (2569, ![2, 12, 14, 9, 14]), (13616, ![2, 15, 9, 15, 4]), (4163, ![3, 3, 6, 10, 7]),
    (1237, ![3, 3, 7, 6, 10]), (2363, ![3, 5, 3, 12, 10]), (3156, ![3, 7, 10, 4, 13]),
    (1800, ![3, 10, 3, 7, 6]), (7644, ![3, 10, 4, 7, 13]), (1237, ![3, 12, 5, 3, 10]),
    (7726, ![4, 8, 11, 14, 14]), (7599, ![4, 9, 15, 2, 15]), (6275, ![4, 14, 14, 8, 11]),
    (2734, ![5, 0, 8, 6, 8]), (2745, ![5, 0, 10, 6, 2]), (6741, ![5, 10, 2, 6, 0]),
    (9380, ![5, 13, 1, 11, 13]), (3311, ![6, 0, 2, 5, 10]), (7296, ![6, 3, 7, 10, 3]),
    (10993, ![6, 8, 5, 0, 8]), (6348, ![7, 1, 1, 11, 11]), (8904, ![7, 3, 6, 10, 3]),
    (1237, ![7, 6, 3, 10, 3]), (4163, ![7, 6, 10, 3, 3]), (948, ![7, 13, 10, 14, 1]),
    (5037, ![8, 5, 0, 6, 8]), (7008, ![8, 5, 8, 0, 6]), (7264, ![8, 7, 0, 12, 12]),
    (2291, ![8, 14, 11, 4, 14]), (6753, ![9, 0, 4, 15, 9]), (5600, ![9, 2, 15, 4, 15]),
    (2217, ![9, 9, 4, 0, 15]), (1231, ![9, 9, 4, 15, 0]), (5799, ![9, 14, 12, 2, 14]),
    (2511, ![10, 0, 6, 5, 2]), (1382, ![10, 2, 5, 0, 6]), (1047, ![10, 5, 0, 2, 6]),
    (460, ![10, 5, 6, 2, 0]), (16200, ![10, 6, 3, 3, 7]), (11583, ![11, 1, 11, 7, 1]),
    (1420, ![11, 5, 13, 1, 13]), (69, ![11, 11, 7, 1, 1]), (7988, ![11, 13, 5, 13, 1]),
    (540, ![11, 14, 4, 14, 8]), (2973, ![12, 0, 7, 8, 12]), (573, ![12, 0, 12, 7, 8]),
    (1397, ![12, 1, 12, 12, 2]), (1237, ![12, 12, 0, 8, 7]), (3440, ![12, 12, 1, 12, 2]),
    (4227, ![12, 12, 2, 1, 12]), (7753, ![12, 12, 7, 8, 0]), (2272, ![13, 1, 7, 14, 10]),
    (1012, ![13, 5, 13, 11, 1]), (2432, ![13, 11, 1, 13, 5]), (15884, ![13, 11, 13, 1, 5]),
    (8977, ![14, 4, 8, 14, 11]), (1576, ![14, 4, 14, 11, 8]), (3215, ![14, 11, 4, 8, 14]),
    (1137, ![14, 12, 2, 14, 9]), (6695, ![14, 14, 12, 2, 9]), (2646, ![15, 4, 0, 9, 9]),
    (8401, ![15, 4, 15, 9, 2]), (4369, ![15, 9, 0, 4, 9]), (6184, ![15, 9, 2, 4, 15])]
  | 1 =>
    [(23, ![0, 0, 7, 13, 13]), (9, ![0, 0, 13, 7, 13]), (22, ![0, 6, 8, 1, 0]),
    (6, ![1, 4, 6, 2, 2]), (26, ![1, 5, 11, 3, 3]), (8, ![1, 6, 2, 4, 2]), (12, ![1, 8, 2, 1, 5]),
    (2, ![1, 12, 12, 0, 14]), (4, ![2, 0, 15, 9, 15]), (24, ![2, 3, 3, 9, 12]),
    (2, ![2, 9, 3, 3, 12]), (24, ![2, 15, 0, 15, 9]), (11, ![3, 1, 11, 15, 1]),
    (2, ![3, 1, 15, 1, 11]), (11, ![3, 4, 8, 1, 13]), (11, ![3, 8, 13, 4, 1]),
    (13, ![3, 15, 1, 11, 1]), (6, ![3, 15, 15, 12, 0]), (7, ![4, 1, 7, 11, 14]),
    (15, ![4, 1, 11, 7, 14]), (6, ![4, 1, 14, 11, 7]), (26, ![4, 14, 1, 7, 11]),
    (1, ![5, 4, 15, 8, 5]), (15, ![5, 5, 15, 4, 8]), (5, ![5, 7, 6, 13, 14]),
    (7, ![5, 7, 14, 6, 13]), (24, ![5, 13, 7, 14, 6]), (2, ![5, 15, 8, 4, 5]),
    (13, ![6, 1, 5, 15, 10]), (6, ![6, 10, 1, 15, 5]), (7, ![6, 10, 15, 1, 5]),
    (19, ![6, 10, 15, 5, 1]), (9, ![6, 15, 1, 5, 10]), (18, ![7, 2, 6, 6, 14]),
    (10, ![7, 2, 6, 14, 6]), (15, ![7, 6, 6, 14, 2]), (7, ![7, 6, 14, 6, 2]),
    (4, ![7, 7, 3, 7, 11]), (18, ![8, 9, 9, 0, 15]), (7, ![8, 13, 14, 10, 14]),
    (3, ![8, 13, 14, 14, 10]), (2, ![8, 14, 10, 14, 13]), (24, ![8, 14, 14, 13, 10]),
    (26, ![9, 3, 12, 12, 9]), (4, ![9, 9, 12, 3, 12]), (24, ![9, 12, 3, 9, 12]),
    (26, ![10, 2, 10, 5, 8]), (5, ![10, 5, 8, 2, 10]), (8, ![10, 5, 10, 2, 8]),
    (11, ![10, 8, 2, 10, 5]), (1, ![10, 10, 2, 8, 5]), (3, ![10, 10, 5, 2, 8]),
    (2, ![11, 4, 9, 13, 8]), (4, ![11, 4, 13, 8, 9]), (30, ![11, 9, 13, 8, 4]),
    (18, ![11, 10, 4, 12, 2]), (2, ![12, 6, 2, 6, 13]), (32, ![12, 7, 9, 2, 15]),
    (20, ![12, 13, 2, 6, 6]), (20, ![13, 8, 5, 0, 11]), (18, ![13, 11, 5, 8, 0]),
    (14, ![13, 11, 8, 0, 5]), (2, ![13, 14, 9, 9, 0]), (18, ![14, 0, 10, 4, 7]),
    (30, ![14, 4, 0, 10, 7]), (6, ![14, 7, 4, 10, 0]), (2, ![15, 3, 4, 12, 11]),
    (2, ![15, 3, 11, 12, 4]), (22, ![15, 11, 12, 3, 4]), (28, ![15, 12, 4, 11, 3])]
  | 2 =>
    [(145, ![0, 0, 3, 3, 3]), (132, ![0, 1, 0, 6, 0]), (140, ![0, 1, 6, 0, 0]),
    (83, ![0, 11, 9, 3, 2]), (338, ![1, 0, 0, 0, 6]), (60, ![1, 2, 8, 1, 1]),
    (65, ![1, 7, 15, 1, 7]), (37, ![1, 12, 5, 13, 2]), (107, ![2, 3, 3, 15, 2]),
    (95, ![2, 4, 15, 1, 15]), (298, ![2, 9, 2, 10, 4]), (77, ![3, 2, 3, 2, 15]),
    (61, ![3, 2, 3, 15, 2]), (105, ![3, 2, 15, 2, 3]), (123, ![3, 6, 1, 14, 9]),
    (134, ![3, 6, 9, 14, 1]), (125, ![4, 9, 12, 12, 14]), (192, ![4, 15, 1, 5, 8]),
    (183, ![4, 15, 5, 1, 8]), (235, ![5, 8, 7, 13, 12]), (76, ![5, 12, 7, 6, 15]),
    (112, ![5, 12, 7, 15, 6]), (77, ![5, 13, 6, 7, 2]), (50, ![6, 3, 1, 14, 9]),
    (97, ![6, 3, 9, 1, 14]), (26, ![6, 3, 14, 9, 1]), (70, ![6, 4, 1, 9, 5]),
    (147, ![6, 10, 4, 9, 10]), (110, ![6, 15, 8, 5, 15]), (65, ![7, 1, 1, 7, 15]),
    (159, ![7, 7, 12, 5, 14]), (276, ![7, 7, 14, 12, 5]), (30, ![8, 4, 10, 5, 0]),
    (44, ![8, 5, 7, 12, 13]), (191, ![8, 5, 12, 13, 7]), (235, ![8, 5, 13, 7, 12]),
    (42, ![9, 2, 4, 10, 2]), (79, ![9, 2, 10, 2, 4]), (76, ![9, 2, 10, 4, 2]),
    (25, ![9, 4, 12, 12, 14]), (20, ![9, 14, 7, 15, 8]), (200, ![9, 14, 8, 15, 7]),
    (31, ![9, 14, 15, 7, 8]), (27, ![9, 14, 15, 8, 7]), (243, ![10, 6, 10, 4, 9]),
    (160, ![10, 10, 15, 10, 10]), (38, ![10, 11, 8, 11, 9]), (59, ![10, 11, 11, 9, 8]),
    (17, ![11, 0, 9, 3, 2]), (147, ![11, 10, 9, 8, 11]), (46, ![11, 10, 11, 8, 9]),
    (164, ![11, 12, 11, 6, 13]), (111, ![11, 12, 13, 6, 11]), (15, ![11, 15, 8, 7, 8]),
    (9, ![12, 1, 2, 5, 13]), (154, ![12, 1, 13, 2, 5]), (17, ![12, 5, 15, 6, 7]),
    (283, ![12, 11, 6, 11, 13]), (37, ![12, 11, 11, 13, 6]), (13, ![13, 5, 7, 2, 6]),
    (193, ![13, 8, 2, 14, 10]), (72, ![13, 8, 10, 2, 14]), (28, ![13, 14, 4, 3, 11]),
    (13, ![13, 14, 11, 3, 4]), (181, ![13, 14, 11, 4, 3]), (77, ![14, 9, 8, 7, 15]),
    (30, ![14, 13, 0, 12, 12]), (110, ![14, 13, 3, 11, 4]), (214, ![14, 13, 4, 3, 11]),
    (69, ![14, 13, 4, 11, 3]), (22, ![15, 3, 9, 0, 14]), (198, ![15, 3, 14, 9, 0]),
    (280, ![15, 4, 5, 8, 1])]
  | 3 =>
    [(1653, ![0, 1, 10, 2, 2]), (777, ![0, 6, 5, 4, 4]), (1219, ![0, 10, 1, 2, 2]),
    (1324, ![0, 13, 15, 0, 13]), (822, ![0, 13, 15, 13, 0]), (1690, ![1, 10, 0, 2, 2]),
    (4105, ![1, 12, 3, 3, 14]), (881, ![2, 6, 8, 1, 10]), (2710, ![2, 8, 6, 10, 1]),
    (2204, ![2, 15, 7, 13, 4]), (1690, ![3, 1, 12, 3, 14]), (2452, ![3, 1, 12, 14, 3]),
    (1107, ![3, 10, 5, 12, 15]), (280, ![3, 12, 1, 14, 3]), (266, ![3, 13, 5, 7, 3]),
    (271, ![4, 2, 6, 5, 2]), (4817, ![4, 4, 11, 15, 7]), (707, ![4, 12, 12, 12, 7]),
    (2814, ![5, 0, 6, 4, 4]), (4, ![5, 4, 11, 12, 5]), (2977, ![5, 9, 2, 6, 15]),
    (266, ![6, 0, 9, 1, 9]), (1083, ![6, 2, 4, 2, 5]), (812, ![6, 2, 4, 5, 2]),
    (2083, ![6, 2, 8, 1, 10]), (297, ![6, 2, 8, 10, 1]), (266, ![6, 13, 8, 14, 10]),
    (271, ![6, 14, 0, 0, 7]), (717, ![6, 14, 0, 7, 0]), (456, ![7, 7, 7, 5, 5]),
    (1100, ![7, 8, 10, 9, 11]), (1985, ![7, 8, 10, 11, 9]), (1159, ![7, 9, 14, 7, 12]),
    (171, ![7, 14, 3, 0, 5]), (924, ![7, 15, 9, 6, 12]), (2788, ![8, 6, 2, 10, 1]),
    (171, ![8, 7, 8, 13, 9]), (1057, ![8, 7, 10, 11, 9]), (1779, ![8, 10, 7, 11, 9]),
    (2565, ![9, 0, 9, 1, 10]), (899, ![9, 2, 5, 15, 6]), (974, ![9, 3, 11, 11, 13]),
    (1357, ![9, 7, 15, 6, 12]), (150, ![10, 0, 1, 2, 2]), (79, ![10, 3, 5, 15, 12]),
    (334, ![10, 5, 3, 12, 15]), (2292, ![10, 5, 15, 9, 6]), (2097, ![10, 7, 8, 9, 11]),
    (537, ![10, 15, 5, 6, 9]), (306, ![10, 15, 5, 9, 6]), (1413, ![11, 3, 9, 13, 11]),
    (28, ![11, 4, 4, 7, 15]), (3169, ![11, 5, 4, 12, 5]), (1185, ![11, 9, 3, 13, 11]),
    (2797, ![12, 3, 1, 14, 3]), (946, ![12, 4, 12, 7, 12]), (1349, ![12, 6, 1, 7, 15]),
    (703, ![12, 12, 4, 7, 12]), (5795, ![13, 11, 13, 8, 8]), (532, ![14, 3, 7, 0, 5]),
    (627, ![14, 7, 9, 7, 12]), (380, ![14, 14, 14, 0, 5]), (4256, ![14, 14, 14, 5, 0]),
    (350, ![15, 2, 7, 4, 13]), (30, ![15, 7, 2, 4, 13]), (474, ![15, 9, 7, 12, 6]),
    (3117, ![15, 13, 0, 0, 13]), (1824, ![15, 15, 5, 4, 6])]
  | 4 =>
    [(21, ![0, 6, 9, 10, 10]), (63, ![0, 6, 14, 9, 14]), (126, ![0, 7, 11, 11, 8]),
    (4, ![1, 1, 10, 14, 3]), (48, ![1, 5, 10, 8, 9]), (78, ![1, 9, 1, 12, 14]),
    (50, ![1, 10, 14, 1, 3]), (30, ![1, 14, 1, 10, 3]), (48, ![2, 0, 5, 8, 0]),
    (30, ![2, 0, 8, 5, 0]), (66, ![2, 5, 0, 8, 0]), (66, ![2, 15, 15, 5, 4]),
    (6, ![3, 3, 9, 12, 2]), (97, ![3, 3, 12, 9, 2]), (12, ![3, 7, 11, 2, 2]),
    (35, ![3, 8, 9, 6, 11]), (60, ![3, 12, 8, 7, 15]), (7, ![4, 2, 13, 9, 13]),
    (84, ![4, 4, 10, 2, 15]), (16, ![4, 11, 7, 14, 5]), (7, ![4, 11, 14, 7, 5]),
    (96, ![4, 15, 15, 10, 9]), (3, ![5, 0, 1, 10, 1]), (33, ![5, 0, 10, 1, 1]),
    (60, ![5, 1, 0, 10, 1]), (114, ![5, 11, 4, 2, 7]), (6, ![6, 4, 11, 1, 7]),
    (72, ![6, 7, 13, 13, 6]), (132, ![6, 8, 9, 3, 11]), (24, ![7, 2, 6, 15, 7]),
    (48, ![7, 2, 15, 6, 7]), (6, ![7, 11, 11, 0, 8]), (37, ![7, 11, 14, 4, 5]),
    (95, ![7, 13, 6, 13, 6]), (66, ![8, 0, 2, 5, 0]), (48, ![8, 2, 5, 8, 8]),
    (43, ![8, 6, 3, 9, 11]), (53, ![8, 12, 3, 7, 15]), (14, ![9, 0, 10, 6, 10]),
    (23, ![9, 2, 13, 4, 13]), (90, ![9, 4, 8, 14, 12]), (53, ![9, 6, 14, 0, 14]),
    (30, ![9, 8, 4, 14, 12]), (5, ![10, 1, 1, 14, 3]), (114, ![10, 1, 5, 0, 1]),
    (84, ![10, 9, 0, 6, 10]), (7, ![10, 9, 6, 0, 10]), (60, ![11, 2, 3, 7, 2]),
    (30, ![11, 11, 7, 0, 8]), (120, ![11, 14, 7, 4, 5]), (24, ![12, 3, 13, 15, 2]),
    (13, ![12, 8, 7, 3, 15]), (11, ![12, 9, 3, 3, 2]), (43, ![12, 12, 3, 13, 13]),
    (54, ![12, 12, 13, 3, 13]), (5, ![12, 13, 7, 14, 7]), (60, ![12, 14, 11, 14, 12]),
    (83, ![13, 3, 12, 12, 13]), (30, ![13, 6, 13, 7, 6]), (84, ![13, 13, 6, 11, 10]),
    (13, ![13, 13, 7, 6, 6]), (16, ![14, 0, 9, 6, 14]), (27, ![14, 1, 10, 1, 3]),
    (30, ![14, 4, 12, 12, 5]), (30, ![14, 9, 8, 4, 12]), (94, ![14, 10, 1, 1, 3]),
    (13, ![14, 13, 7, 12, 7]), (96, ![15, 5, 2, 15, 4]), (66, ![15, 10, 4, 15, 9]),
    (48, ![15, 15, 2, 5, 4])]
  | 5 =>
    [(7482, ![0, 2, 10, 5, 6]), (147, ![0, 5, 6, 8, 8]), (3106, ![0, 5, 10, 6, 2]),
    (2881, ![0, 8, 8, 5, 6]), (7984, ![0, 15, 9, 9, 4]), (7136, ![1, 2, 12, 12, 12]),
    (11180, ![1, 7, 14, 13, 10]), (3284, ![1, 13, 13, 11, 5]), (5415, ![2, 10, 6, 5, 0]),
    (2569, ![2, 12, 14, 9, 14]), (13616, ![2, 15, 9, 15, 4]), (4163, ![3, 3, 6, 10, 7]),
    (1237, ![3, 3, 7, 6, 10]), (2363, ![3, 5, 3, 12, 10]), (3156, ![3, 7, 10, 4, 13]),
    (1800, ![3, 10, 3, 7, 6]), (7644, ![3, 10, 4, 7, 13]), (1237, ![3, 12, 5, 3, 10]),
    (7726, ![4, 8, 11, 14, 14]), (7599, ![4, 9, 15, 2, 15]), (6275, ![4, 14, 14, 8, 11]),
    (2734, ![5, 0, 8, 6, 8]), (2745, ![5, 0, 10, 6, 2]), (6741, ![5, 10, 2, 6, 0]),
    (9380, ![5, 13, 1, 11, 13]), (3311, ![6, 0, 2, 5, 10]), (7296, ![6, 3, 7, 10, 3]),
    (10993, ![6, 8, 5, 0, 8]), (6348, ![7, 1, 1, 11, 11]), (8904, ![7, 3, 6, 10, 3]),
    (1237, ![7, 6, 3, 10, 3]), (4163, ![7, 6, 10, 3, 3]), (948, ![7, 13, 10, 14, 1]),
    (5037, ![8, 5, 0, 6, 8]), (7008, ![8, 5, 8, 0, 6]), (7264, ![8, 7, 0, 12, 12]),
    (2291, ![8, 14, 11, 4, 14]), (6753, ![9, 0, 4, 15, 9]), (5600, ![9, 2, 15, 4, 15]),
    (2217, ![9, 9, 4, 0, 15]), (1231, ![9, 9, 4, 15, 0]), (5799, ![9, 14, 12, 2, 14]),
    (2511, ![10, 0, 6, 5, 2]), (1382, ![10, 2, 5, 0, 6]), (1047, ![10, 5, 0, 2, 6]),
    (460, ![10, 5, 6, 2, 0]), (16200, ![10, 6, 3, 3, 7]), (11583, ![11, 1, 11, 7, 1]),
    (1420, ![11, 5, 13, 1, 13]), (69, ![11, 11, 7, 1, 1]), (7988, ![11, 13, 5, 13, 1]),
    (540, ![11, 14, 4, 14, 8]), (2973, ![12, 0, 7, 8, 12]), (573, ![12, 0, 12, 7, 8]),
    (1397, ![12, 1, 12, 12, 2]), (1237, ![12, 12, 0, 8, 7]), (3440, ![12, 12, 1, 12, 2]),
    (4227, ![12, 12, 2, 1, 12]), (7753, ![12, 12, 7, 8, 0]), (2272, ![13, 1, 7, 14, 10]),
    (1012, ![13, 5, 13, 11, 1]), (2432, ![13, 11, 1, 13, 5]), (15884, ![13, 11, 13, 1, 5]),
    (8977, ![14, 4, 8, 14, 11]), (1576, ![14, 4, 14, 11, 8]), (3215, ![14, 11, 4, 8, 14]),
    (1137, ![14, 12, 2, 14, 9]), (6695, ![14, 14, 12, 2, 9]), (2646, ![15, 4, 0, 9, 9]),
    (8401, ![15, 4, 15, 9, 2]), (4369, ![15, 9, 0, 4, 9]), (6184, ![15, 9, 2, 4, 15])]
  | _ => []

/-- The total weights of the tables for 5 points. -/
def denom5 : ℕ → ℕ
  | 0 => 345600
  | 1 => 864
  | 2 => 8000
  | 3 => 92720
  | 4 => 3360
  | 5 => 345600
  | _ => 0

/-! ### Complete mixability -/

/-- **From the tables**: a centred triangle is `n`-completely mixable once every canonical sign
pattern has a checked table. -/
theorem completelyMixable_of_tables (hb : ∑ j, b j = 0) {n : ℕ}
    (tab : ℕ → List (ℕ × (Fin n → ℕ))) (den : ℕ → ℕ)
    (hok : ∀ p ≤ n, TableOK n p (tab p) (den p)) :
    CompletelyMixable n μ[|convexHull ℝ (range b)] := by
  have hT := (finite_range b).isCompact_convexHull (𝕜 := ℝ)
  have h0 : μ (convexHull ℝ (range b)) ≠ 0 :=
    ((isOpen_interior.measure_pos μ
      (interior_convexHull_nonempty_iff_affineSpan_eq_top.2 b.tot)).trans_le
        (measure_mono interior_subset)).ne'
  have := cond_isProbabilityMeasure_of_finite h0 hT.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hT.isBounded.exists_norm_le
  refine completelyMixable_of_hasScheme (isSelfSimilar μ b hb).iterate (by norm_num)
    (B := B) ?_ fun σ ↦ ?_
  · filter_upwards [ae_cond_mem hT.isClosed.measurableSet] with y hy using hB y hy
  · obtain ⟨p, hp, e, rfl⟩ := exists_canon_comp_equiv σ
    exact (hasScheme_of_tableOK b hb (hok p hp)).comp_equiv e

private theorem table4_ok : ∀ p ≤ 4, TableOK 4 p (table4 p) (denom4 p) := by decide +kernel

private theorem table5_ok : ∀ p ≤ 5, TableOK 5 p (table5 p) (denom5 p) := by decide +kernel

/-- A centred triangle is `n`-completely mixable for every `n ≥ 3`. -/
private theorem completelyMixable_of_sum_eq_zero (hb : ∑ j, b j = 0) {n : ℕ} (hn : 3 ≤ n) :
    CompletelyMixable n μ[|convexHull ℝ (range b)] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | rfl | h6
    · exact completelyMixable_simplex μ b
    · exact completelyMixable_of_tables μ b hb table4 denom4 table4_ok
    · exact completelyMixable_of_tables μ b hb table5 denom5 table5_ok
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      exact (ih m (by omega) (by omega)).add (completelyMixable_simplex μ b)

end TriangleMix

open TriangleMix in
/-- **The uniform law on a triangle is `n`-completely mixable for every `n ≥ 3`.** A triangle in a
plane `E` is the convex hull of an affine basis `b` indexed by `Fin 3`. -/
theorem completelyMixable_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : AffineBasis (Fin 3) ℝ E) {n : ℕ} (hn : 3 ≤ n) :
    CompletelyMixable n μ[|convexHull ℝ (range b)] := by
  -- every triangle is a translate of one with centroid `0`
  obtain ⟨b', τ, hb', himg⟩ : ∃ (b' : AffineBasis (Fin 3) ℝ E) (τ : E ≃ᵃ[ℝ] E),
      ∑ j, b' j = 0 ∧ τ '' convexHull ℝ (range b') = convexHull ℝ (range b) := by
    set g : E := (3 : ℝ)⁻¹ • ∑ j, b j
    set τ : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E g
    let b' : AffineBasis (Fin 3) ℝ E :=
      ⟨τ.symm ∘ b, b.ind.map' (τ.symm : E →ᵃ[ℝ] E) τ.symm.injective, by
        rw [range_comp]
        exact (τ.symm : E →ᵃ[ℝ] E).span_eq_top_of_surjective τ.symm.surjective b.tot⟩
    refine ⟨b', τ, ?_, ?_⟩
    · change ∑ j, τ.symm (b j) = 0
      simp only [τ, AffineEquiv.constVAdd_symm, AffineEquiv.constVAdd_apply, vadd_eq_add,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, g]
      module
    · change τ '' convexHull ℝ (range (τ.symm ∘ b)) = _
      rw [show (τ : E → E) = (τ : E →ᵃ[ℝ] E) from rfl, AffineMap.image_convexHull, range_comp,
        image_image]
      simp
  rw [← himg]
  exact (completelyMixable_of_sum_eq_zero μ b' hb' hn).cond_image_affineEquiv τ

end MathFinLib
