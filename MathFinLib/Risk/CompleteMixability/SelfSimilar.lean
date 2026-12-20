/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Risk.CompleteMixability
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Complete mixes of self-similar laws

A law `μ` on a normed space is *self-similar* when it is the average of its images under finitely
many maps `φ_c y = t_c + r (s_c y)`, `c ∈ ι`, with a common ratio `r` and signs `s_c = ±1`:
`μ = (1/|ι|) ∑_c μ ∘ φ_c⁻¹`. The uniform law on a triangle is one: the midpoint triangles are its
three corner copies and its reflected middle copy, each with ratio `1/2`.

Such a law, if bounded and with `|r| < 1`, is `n`-completely mixable as soon as, for every sign
pattern `σ : Fin n → ±1`, there is a *mixing scheme*: a law on the cells `a : Fin n → ι` whose
coordinates are each uniform on `ι` and under which the signed centres cancel,
`∑ᵢ σᵢ t_{aᵢ} = 0`. Place the `n` points in the cells `aᵢ` of their copies `σᵢ μ`, scale by `r`,
and recurse in the sign pattern of the chosen cells:
after `k` rounds the coordinates are exactly `σᵢ μ`-distributed, since each cell is chosen with
probability `1/|ι|`, while the sum is at most `|r|ᵏ` times its initial size, since the centres
cancel in each round. The couplings live on a fixed compact set, so they have a limit point
(Prokhorov), whose marginals are still `μ` and whose sum is `0` (portmanteau).

## Main definitions

* `SelfSimilarMix.IsSelfSimilar μ t s r`: the self-similarity identity.
* `SelfSimilarMix.approx`: the coupling after `k` rounds of the scheme.

## Main results

* `SelfSimilarMix.IsSelfSimilar.iterate`: a self-similar law is self-similar for the
  compositions of pairs of its maps, with ratio `r²`.
* `SelfSimilarMix.completelyMixable`: a bounded self-similar law with a mixing scheme for every
  sign pattern is `n`-completely mixable; `completelyMixable_of_hasScheme` asks for a scheme
  (`HasScheme`) per pattern.
* `SelfSimilarMix.HasScheme.comp_equiv`, `SelfSimilarMix.exists_canon_comp_equiv`: schemes for
  the patterns with their pluses first are enough.
* `SelfSimilarMix.hasScheme_of_table`: a scheme from a finite table with natural weights.

## References

* [R. Wang, *Current open questions in complete mixability*][Wang2015CompleteMixability],
  §2.5, Open Problem 5

## Tags

complete mixability, self-similar measure, iterated function system, Prokhorov theorem,
risk aggregation, MSC 60E05, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib.SelfSimilarMix

open MeasureTheory Filter Set Topology Finset
open scoped ENNReal NNReal

/-- The real number `±1` of a unit of `ℤ`. -/
def sgn (s : ℤˣ) : ℝ := ((s : ℤ) : ℝ)

@[simp] private lemma sgn_one : sgn 1 = 1 := by simp [sgn]

private lemma sgn_mul (s s' : ℤˣ) : sgn (s * s') = sgn s * sgn s' := by simp [sgn]

private lemma abs_sgn (s : ℤˣ) : |sgn s| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [sgn]

section Scheme

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {t : ι → E}

/-! ### Mixing schemes -/

/-- **A mixing scheme for the sign pattern `σ`**: weights on the cell choices `a : Fin n → ι`,
each coordinate uniform on `ι`, under which the signed centres of the chosen cells cancel. -/
def HasScheme (t : ι → E) (σ : Fin n → ℤˣ) : Prop :=
  ∃ w : (Fin n → ι) → ℝ≥0∞, ∑ a, w a = 1 ∧
    (∀ i c, ∑ a ∈ univ.filter (fun a ↦ a i = c), w a = (Fintype.card ι : ℝ≥0∞)⁻¹) ∧
    ∀ a, w a ≠ 0 → ∑ i, sgn (σ i) • t (a i) = 0

/-- **Relabelling the points keeps a scheme.** -/
theorem HasScheme.comp_equiv {σ : Fin n → ℤˣ} (hσ : HasScheme t σ) (e : Fin n ≃ Fin n) :
    HasScheme t (σ ∘ e) := by
  obtain ⟨w, hw, hm, hc⟩ := hσ
  set F : (Fin n → ι) ≃ (Fin n → ι) := e.arrowCongr (Equiv.refl ι)
  have hF (a : Fin n → ι) (i : Fin n) : F a (e i) = a i := by simp [F]
  refine ⟨fun a ↦ w (F a), by rw [F.sum_comp, hw], fun i c ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← hm (e i) c, Finset.sum_filter, Finset.sum_filter,
      ← F.sum_comp (fun b ↦ if b (e i) = c then w b else 0)]
    simp only [hF]
  · rw [← hc _ ha, ← e.sum_comp fun j ↦ sgn (σ j) • t (F a j)]
    simp only [Function.comp_apply, hF]

/-- The sign pattern with `p` pluses first and minuses after. -/
def canon (n p : ℕ) : Fin n → ℤˣ := fun j ↦ if (j : ℕ) < p then 1 else -1

/-- **Every sign pattern is a relabelling of a canonical one.** -/
lemma exists_canon_comp_equiv (σ : Fin n → ℤˣ) :
    ∃ p ≤ n, ∃ e : Fin n ≃ Fin n, canon n p ∘ e = σ := by
  have units_eq_neg_one_iff (u : ℤˣ) : u = -1 ↔ ¬ u = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  set p := (univ.filter fun i ↦ σ i = 1).card
  have hp : p ≤ n := (card_filter_le _ _).trans (by simp)
  have hcanon : (univ.filter fun j ↦ canon n p j = 1).card = p := by
    simp only [canon, ite_eq_left_iff, show ¬ ((-1 : ℤˣ) = 1) by decide, imp_false, not_not]
    rw [Fin.card_filter_val_lt, min_eq_right hp]
  have hcard (f : Fin n → ℤˣ) (c : ℤˣ) : Fintype.card {i // f i = c} =
      if c = 1 then (univ.filter fun i ↦ f i = 1).card
      else n - (univ.filter fun i ↦ f i = 1).card := by
    rw [Fintype.card_subtype]
    rcases Int.units_eq_one_or c with rfl | rfl
    · simp
    · have := card_filter_add_card_filter_not (s := univ) fun i ↦ f i = 1
      simp only [card_univ, Fintype.card_fin] at this
      simp only [units_eq_neg_one_iff, show ¬ ((-1 : ℤˣ) = 1) by decide, ite_false]
      omega
  have hfib (c : ℤˣ) : Fintype.card {i // σ i = c} = Fintype.card {j // canon n p j = c} := by
    rw [hcard, hcard, hcanon]
  exact ⟨p, hp, Equiv.ofFiberEquiv (f := σ) (g := canon n p)
    (fun c ↦ Fintype.equivOfCardEq (hfib c)), funext (Equiv.ofFiberEquiv_map _)⟩

/-- **A scheme from a table**: a list of cell choices with natural weights summing to `D`, each
coordinate taking each cell with total weight `D / |ι|`, and centred choices. -/
theorem hasScheme_of_table {σ : Fin n → ℤˣ} (L : List (ℕ × (Fin n → ι))) (D K : ℕ)
    (hK : Fintype.card ι = K) (hsum : (L.map Prod.fst).sum = D) (hD : D ≠ 0)
    (hmarg : ∀ i c, ((L.filter fun e ↦ e.2 i = c).map Prod.fst).sum * K = D)
    (hcent : ∀ e ∈ L, ∑ i, sgn (σ i) • t (e.2 i) = 0) : HasScheme t σ := by
  -- the total weight the list puts on the choices in `S`
  have sum_list_weight (L : List (ℕ × (Fin n → ι))) (S : Finset (Fin n → ι)) :
      ∑ a ∈ S, ((L.filter fun e ↦ e.2 = a).map Prod.fst).sum =
        ((L.filter fun e ↦ e.2 ∈ S).map Prod.fst).sum := by
    induction L with
    | nil => simp
    | cons e L ih =>
      have (a : Fin n → ι) : (((e :: L).filter fun e ↦ e.2 = a).map Prod.fst).sum =
          (if e.2 = a then e.1 else 0) + ((L.filter fun e ↦ e.2 = a).map Prod.fst).sum := by
        by_cases h : e.2 = a <;> simp [h]
      simp only [this, Finset.sum_add_distrib, ih]
      by_cases h : e.2 ∈ S <;> simp [h]
  set W : (Fin n → ι) → ℕ := fun a ↦ ((L.filter fun e ↦ e.2 = a).map Prod.fst).sum
  refine ⟨fun a ↦ (D : ℝ≥0∞)⁻¹ * W a, ?_, fun i c ↦ ?_, fun a ha ↦ ?_⟩
  · rw [← Finset.mul_sum, ← Nat.cast_sum, sum_list_weight]
    simp [hsum, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hD) (ENNReal.natCast_ne_top D)]
  · rw [← Finset.mul_sum, ← Nat.cast_sum, sum_list_weight, hK, ← hmarg i c]
    have hM : ((L.filter fun e ↦ e.2 i = c).map Prod.fst).sum ≠ 0 := fun h0 ↦
      hD (by rw [← hmarg i c, h0, zero_mul])
    have hK0 : K ≠ 0 := fun h0 ↦ hD (by rw [← hmarg i c, h0, mul_zero])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simpa using hK0)), mul_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hM) (ENNReal.natCast_ne_top _), one_mul]
  · have hW : W a ≠ 0 := fun h0 ↦ ha (by simp [h0])
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (L.filter fun e ↦ e.2 = a) fun hnil ↦
      hW (by simp only [W, hnil, List.map_nil, List.sum_nil])
    obtain ⟨heL, rfl⟩ : e ∈ L ∧ e.2 = a := by simpa using he
    exact hcent e heL

end Scheme

/-! ### Self-similar laws -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of `s • X` for `X ∼ μ`. -/
noncomputable def law (μ : Measure E) (s : ℤˣ) : Measure E := μ.map (sgn s • ·)

omit [BorelSpace E] in
@[simp] private lemma law_one (μ : Measure E) : law μ 1 = μ := by
  simp [law, Measure.map_id']

private instance (μ : Measure E) [IsProbabilityMeasure μ] (s : ℤˣ) :
    IsProbabilityMeasure (law μ s) := by
  unfold law; infer_instance

/-- **Self-similarity**: `μ` is the average of its images under the maps `y ↦ t c + r (s c y)`. -/
def IsSelfSimilar (μ : Measure E) (t : ι → E) (s : ι → ℤˣ) (r : ℝ) : Prop :=
  μ = ∑ c, (Fintype.card ι : ℝ≥0∞)⁻¹ • μ.map (fun y ↦ t c + r • sgn (s c) • y)

omit [DecidableEq ι] in
/-- **The reflected law is the average of the placed reflected copies**: the copy `c` of `σ μ` is
`σ t_c + r X` with `X` of law `(σ s_c) μ`. -/
private lemma IsSelfSimilar.law {μ : Measure E} {t : ι → E} {s : ι → ℤˣ} {r : ℝ}
    (h : IsSelfSimilar μ t s r) (σ : ℤˣ) :
    law μ σ = ∑ c, (Fintype.card ι : ℝ≥0∞)⁻¹ •
      (law μ (σ * s c)).map (fun y ↦ sgn σ • t c + r • y) := by
  have hcell (t : E) (a b : ℝ) : Measurable fun y : E ↦ t + a • b • y := by fun_prop
  have haff (t : E) (a : ℝ) : Measurable fun y : E ↦ t + a • y := by fun_prop
  rw [SelfSimilarMix.law]
  conv_lhs => rw [h]
  rw [Measure.map_finset_sum (measurable_const_smul _).aemeasurable]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.map_smul, SelfSimilarMix.law,
    Measure.map_map (measurable_const_smul _) (hcell _ _ _),
    Measure.map_map (haff _ _) (measurable_const_smul _)]
  · congr 2
    ext y
    simp only [Function.comp_apply, sgn_mul]
    module
  · exact (measurable_const_smul _).aemeasurable

omit [DecidableEq ι] in
/-- One more round of self-similarity inside the copy `c`. -/
private lemma IsSelfSimilar.map_cell {μ : Measure E} {t : ι → E} {s : ι → ℤˣ} {r : ℝ}
    (h : IsSelfSimilar μ t s r) (c : ι) :
    μ.map (fun y ↦ t c + r • sgn (s c) • y) = ∑ d, (Fintype.card ι : ℝ≥0∞)⁻¹ •
      μ.map (fun y ↦ (t c + r • sgn (s c) • t d) + r ^ 2 • sgn (s c * s d) • y) := by
  have hcell (t : E) (a b : ℝ) : Measurable fun y : E ↦ t + a • b • y := by fun_prop
  conv_lhs => rw [h]
  rw [Measure.map_finset_sum (hcell _ _ _).aemeasurable]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Measure.map_smul, Measure.map_map (hcell _ _ _) (hcell _ _ _)]
  · congr 2
    ext y
    simp only [Function.comp_apply, sgn_mul]
    module
  · exact (hcell _ _ _).aemeasurable

omit [DecidableEq ι] in
/-- **Iterating the self-similarity**: a self-similar law is self-similar for the compositions
`φ_c ∘ φ_d`, indexed by pairs, with ratio `r²`. -/
lemma IsSelfSimilar.iterate {μ : Measure E} {t : ι → E} {s : ι → ℤˣ} {r : ℝ}
    (h : IsSelfSimilar μ t s r) :
    IsSelfSimilar μ (fun p : ι × ι ↦ t p.1 + r • sgn (s p.1) • t p.2)
      (fun p ↦ s p.1 * s p.2) (r ^ 2) := by
  unfold IsSelfSimilar
  conv_lhs => rw [h]
  simp_rw [h.map_cell, Finset.smul_sum, smul_smul]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (by simp) (by simp)]

variable {n : ℕ}

/-- The sign pattern of the chosen cells: point `i` sits in a copy of sign `σᵢ sₐᵢ`. -/
def child (s : ι → ℤˣ) (σ : Fin n → ℤˣ) (a : Fin n → ι) : Fin n → ℤˣ := fun i ↦ σ i * s (a i)

/-- Placing the points in their cells: `xᵢ ↦ σᵢ t_{aᵢ} + r xᵢ`. -/
def place (t : ι → E) (r : ℝ) (σ : Fin n → ℤˣ) (a : Fin n → ι) (x : Fin n → E) : Fin n → E :=
  fun i ↦ sgn (σ i) • t (a i) + r • x i

omit [Fintype ι] [DecidableEq ι] in
private lemma measurable_place (t : ι → E) (r : ℝ) (σ : Fin n → ℤˣ) (a : Fin n → ι) :
    Measurable (place t r σ a) :=
  measurable_pi_iff.2 fun i ↦ by unfold place; fun_prop

variable (μ : Measure E) (t : ι → E) (s : ι → ℤˣ) (r : ℝ) (w : (Fin n → ℤˣ) → (Fin n → ι) → ℝ≥0∞)

/-- **The coupling after `k` rounds**: independent copies of `σᵢ μ` for `k = 0`; then each round
draws the cells `a` with weight `w σ a` and places the coupling of the child pattern in them. -/
noncomputable def approx : ℕ → (Fin n → ℤˣ) → Measure (Fin n → E)
  | 0, σ => Measure.pi fun i ↦ law μ (σ i)
  | k + 1, σ => ∑ a, w σ a • (approx k (child s σ a)).map (place t r σ a)

variable {μ t s r w}

omit [DecidableEq ι] in
private lemma isProbabilityMeasure_approx [IsProbabilityMeasure μ] (hw : ∀ σ, ∑ a, w σ a = 1) :
    ∀ k σ, IsProbabilityMeasure (approx (n := n) μ t s r w k σ)
  | 0, σ => by rw [approx]; infer_instance
  | k + 1, σ => by
    have ih := isProbabilityMeasure_approx hw k
    constructor
    rw [approx, _root_.sum_apply, ← hw σ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have := ih (child s σ a)
    rw [_root_.smul_apply, Measure.map_apply (measurable_place _ _ _ _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]

/-- **The marginals of every round are the reflected laws `σᵢ μ`**: point `i` lands in cell `c`
with weight `1/|ι|`, and the average of the placed copies is `σᵢ μ` by self-similarity. -/
private theorem approx_map_eval [IsProbabilityMeasure μ] (h : IsSelfSimilar μ t s r)
    (hm : ∀ σ i c, ∑ a ∈ univ.filter (fun a ↦ a i = c), w σ a = (Fintype.card ι : ℝ≥0∞)⁻¹) :
    ∀ k σ i, (approx (n := n) μ t s r w k σ).map (fun x ↦ x i) = law μ (σ i)
  | 0, σ, i => by
    rw [approx, show (fun x : Fin n → E ↦ x i) = Function.eval i from rfl, Measure.pi_map_eval]
    simp
  | k + 1, σ, i => by
    rw [approx, Measure.map_finset_sum (measurable_pi_apply i).aemeasurable]
    have hstep (a : Fin n → ι) : ((approx μ t s r w k (child s σ a)).map (place t r σ a)).map
        (fun x ↦ x i) = (law μ (child s σ a i)).map (fun y ↦ sgn (σ i) • t (a i) + r • y) := by
      rw [Measure.map_map (measurable_pi_apply i) (measurable_place _ _ _ _),
        ← approx_map_eval h hm k (child s σ a) i]
      exact (Measure.map_map (g := fun y ↦ sgn (σ i) • t (a i) + r • y) (by fun_prop)
        (measurable_pi_apply i)).symm
    have hsm (c : ℝ≥0∞) (ν : Measure (Fin n → E)) :
        (c • ν).map (fun x ↦ x i) = c • ν.map (fun x ↦ x i) :=
      Measure.map_smul c (measurable_pi_apply i).aemeasurable
    simp_rw [hsm, hstep]
    rw [h.law (σ i), ← Finset.sum_fiberwise univ (fun a : Fin n → ι ↦ a i)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← hm σ i c, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [child, (Finset.mem_filter.1 ha).2]

variable [SecondCountableTopology E]

/-- **The sum shrinks by `|r|` each round**: the signed centres of the chosen cells cancel, so the
sum of the placed points is `r` times the sum before. -/
private theorem ae_norm_sum_approx_le [IsProbabilityMeasure μ] (h : IsSelfSimilar μ t s r)
    (hm : ∀ σ i c, ∑ a ∈ univ.filter (fun a ↦ a i = c), w σ a = (Fintype.card ι : ℝ≥0∞)⁻¹)
    (hc : ∀ σ a, w σ a ≠ 0 → ∑ i, sgn (σ i) • t (a i) = 0) {B : ℝ}
    (hB : ∀ᵐ y ∂μ, ‖y‖ ≤ B) :
    ∀ k σ, ∀ᵐ x ∂approx (n := n) μ t s r w k σ, ‖∑ i, x i‖ ≤ |r| ^ k * (n * B)
  | 0, σ => by
    have hi (i : Fin n) : ∀ᵐ x ∂approx (n := n) μ t s r w 0 σ, ‖x i‖ ≤ B := by
      have hev : Measurable fun x : Fin n → E ↦ x i := measurable_pi_apply i
      have hlaw : ∀ᵐ y ∂(approx μ t s r w 0 σ).map (fun x ↦ x i), ‖y‖ ≤ B := by
        rw [approx_map_eval h hm 0 σ i, SelfSimilarMix.law,
          ae_map_iff (measurable_const_smul _).aemeasurable
            (measurableSet_le measurable_norm measurable_const)]
        filter_upwards [hB] with y hy
        rwa [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
      exact ae_of_ae_map hev.aemeasurable hlaw
    filter_upwards [ae_all_iff.2 hi] with x hx
    calc ‖∑ i, x i‖ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ hx i
      _ = |r| ^ 0 * (n * B) := by simp
  | k + 1, σ => by
    rw [approx, ae_iff, _root_.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul]
    rcases eq_or_ne (w σ a) 0 with ha | ha
    · rw [ha, zero_mul]
    suffices hae : ∀ᵐ x ∂(approx μ t s r w k (child s σ a)).map (place t r σ a),
        ‖∑ i, x i‖ ≤ |r| ^ (k + 1) * (n * B) by
      rw [ae_iff.1 hae, mul_zero]
    rw [ae_map_iff (measurable_place _ _ _ _).aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)]
    filter_upwards [ae_norm_sum_approx_le h hm hc hB k (child s σ a)] with x hx
    have hsum : ∑ i, place t r σ a x i = r • ∑ i, x i := by
      simp only [place, Finset.sum_add_distrib, hc σ a ha, zero_add, Finset.smul_sum]
    rw [hsum, norm_smul, Real.norm_eq_abs, pow_succ, mul_comm (|r| ^ k) |r|, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg r)

/-- **A bounded self-similar law with a mixing scheme for every sign pattern is `n`-completely
mixable.** The couplings `approx k 1` have marginals `μ` and sums at most `|r|ᵏ n B`; they live on
the compact `∏ closedBall 0 B`, so a subsequence converges (Prokhorov). The marginals pass to the
limit by continuity of the image map, and the bound on the sum by the portmanteau theorem, so the
limit is a coupling of `n` copies of `μ` with sum `0`. -/
theorem completelyMixable [ProperSpace E] [IsProbabilityMeasure μ]
    (h : IsSelfSimilar μ t s r) (hr : |r| < 1) {B : ℝ} (hB : ∀ᵐ y ∂μ, ‖y‖ ≤ B)
    (hw : ∀ σ, ∑ a, w σ a = 1)
    (hm : ∀ σ i c, ∑ a ∈ univ.filter (fun a ↦ a i = c), w σ a = (Fintype.card ι : ℝ≥0∞)⁻¹)
    (hc : ∀ σ a, w σ a ≠ 0 → ∑ i, sgn (σ i) • t (a i) = 0) :
    CompletelyMixable n μ := by
  have hprob := isProbabilityMeasure_approx (n := n) (μ := μ) (t := t) (s := s) (r := r) hw
  let P : ℕ → ProbabilityMeasure (Fin n → E) := fun k ↦ ⟨approx μ t s r w k 1, hprob k 1⟩
  have hPcoe (k : ℕ) : (P k : Measure (Fin n → E)) = approx μ t s r w k 1 := rfl
  have hmarg (k : ℕ) (i : Fin n) : (P k : Measure (Fin n → E)).map (fun x ↦ x i) = μ := by
    rw [hPcoe, approx_map_eval h hm k 1 i, Pi.one_apply, law_one]
  -- all couplings live on the compact `∏ closedBall 0 B`
  set K : Set (Fin n → E) := Set.pi univ fun _ ↦ Metric.closedBall 0 B
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 B
  have hPK (k : ℕ) : (P k : Measure (Fin n → E)) Kᶜ = 0 := by
    have hKae : ∀ᵐ x ∂(P k : Measure (Fin n → E)), x ∈ K := by
      have hi (i : Fin n) : ∀ᵐ x ∂(P k : Measure (Fin n → E)), ‖x i‖ ≤ B := by
        have hev : Measurable fun x : Fin n → E ↦ x i := measurable_pi_apply i
        have hlaw : ∀ᵐ y ∂(P k : Measure (Fin n → E)).map (fun x ↦ x i), ‖y‖ ≤ B := by
          rwa [hmarg k i]
        exact ae_of_ae_map hev.aemeasurable hlaw
      filter_upwards [ae_all_iff.2 hi] with x hx
      simpa [K, Set.mem_pi] using hx
    exact ae_iff.1 hKae
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (Fin n → E)) : Measure (Fin n → E)) | ν ∈ range P} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ ↦ ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    simp [hPK k]
  obtain ⟨Q, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    fun k ↦ subset_closure (mem_range_self k)
  -- the marginals of the limit
  have hQm (i : Fin n) : (Q : Measure (Fin n → E)).map (fun x ↦ x i) = μ := by
    have hcont := ((ProbabilityMeasure.continuous_map (continuous_apply i)).tendsto Q).comp hlim
    have hconst (k : ℕ) : ((P ∘ φ) k).map (fun x : Fin n → E ↦ x i) =
        (⟨μ, inferInstance⟩ : ProbabilityMeasure E) := by
      apply Subtype.ext
      change ((P (φ k)).map (fun x : Fin n → E ↦ x i) : Measure E) = μ
      rw [ProbabilityMeasure.toMeasure_map]
      exact hmarg (φ k) i
    have heq := tendsto_nhds_unique (hcont.congr hconst) tendsto_const_nhds
    rw [← ProbabilityMeasure.toMeasure_map, heq]
    rfl
  -- the sum of the limit vanishes
  have hF (j : ℕ) : ∀ᵐ x ∂(Q : Measure (Fin n → E)), ‖∑ i, x i‖ ≤ ((j : ℝ) + 1)⁻¹ := by
    set F : Set (Fin n → E) := {x | ‖∑ i, x i‖ ≤ ((j : ℝ) + 1)⁻¹}
    have hFc : IsClosed F := isClosed_le (by fun_prop) continuous_const
    have hsmall : ∀ᶠ k in atTop, |r| ^ φ k * (n * B) ≤ ((j : ℝ) + 1)⁻¹ := by
      have h0 : Tendsto (fun k ↦ |r| ^ φ k * (n * B)) atTop (𝓝 (0 * (n * B))) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).comp
          hφ.tendsto_atTop).mul_const _
      rw [zero_mul] at h0
      exact h0.eventually (ge_mem_nhds (by positivity))
    have hone : ∀ᶠ k in atTop, (P (φ k) : Measure (Fin n → E)) F = 1 := by
      filter_upwards [hsmall] with k hk
      rw [← prob_compl_eq_zero_iff hFc.measurableSet]
      have hFae : ∀ᵐ x ∂(P (φ k) : Measure (Fin n → E)), x ∈ F := by
        filter_upwards [ae_norm_sum_approx_le h hm hc hB (φ k) 1] with x hx
        exact hx.trans hk
      exact ae_iff.1 hFae
    have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hFc
    rw [Filter.limsup_congr (hone.mono fun k hk ↦ by exact hk), limsup_const] at hle
    have hQF : (Q : Measure (Fin n → E)) F = 1 := le_antisymm prob_le_one hle
    rw [← prob_compl_eq_zero_iff hFc.measurableSet] at hQF
    exact ae_iff.2 hQF
  refine ⟨Q, inferInstance, hQm, 0, ?_⟩
  filter_upwards [ae_all_iff.2 hF] with x hx
  refine norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat fun j ↦ ?_)
  simpa [one_div] using hx j

/-- **A bounded self-similar law with a mixing scheme for every sign pattern is `n`-completely
mixable.** -/
theorem completelyMixable_of_hasScheme [ProperSpace E] [IsProbabilityMeasure μ]
    (h : IsSelfSimilar μ t s r) (hr : |r| < 1) {B : ℝ} (hB : ∀ᵐ y ∂μ, ‖y‖ ≤ B)
    (hS : ∀ σ : Fin n → ℤˣ, HasScheme t σ) : CompletelyMixable n μ := by
  choose w hw hm hc using hS
  exact completelyMixable (w := w) h hr hB hw hm hc

end MathFinLib.SelfSimilarMix
