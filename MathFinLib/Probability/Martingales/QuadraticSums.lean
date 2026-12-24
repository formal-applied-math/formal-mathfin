/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.UnifPart
public import MathFinLib.Probability.Martingales.FiniteVariationLocalMartingale

/-!
# Quadratic and left-point sums of a martingale

Let `M` be a martingale indexed by `ℝ≥0` and `u₀ ≤ u₁ ≤ …` a sequence of dates. The increments
`M_{u(k+1)} − M_{u k}` are orthogonal, also after multiplication by weights `H_k` known at
`u k`, and `M_{u n}² − M_{u 0}²` splits into twice the left-point sum `∑ M_{u k} ΔMₖ` plus the
sum of squared increments. For `|M| ≤ K` the sum of squared increments has second moment at most
`12 K⁴`, whatever the dates. On the dyadic grids of `[0, T]`, the left-point sums at level `n`
and at a finer level differ in mean square by at most `E[oscₙ² Qₘ]`, where `oscₙ` is the
oscillation of `M` over the grid of level `n` and `Qₘ` the sum of squared increments at the finer
level; `oscₙ` tends to `0` along each continuous path.

## Main definitions

* `sqSum`: the sum of squared increments along a sequence of dates.
* `crossSum`: the left-point sum `∑ M_{u k} (M_{u(k+1)} − M_{u k})`.
* `dyadicNode`: the `k`-th node of the dyadic grid of level `n` of `[0, T]`.
* `dyadicOsc`: the oscillation of a process over the dyadic grid of level `n`.

## Main results

* `martingale_mul_increment`: a bounded weight known at `a` times the increment over `(a, b]`
  is a martingale.
* `integral_sq_sum_mul_increment`: orthogonality of weighted increments.
* `integral_sq_sqSum_le`: `E[(∑ ΔMₖ²)²] ≤ 12 K⁴`.
* `integral_sq_crossSum_sub_le`: the refinement estimate on dyadic grids.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §1.5

## Tags

quadratic variation, orthogonal increments, dyadic partition, left-point sum, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ} {K : ℝ}

/-! ### Increments of a martingale -/

section Increment

variable [IsFiniteMeasure P]

/-- The conditional expectation at `s ≤ t` of a martingale read at `a ∧ t` is its value at
`a ∧ s`. -/
theorem condExp_apply_min (hM : Martingale M 𝓕 P) (a : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) :
    P[M (min a t) | 𝓕 s] =ᵐ[P] M (min a s) := by
  rcases le_or_gt a s with has | hsa
  · rw [min_eq_left (has.trans hst), min_eq_left has]
    exact (condExp_of_stronglyMeasurable (𝓕.le s) ((hM.stronglyAdapted a).mono (𝓕.mono has))
      (hM.integrable a)).eventuallyEq
  · rw [min_eq_right hsa.le]
    exact hM.condExp_ae_eq (le_min hsa.le hst)

/-- The expectation of a weight known at `a` times the increment of a martingale over `(a, b]`,
stopped at `t`, vanishes as soon as the product is integrable. -/
theorem integral_mul_increment_min_eq_zero (hM : Martingale M 𝓕 P) {a b t : ℝ≥0} (hab : a ≤ b)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 a] Z)
    (hint : Integrable (fun ω ↦ Z ω * (M (min b t) ω - M (min a t) ω)) P) :
    ∫ ω, Z ω * (M (min b t) ω - M (min a t) ω) ∂P = 0 := by
  rcases le_or_gt t a with hta | hat
  · simp [min_eq_right hta, min_eq_right (hta.trans hab)]
  have hΔ : Integrable (M (min b t) - M (min a t)) P := (hM.integrable _).sub (hM.integrable _)
  have h0 : P[M (min b t) - M (min a t) | 𝓕 a] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable (min b t)) (hM.integrable (min a t)) (𝓕 a),
      condExp_apply_min hM b hat.le, condExp_apply_min hM a hat.le] with ω h hb ha
    rw [h, Pi.sub_apply, hb, ha, min_eq_right hab, min_self, sub_self, Pi.zero_apply]
  have hpull : P[fun ω ↦ Z ω * (M (min b t) ω - M (min a t) ω) | 𝓕 a]
      =ᵐ[P] Z * P[M (min b t) - M (min a t) | 𝓕 a] :=
    condExp_mul_of_stronglyMeasurable_left hZ hint hΔ
  calc ∫ ω, Z ω * (M (min b t) ω - M (min a t) ω) ∂P
      = ∫ ω, P[fun ω ↦ Z ω * (M (min b t) ω - M (min a t) ω) | 𝓕 a] ω ∂P :=
        (integral_condExp (𝓕.le a)).symm
    _ = ∫ _, (0 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, h0] with ω h1 h2
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero _ _

/-- **A bounded weight known at `a`, times the increment over `(a, b]`, is a martingale.** -/
theorem martingale_mul_increment (hM : Martingale M 𝓕 P) {a b : ℝ≥0} (hab : a ≤ b)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓕 a] Y) {C : ℝ} (hC : ∀ ω, ‖Y ω‖ ≤ C) :
    Martingale (fun t ω ↦ Y ω * (M (min b t) ω - M (min a t) ω)) 𝓕 P := by
  have hΔ (t : ℝ≥0) : Integrable (fun ω ↦ M (min b t) ω - M (min a t) ω) P :=
    (hM.integrable _).sub (hM.integrable _)
  have hzero {t : ℝ≥0} (ht : t ≤ a) :
      (fun ω ↦ Y ω * (M (min b t) ω - M (min a t) ω)) = 0 := by
    funext ω
    simp [min_eq_right ht, min_eq_right (ht.trans hab)]
  have hm (t : ℝ≥0) :
      StronglyMeasurable[𝓕 t] fun ω ↦ Y ω * (M (min b t) ω - M (min a t) ω) := by
    rcases le_total t a with ht | ht
    · rw [hzero ht]
      exact stronglyMeasurable_zero
    · exact (hY.mono (𝓕.mono ht)).mul
        (((hM.stronglyAdapted _).mono (𝓕.mono (min_le_right _ _))).sub
          ((hM.stronglyAdapted _).mono (𝓕.mono (min_le_right _ _))))
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ Y ω * (M (min b t) ω - M (min a t) ω)) P :=
    (hΔ t).bdd_mul (hY.mono (𝓕.le a)).aestronglyMeasurable (.of_forall hC)
  -- conditioning at a date after `a`: the weight comes out
  have hafter {s t : ℝ≥0} (has : a ≤ s) (hst : s ≤ t) :
      P[fun ω ↦ Y ω * (M (min b t) ω - M (min a t) ω) | 𝓕 s]
        =ᵐ[P] fun ω ↦ Y ω * (M (min b s) ω - M (min a s) ω) := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (hY.mono (𝓕.mono has))
      (hint t) (hΔ t)
    filter_upwards [hpull, condExp_sub (hM.integrable (min b t)) (hM.integrable (min a t)) (𝓕 s),
      condExp_apply_min hM b hst, condExp_apply_min hM a hst] with ω h1 h2 hb ha
    refine h1.trans ?_
    change Y ω * P[M (min b t) - M (min a t) | 𝓕 s] ω = _
    rw [h2, Pi.sub_apply, hb, ha]
  refine ⟨hm, fun s t hst ↦ ?_⟩
  change P[fun ω ↦ Y ω * (M (min b t) ω - M (min a t) ω) | 𝓕 s]
    =ᵐ[P] fun ω ↦ Y ω * (M (min b s) ω - M (min a s) ω)
  rcases le_total a s with has | hsa
  · exact hafter has hst
  rw [hzero hsa]
  rcases le_total t a with hta | hat
  · rw [hzero hta, condExp_zero]
  calc P[fun ω ↦ Y ω * (M (min b t) ω - M (min a t) ω) | 𝓕 s]
      =ᵐ[P] P[P[fun ω ↦ Y ω * (M (min b t) ω - M (min a t) ω) | 𝓕 a] | 𝓕 s] :=
        (condExp_condExp_of_le (𝓕.mono hsa) (𝓕.le a)).symm
    _ =ᵐ[P] P[(0 : Ω → ℝ) | 𝓕 s] :=
        condExp_congr_ae ((hafter le_rfl hat).trans (hzero le_rfl).eventuallyEq)
    _ = 0 := condExp_zero

/-- For a bounded weight `Y` known at `a` and `a ≤ b ≤ c`, the weighted mean square of the
increment over `(b, c]` is the weighted increase of the square. -/
theorem integral_mul_sq_increment_eq (hM : Martingale M 𝓕 P) (hK : ∀ t ω, |M t ω| ≤ K)
    {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓕 a] Y)
    {C : ℝ} (hC : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω * (M c ω - M b ω) ^ 2 ∂P = ∫ ω, Y ω * (M c ω ^ 2 - M b ω ^ 2) ∂P := by
  have hMm (s : ℝ≥0) : AEStronglyMeasurable (M s) P :=
    ((hM.stronglyAdapted s).mono (𝓕.le s)).aestronglyMeasurable
  have hYm : AEStronglyMeasurable Y P := (hY.mono (𝓕.le a)).aestronglyMeasurable
  have hZ (ω : Ω) : |Y ω * M b ω| ≤ C * K := by
    rw [abs_mul]
    exact mul_le_mul (hC ω) (hK b ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
  have hcross : ∫ ω, Y ω * M b ω * (M c ω - M b ω) ∂P = 0 :=
    LevyQuadraticSums.integral_mul_increment_eq_zero hM hbc
      ((hY.mono (𝓕.mono hab)).mul (hM.stronglyAdapted b)) hZ
  have hint : Integrable (fun ω ↦ Y ω * M b ω * (M c ω - M b ω)) P :=
    ((hM.integrable c).sub (hM.integrable b)).bdd_mul (hYm.mul (hMm b)) (.of_forall hZ)
  have hsq : Integrable (fun ω ↦ Y ω * (M c ω - M b ω) ^ 2) P :=
    (LevyQuadraticSums.memLp_of_abs_le (((hMm c).sub (hMm b)).pow 2)
      (C := (2 * K) ^ 2) (fun ω ↦ by
        rw [Pi.pow_apply, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (LevyQuadraticSums.abs_sub_le_two_mul hK b c ω) 2) 1
      |>.integrable le_rfl).bdd_mul hYm (.of_forall hC)
  calc ∫ ω, Y ω * (M c ω - M b ω) ^ 2 ∂P
      = ∫ ω, Y ω * (M c ω - M b ω) ^ 2 ∂P + 2 * ∫ ω, Y ω * M b ω * (M c ω - M b ω) ∂P := by
        rw [hcross, mul_zero, add_zero]
    _ = ∫ ω, Y ω * (M c ω ^ 2 - M b ω ^ 2) ∂P := by
        rw [← integral_const_mul, ← integral_add hsq (hint.const_mul 2)]
        exact integral_congr_ae (.of_forall fun ω ↦ by ring)

/-- **Orthogonality of weighted increments.** For a square-integrable martingale, dates
`u₀ ≤ u₁ ≤ …` and bounded weights `H_k` known at `u k`, the mean square of
`∑ H_k (M_{u(k+1)} − M_{u k})` is the sum of the mean squares of the terms. -/
theorem integral_sq_sum_mul_increment (hM : Martingale M 𝓕 P) (hL2 : ∀ t, MemLp (M t) 2 P)
    {u : ℕ → ℝ≥0} (hu : Monotone u) {H : ℕ → Ω → ℝ}
    (hH : ∀ k, StronglyMeasurable[𝓕 (u k)] (H k)) {C : ℕ → ℝ} (hC : ∀ k ω, ‖H k ω‖ ≤ C k)
    (n : ℕ) :
    ∫ ω, (∑ k ∈ range n, H k ω * (M (u (k + 1)) ω - M (u k) ω)) ^ 2 ∂P
      = ∑ k ∈ range n, ∫ ω, (H k ω * (M (u (k + 1)) ω - M (u k) ω)) ^ 2 ∂P := by
  set X : ℕ → Ω → ℝ := fun k ω ↦ H k ω * (M (u (k + 1)) ω - M (u k) ω) with hX
  have hXL (k : ℕ) : MemLp (X k) 2 P :=
    (MemLp.of_bound (p := ∞) ((hH k).mono (𝓕.le _)).aestronglyMeasurable (C k)
      (.of_forall (hC k))).mul ((hL2 (u (k + 1))).sub (hL2 (u k)))
  have hXX (j k : ℕ) : Integrable (fun ω ↦ X j ω * X k ω) P := (hXL j).integrable_mul (hXL k)
  have horth {j k : ℕ} (hjk : j < k) : ∫ ω, X j ω * X k ω ∂P = 0 := by
    have hXm : StronglyMeasurable[𝓕 (u k)] (X j) :=
      ((hH j).mono (𝓕.mono (hu hjk.le))).mul
        (((hM.stronglyAdapted _).mono (𝓕.mono (hu hjk))).sub
          ((hM.stronglyAdapted _).mono (𝓕.mono (hu hjk.le))))
    have hmin (l : ℕ) (hl : l ≤ k + 1) : min (u l) (u (k + 1)) = u l := min_eq_left (hu hl)
    have h := integral_mul_increment_min_eq_zero hM (hu k.le_succ) (t := u (k + 1))
      (hXm.mul (hH k)) (by
        rw [hmin _ le_rfl, hmin _ k.le_succ]
        exact (hXX j k).congr (.of_forall fun ω ↦ by simp only [hX, Pi.mul_apply]; ring))
    rw [hmin _ le_rfl, hmin _ k.le_succ] at h
    rw [← h]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp only [hX, Pi.mul_apply]; ring)
  calc ∫ ω, (∑ k ∈ range n, X k ω) ^ 2 ∂P
      = ∫ ω, ∑ j ∈ range n, ∑ k ∈ range n, X j ω * X k ω ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by simp only [sq, sum_mul_sum])
    _ = ∑ j ∈ range n, ∑ k ∈ range n, ∫ ω, X j ω * X k ω ∂P := by
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hXX j k]
        exact sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hXX j k
    _ = ∑ k ∈ range n, ∫ ω, X k ω ^ 2 ∂P := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [sum_eq_single_of_mem j hj fun k _ hkj ↦ ?_]
        · simp only [sq]
        rcases hkj.lt_or_gt with h | h
        · simp only [mul_comm (X j _)]
          exact horth h
        · exact horth h

end Increment

/-! ### Sums along a sequence of dates -/

/-- The sum of squared increments of `M` along the first `n + 1` dates of `u`. -/
def sqSum (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (M (u (k + 1)) ω - M (u k) ω) ^ 2

/-- The left-point sum `∑ₖ M_{u k} (M_{u(k+1)} − M_{u k})`. -/
def crossSum (M : ℝ≥0 → Ω → ℝ) (u : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, M (u k) ω * (M (u (k + 1)) ω - M (u k) ω)

theorem sqSum_nonneg (u : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) : 0 ≤ sqSum M u n ω :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `M_{u n}² − M_{u 0}² = 2 ∑ M_{u k} ΔMₖ + ∑ ΔMₖ²`. -/
theorem two_mul_crossSum_add_sqSum (u : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    2 * crossSum M u n ω + sqSum M u n ω = M (u n) ω ^ 2 - M (u 0) ω ^ 2 := by
  rw [crossSum, sqSum, mul_sum, ← sum_add_distrib,
    ← sum_range_sub (fun k ↦ M (u k) ω ^ 2) n]
  exact sum_congr rfl fun k _ ↦ by ring

theorem stronglyMeasurable_sqSum (hM : ∀ t, StronglyMeasurable (M t)) (u : ℕ → ℝ≥0) (n : ℕ) :
    StronglyMeasurable (sqSum M u n) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦ ((hM _).sub (hM _)).pow 2

theorem abs_sqSum_le (hK : ∀ t ω, |M t ω| ≤ K) (u : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    |sqSum M u n ω| ≤ n * (2 * K) ^ 2 := by
  rw [abs_of_nonneg (sqSum_nonneg u n ω)]
  refine (sum_le_card_nsmul (range n) _ ((2 * K) ^ 2) fun k _ ↦ ?_).trans_eq (by simp)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (LevyQuadraticSums.abs_sub_le_two_mul hK _ _ ω) 2

/-- **The sum of squared increments of a bounded martingale has second moment at most `12 K⁴`**,
for any dates. -/
theorem integral_sq_sqSum_le [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P)
    (hK : ∀ t ω, |M t ω| ≤ K) {u : ℕ → ℝ≥0} (hu : Monotone u) (n : ℕ) :
    ∫ ω, sqSum M u n ω ^ 2 ∂P ≤ 12 * K ^ 4 := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ω₀)
  have hMm (s : ℝ≥0) : StronglyMeasurable (M s) := (hM.stronglyAdapted s).mono (𝓕.le s)
  set D : ℕ → Ω → ℝ := fun k ω ↦ (M (u (k + 1)) ω - M (u k) ω) ^ 2 with hD
  have hDm (k : ℕ) : StronglyMeasurable[𝓕 (u (k + 1))] (D k) :=
    ((hM.stronglyAdapted _).sub ((hM.stronglyAdapted _).mono (𝓕.mono (hu k.le_succ)))).pow 2
  have hDb (k : ℕ) (ω : Ω) : |D k ω| ≤ (2 * K) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (LevyQuadraticSums.abs_sub_le_two_mul hK _ _ ω) 2
  have hD0 (k : ℕ) (ω : Ω) : 0 ≤ D k ω := sq_nonneg _
  have hDint (k : ℕ) : Integrable (D k) P :=
    (LevyQuadraticSums.memLp_of_abs_le ((hDm k).mono (𝓕.le _)).aestronglyMeasurable (hDb k) 1
      ).integrable le_rfl
  have hDD (j k : ℕ) : Integrable (fun ω ↦ D j ω * D k ω) P :=
    (hDint k).bdd_mul ((hDm j).mono (𝓕.le _)).aestronglyMeasurable (.of_forall (hDb j))
  -- the mean of the whole sum
  have hsum : ∫ ω, sqSum M u n ω ∂P ≤ K ^ 2 := by
    have h := integral_sum_sq_increment hM hK hu n
    have h0 : 0 ≤ ∫ ω, M (u 0) ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hn : ∫ ω, M (u n) ω ^ 2 ∂P ≤ ∫ _, K ^ 2 ∂P :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
        (.of_forall fun ω ↦ sq_le_sq' (abs_le.1 (hK _ ω)).1 (abs_le.1 (hK _ ω)).2)
    simp only [integral_const, probReal_univ, one_smul] at hn
    unfold sqSum
    linarith
  -- the increments after the `k`-th one, weighted by the `k`-th
  have hDsq (k l : ℕ) : Integrable (fun ω ↦ D k ω * M (u l) ω ^ 2) P :=
    (LevyQuadraticSums.memLp_of_abs_le ((hMm (u l)).pow 2).aestronglyMeasurable
      (C := K ^ 2) (fun ω ↦ by
        rw [Pi.pow_apply, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK _ ω) 2) 1 |>.integrable le_rfl).bdd_mul
      ((hDm k).mono (𝓕.le _)).aestronglyMeasurable (.of_forall (hDb k))
  have htail (k : ℕ) (hk : k < n) :
      ∫ ω, ∑ j ∈ Ico (k + 1) n, D k ω * D j ω ∂P ≤ 4 * K ^ 2 * ∫ ω, D k ω ∂P := by
    have hstep (j : ℕ) (hj : j ∈ Ico (k + 1) n) :
        ∫ ω, D k ω * D j ω ∂P
          = ∫ ω, D k ω * M (u (j + 1)) ω ^ 2 ∂P - ∫ ω, D k ω * M (u j) ω ^ 2 ∂P := by
      have hkj : k + 1 ≤ j := (Finset.mem_Ico.1 hj).1
      rw [integral_mul_sq_increment_eq hM hK (hu hkj) (hu j.le_succ) (hDm k) (hDb k),
        ← integral_sub (hDsq _ _) (hDsq _ _)]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    have hkn : k + 1 ≤ n := hk
    have htel : ∫ ω, ∑ j ∈ Ico (k + 1) n, D k ω * D j ω ∂P
        = ∫ ω, D k ω * (M (u n) ω ^ 2 - M (u (k + 1)) ω ^ 2) ∂P := by
      rw [integral_finsetSum _ fun j _ ↦ hDD k j, sum_congr rfl hstep,
        sum_Ico_sub (fun l ↦ ∫ ω, D k ω * M (u l) ω ^ 2 ∂P) hkn,
        ← integral_sub (hDsq _ _) (hDsq _ _)]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    rw [htel, ← integral_mul_sq_increment_eq hM hK le_rfl (hu hkn) (hDm k) (hDb k),
      ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun ω ↦ mul_nonneg (hD0 _ _) (sq_nonneg _))
      ((hDint k).const_mul _) (.of_forall fun ω ↦ ?_)
    have h2 := abs_le.1 (LevyQuadraticSums.abs_sub_le_two_mul hK (u (k + 1)) (u n) ω)
    have h4 : (M (u n) ω - M (u (k + 1)) ω) ^ 2 ≤ 4 * K ^ 2 :=
      (sq_le_sq' h2.1 h2.2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h4 (hD0 k ω)).trans_eq (mul_comm _ _)
  -- split the square into the diagonal and twice the terms above it
  have hsplit (m : ℕ) (ω : Ω) : (∑ k ∈ range m, D k ω) ^ 2
      = ∑ k ∈ range m, D k ω ^ 2 + 2 * ∑ k ∈ range m, ∑ j ∈ Ico (k + 1) m, D k ω * D j ω := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hA : ∑ k ∈ range (m + 1), ∑ j ∈ Ico (k + 1) (m + 1), D k ω * D j ω
          = ∑ k ∈ range m, ∑ j ∈ Ico (k + 1) m, D k ω * D j ω
            + (∑ k ∈ range m, D k ω) * D m ω := by
        rw [sum_range_succ, Ico_self, sum_empty, add_zero, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun k hk ↦ sum_Ico_succ_top (mem_range.1 hk) _
      rw [hA, sum_range_succ, sum_range_succ]
      linear_combination ih
  have hdiag : ∫ ω, ∑ k ∈ range n, D k ω ^ 2 ∂P ≤ 4 * K ^ 2 * ∫ ω, sqSum M u n ω ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun ω ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
      ((integrable_finsetSum _ fun k _ ↦ hDint k).const_mul _) (.of_forall fun ω ↦ ?_)
    change ∑ k ∈ range n, D k ω ^ 2 ≤ 4 * K ^ 2 * ∑ k ∈ range n, D k ω
    rw [mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hDb k ω).trans_eq (by ring)))
      (hD0 k ω)
  have hcross : ∫ ω, ∑ k ∈ range n, ∑ j ∈ Ico (k + 1) n, D k ω * D j ω ∂P
      ≤ 4 * K ^ 2 * ∫ ω, sqSum M u n ω ∂P := by
    have hs : ∫ ω, sqSum M u n ω ∂P = ∑ k ∈ range n, ∫ ω, D k ω ∂P :=
      integral_finsetSum _ fun k _ ↦ hDint k
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hDD k j, hs, mul_sum]
    exact sum_le_sum fun k hk ↦ htail k (mem_range.1 hk)
  have h1 : Integrable (fun ω ↦ ∑ k ∈ range n, D k ω ^ 2) P :=
    integrable_finsetSum _ fun k _ ↦ by simpa only [sq] using hDD k k
  have h2 : Integrable (fun ω ↦ ∑ k ∈ range n, ∑ j ∈ Ico (k + 1) n, D k ω * D j ω) P :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hDD k j
  calc ∫ ω, sqSum M u n ω ^ 2 ∂P
      = ∫ ω, ∑ k ∈ range n, D k ω ^ 2 ∂P
          + 2 * ∫ ω, ∑ k ∈ range n, ∑ j ∈ Ico (k + 1) n, D k ω * D j ω ∂P := by
        rw [← integral_const_mul, ← integral_add h1 (h2.const_mul 2)]
        exact integral_congr_ae (.of_forall fun ω ↦ hsplit n ω)
    _ ≤ 4 * K ^ 2 * K ^ 2 + 2 * (4 * K ^ 2 * K ^ 2) := by
        have h4 : (0 : ℝ) ≤ 4 * K ^ 2 := by positivity
        exact add_le_add (hdiag.trans (mul_le_mul_of_nonneg_left hsum h4))
          (mul_le_mul_of_nonneg_left (hcross.trans (mul_le_mul_of_nonneg_left hsum h4))
            zero_le_two)
    _ = 12 * K ^ 4 := by ring

/-! ### Dyadic grids -/

/-- The `k`-th node `kT/2ⁿ` of the dyadic grid of level `n` of `[0, T]`. -/
noncomputable def dyadicNode (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := unifPart T (2 ^ n) k

theorem dyadicNode_mono (T : ℝ≥0) (n : ℕ) : Monotone (dyadicNode T n) := unifPart_mono T _

@[simp] theorem dyadicNode_zero (T : ℝ≥0) (n : ℕ) : dyadicNode T n 0 = 0 := unifPart_zero T _

theorem dyadicNode_top (T : ℝ≥0) (n : ℕ) : dyadicNode T n (2 ^ n) = T :=
  unifPart_self T (pow_ne_zero _ two_ne_zero)

theorem dyadicNode_le {T : ℝ≥0} {n k : ℕ} (hk : k ≤ 2 ^ n) : dyadicNode T n k ≤ T :=
  unifPart_le_T hk

theorem coe_dyadicNode (T : ℝ≥0) (n k : ℕ) : (dyadicNode T n k : ℝ) = k / 2 ^ n * T := by
  simp [dyadicNode, unifPart]

/-- The node `k` of level `n` is the node `2ⁱ k` of level `n + i`. -/
theorem dyadicNode_add_mul (T : ℝ≥0) (n i k : ℕ) :
    dyadicNode T (n + i) (2 ^ i * k) = dyadicNode T n k := by
  refine NNReal.coe_injective ?_
  simp only [coe_dyadicNode, pow_add]
  push_cast
  field_simp

/-- The coarse node below a fine one is no later, and at most one coarse cell earlier. -/
theorem dyadicNode_div_le (T : ℝ≥0) (n i j : ℕ) :
    dyadicNode T n (j / 2 ^ i) ≤ dyadicNode T (n + i) j ∧
      (dyadicNode T (n + i) j : ℝ) - dyadicNode T n (j / 2 ^ i) ≤ T / 2 ^ n := by
  have hmod : j % 2 ^ i ≤ 2 ^ i := (Nat.mod_lt _ (by positivity)).le
  have hsplit : dyadicNode T (n + i) j
      = dyadicNode T (n + i) (2 ^ i * (j / 2 ^ i) + j % 2 ^ i) := by
    rw [Nat.div_add_mod]
  refine ⟨?_, ?_⟩
  · rw [← dyadicNode_add_mul T n i]
    exact dyadicNode_mono _ _ (Nat.mul_div_le j _)
  have h : (dyadicNode T (n + i) j : ℝ) - dyadicNode T n (j / 2 ^ i)
      = (j % 2 ^ i : ℕ) / 2 ^ (n + i) * T := by
    rw [hsplit, ← dyadicNode_add_mul T n i (j / 2 ^ i), coe_dyadicNode, coe_dyadicNode]
    push_cast
    ring
  calc (dyadicNode T (n + i) j : ℝ) - dyadicNode T n (j / 2 ^ i)
      ≤ (2 ^ i : ℕ) / 2 ^ (n + i) * T := by
        rw [h]
        gcongr
    _ = T / 2 ^ n := by
        rw [pow_add]
        push_cast
        field_simp

/-- A left-point sum over `a` cells, rewritten over the refinement of each cell into `b`: the
weight of a fine cell is the value at the coarse date below it. -/
theorem sum_range_mul_sub_eq_refine (x y : ℕ → ℝ) (a b : ℕ) (hb : 0 < b)
    (h : ∀ k ≤ a, y (b * k) = x k) :
    ∑ k ∈ range a, x k * (x (k + 1) - x k)
      = ∑ j ∈ range (b * a), x (j / b) * (y (j + 1) - y j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hblock : ∑ j ∈ range b, x ((b * a + j) / b) * (y (b * a + j + 1) - y (b * a + j))
        = x a * (x (a + 1) - x a) := by
      have hdiv : ∀ j ∈ range b, (b * a + j) / b = a := fun j hj ↦ by
        rw [Nat.mul_add_div hb, Nat.div_eq_of_lt (mem_range.1 hj), add_zero]
      rw [sum_congr rfl fun j hj ↦ by rw [hdiv j hj], ← mul_sum]
      simp only [add_assoc]
      rw [sum_range_sub (fun j ↦ y (b * a + j)), add_zero, ← Nat.mul_succ,
        h _ le_rfl, h a a.le_succ]
    rw [sum_range_succ, ih fun k hk ↦ h k (hk.trans a.le_succ), Nat.mul_succ, sum_range_add,
      hblock]

/-- The oscillation of `M` over the dyadic grid of level `n`: the largest difference between the
value at a node of a finer level and at the node of level `n` below it. -/
noncomputable def dyadicOsc (M : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ p : ℕ × ℕ, |M (min (dyadicNode T n (p.2 / 2 ^ p.1)) T) ω
    - M (min (dyadicNode T (n + p.1) p.2) T) ω|

theorem abs_le_dyadicOsc (hK : ∀ t ω, |M t ω| ≤ K) {T : ℝ≥0} {n i j : ℕ}
    (hj : j < 2 ^ (n + i)) (ω : Ω) :
    |M (dyadicNode T n (j / 2 ^ i)) ω - M (dyadicNode T (n + i) j) ω| ≤ dyadicOsc M T n ω := by
  have hbdd : BddAbove (Set.range fun p : ℕ × ℕ ↦
      |M (min (dyadicNode T n (p.2 / 2 ^ p.1)) T) ω
        - M (min (dyadicNode T (n + p.1) p.2) T) ω|) :=
    ⟨2 * K, by
      rintro _ ⟨p, rfl⟩
      exact LevyQuadraticSums.abs_sub_le_two_mul hK _ _ ω⟩
  have hfine : dyadicNode T (n + i) j ≤ T := dyadicNode_le hj.le
  have h := le_ciSup hbdd (i, j)
  simp only [min_eq_left hfine,
    min_eq_left ((dyadicNode_div_le T n i j).1.trans hfine)] at h
  exact h

theorem dyadicOsc_nonneg (T : ℝ≥0) (n : ℕ) (ω : Ω) : 0 ≤ dyadicOsc M T n ω :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem dyadicOsc_le (hK : ∀ t ω, |M t ω| ≤ K) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    dyadicOsc M T n ω ≤ 2 * K :=
  ciSup_le fun _ ↦ LevyQuadraticSums.abs_sub_le_two_mul hK _ _ ω

theorem measurable_dyadicOsc (hM : ∀ t, Measurable (M t)) (T : ℝ≥0) (n : ℕ) :
    Measurable (dyadicOsc M T n) :=
  Measurable.iSup fun _ ↦ continuous_abs.measurable.comp ((hM _).sub (hM _))

/-- The oscillation over the dyadic grids tends to `0` along every continuous path. -/
theorem tendsto_dyadicOsc {T : ℝ≥0} {ω : Ω} (hc : Continuous fun t ↦ M t ω) :
    Tendsto (fun n ↦ dyadicOsc M T n ω) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous
      hc.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((tendsto_const_nhds (x := (T : ℝ))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_lt_const hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (dyadicOsc_nonneg T n ω)]
  refine (ciSup_le fun p ↦ ?_).trans_lt (half_lt_self hε)
  refine (h _ ⟨zero_le, min_le_right _ _⟩ _ ⟨zero_le, min_le_right _ _⟩ ?_).le
  obtain ⟨hle, hsub⟩ := dyadicNode_div_le T n p.1 p.2
  have hle' : (dyadicNode T n (p.2 / 2 ^ p.1) : ℝ) ≤ dyadicNode T (n + p.1) p.2 := hle
  refine lt_of_le_of_lt ?_ (hN n hn)
  rw [NNReal.dist_eq, NNReal.coe_min, NNReal.coe_min]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hle')]
  exact hsub

/-- **The refinement estimate.** For a bounded martingale, the left-point sums of levels `n` and
`n + i` differ in mean square by at most `E[oscₙ² Q_{n+i}]`. -/
theorem integral_sq_crossSum_sub_le [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P)
    (hK : ∀ t ω, |M t ω| ≤ K) (T : ℝ≥0) (n i : ℕ) :
    ∫ ω, (crossSum M (dyadicNode T n) (2 ^ n) ω
        - crossSum M (dyadicNode T (n + i)) (2 ^ (n + i)) ω) ^ 2 ∂P
      ≤ ∫ ω, dyadicOsc M T n ω ^ 2 * sqSum M (dyadicNode T (n + i)) (2 ^ (n + i)) ω ∂P := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hMm (s : ℝ≥0) : StronglyMeasurable (M s) := (hM.stronglyAdapted s).mono (𝓕.le s)
  have hL2 (s : ℝ≥0) : MemLp (M s) 2 P :=
    LevyQuadraticSums.memLp_of_abs_le (hMm s).aestronglyMeasurable (hK s) 2
  obtain ⟨u, hu⟩ : ∃ u, u = dyadicNode T (n + i) := ⟨_, rfl⟩
  have humono : Monotone u := hu ▸ dyadicNode_mono T (n + i)
  have huc (j : ℕ) : dyadicNode T n (j / 2 ^ i) ≤ u j := hu ▸ (dyadicNode_div_le T n i j).1
  have hufine (k : ℕ) : u (2 ^ i * k) = dyadicNode T n k := by rw [hu, dyadicNode_add_mul]
  rw [← hu]
  set H : ℕ → Ω → ℝ := fun j ω ↦ M (dyadicNode T n (j / 2 ^ i)) ω - M (u j) ω with hH
  have hHm (j : ℕ) : StronglyMeasurable[𝓕 (u j)] (H j) :=
    ((hM.stronglyAdapted _).mono (𝓕.mono (huc j))).sub
      (hM.stronglyAdapted _)
  have hHb (j : ℕ) (ω : Ω) : ‖H j ω‖ ≤ 2 * K := by
    rw [Real.norm_eq_abs]
    exact LevyQuadraticSums.abs_sub_le_two_mul hK _ _ ω
  have hdiff (ω : Ω) : crossSum M (dyadicNode T n) (2 ^ n) ω - crossSum M u (2 ^ (n + i)) ω
      = ∑ j ∈ range (2 ^ (n + i)), H j ω * (M (u (j + 1)) ω - M (u j) ω) := by
    have h := sum_range_mul_sub_eq_refine (fun k ↦ M (dyadicNode T n k) ω) (fun j ↦ M (u j) ω)
      (2 ^ n) (2 ^ i) (by positivity) fun k _ ↦ by rw [hufine]
    rw [← pow_add, add_comm i n] at h
    simp only [crossSum, hH, sub_mul, sum_sub_distrib]
    rw [h]
  have hmain := integral_sq_sum_mul_increment hM hL2 humono hHm
    (C := fun _ ↦ 2 * K) hHb (2 ^ (n + i))
  have hsq (j : ℕ) : Integrable (fun ω ↦ (H j ω * (M (u (j + 1)) ω - M (u j) ω)) ^ 2) P :=
    ((MemLp.of_bound (p := ∞) ((hHm j).mono (𝓕.le _)).aestronglyMeasurable (2 * K)
      (.of_forall (hHb j))).mul ((hL2 (u (j + 1))).sub (hL2 (u j)))).integrable_sq
  have hosc : Integrable (fun ω ↦ dyadicOsc M T n ω ^ 2 * sqSum M u (2 ^ (n + i)) ω) P := by
    refine (LevyQuadraticSums.memLp_of_abs_le
      (stronglyMeasurable_sqSum hMm _ _).aestronglyMeasurable
      (abs_sqSum_le hK u _) 1 |>.integrable le_rfl).bdd_mul
      ((measurable_dyadicOsc (fun t ↦ (hMm t).measurable) T n).pow_const 2).aestronglyMeasurable
      (c := (2 * K) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (dyadicOsc_nonneg T n ω)]
    exact pow_le_pow_left₀ (dyadicOsc_nonneg T n ω) (dyadicOsc_le hK T n ω) 2
  calc ∫ ω, (crossSum M (dyadicNode T n) (2 ^ n) ω - crossSum M u (2 ^ (n + i)) ω) ^ 2 ∂P
      = ∫ ω, ∑ j ∈ range (2 ^ (n + i)), (H j ω * (M (u (j + 1)) ω - M (u j) ω)) ^ 2 ∂P := by
        simp only [hdiff]
        rw [hmain, integral_finsetSum _ fun j _ ↦ hsq j]
    _ ≤ ∫ ω, dyadicOsc M T n ω ^ 2 * sqSum M u (2 ^ (n + i)) ω ∂P := by
        refine integral_mono (integrable_finsetSum _ fun j _ ↦ hsq j) hosc fun ω ↦ ?_
        rw [sqSum, mul_sum]
        refine sum_le_sum fun j hj ↦ ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        simp only [hH, hu]
        exact abs_le_dyadicOsc hK (mem_range.1 hj) ω

end MathFinLib
