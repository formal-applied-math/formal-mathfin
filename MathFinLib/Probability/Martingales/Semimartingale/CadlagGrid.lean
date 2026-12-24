/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.StochasticIntegral.Cadlag
public import MathFinLib.Probability.Brownian.UnifPart
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Càdlàg paths along a sequence of grids

This module is about one path at a time, without probability. It has the facts about càdlàg paths
and about sums over grids of dates which the stochastic integral of processes with jumps needs.

* A càdlàg path has only finitely many jumps of size at least `ε` on a bounded interval, so its
  jump times are countable.
* Each date `s > 0` lies in one cell `(gₖ, gₖ₊₁]` of a grid from `0`. When the steps tend to `0`,
  the left ends of these cells tend to `s` strictly from the left and the right ends from the right.
  So the increment of the path over this cell tends to its jump at `s`.
* The sum of the products of the increments of two paths is the increment of the product of the
  paths, minus two sums with the integrand at the left end points (summation by parts).
* A limit of the sums of the squared increments is increasing, although the sums themselves need not
  be increasing in time.

## Main definitions

* `IsGridSequence`: grids of dates from `0` whose steps tend to `0` and whose last dates tend to
  infinity.
* `cellIndex`: the index of the cell of a grid that contains a date.
* `pathLeftSum`: the sum with the integrand at the left ends of the cells.
* `cellProduct`, `pathProductSum`: the product of the increments of two paths over a cell, and the
  sum of these products.

## Main results

* `finite_setOf_le_norm_jump`, `countable_leftJumpSet_of_isCadlag`: large jumps are finitely many,
  and all jumps are countably many.
* `isGridSequence_dyadic`: the grids `i 2⁻ᵐ`, `i ≤ m 2ᵐ`.
* `isGridSequence_unifPart`: the uniform partitions of `[0, T]`, continued beyond `T`.
* `IsGridSequence.tendsto_cell_left`, `IsGridSequence.tendsto_cell_right`: the ends of the cells
  that contain a date tend to it from the two sides. `IsGridSequence.tendsto_min_cell_right` is the
  right end stopped at a later date.
* `isCadlag_comp_of_continuousOn`, `isCadlag_comp_prodMk`: a continuous function of a càdlàg path is
  càdlàg, and its left limits are the values at the left limits.
* `isCadlag_comp_of_lipschitz`: a family of càdlàg paths which is Lipschitz in a parameter stays
  càdlàg if the parameter moves along a càdlàg path.
* `exists_isCompact_subset_of_isCadlag`: on a bounded interval a path which stays with its left
  limits in an open set stays in a compact subset of it.
* `exists_norm_sub_le_of_jump_le`: a càdlàg path moves little over short intervals without a large
  jump.
* `summable_and_tendsto_sum_of_index`: if the main terms of a sequence of sums sit at moving
  indices, one for each element of a set, and the other terms are small, the sums converge to the
  sum of the limits of the main terms.
* `pathProductSum_eq`: summation by parts.
* `monotone_of_tendsto_pathProductSum`: a limit of sums of squared increments is increasing.
* `IsGridSequence.tendsto_pathProductSum_of_dense`: if the sums of squared increments converge at a
  dense set of dates to a continuous function, they converge to it at every date.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

càdlàg path, jump, left limit, grid, partition, summation by parts, quadratic variation,
MSC 60H05
-/

@[expose] public section

open Filter Set Function
open scoped NNReal Topology

namespace MathFinLib

/-! ### Jumps and left limits -/

section Path

variable {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E}

/-- A càdlàg path has finitely many jumps of size at least `ε` on `[0, T]`. -/
theorem finite_setOf_le_norm_jump (hx : IsCadlag x) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {s | s ≤ T ∧ ε ≤ ‖x s - leftLim x s‖}.Finite := by
  by_contra h
  obtain ⟨a, -, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_Icc (a := 0) (b := T)) fun s hs ↦ ⟨zero_le, hs.1⟩
  refine hx.not_accPt_largeLeftJumpSet (Metric.dist_mem_uniformity hε) a
    (ha.mono (principal_mono.2 fun s hs ↦ ?_))
  simpa [largeLeftJumpSet, dist_eq_norm] using hs.2

/-- A càdlàg path has countably many jumps. -/
theorem countable_leftJumpSet_of_isCadlag (hx : IsCadlag x) : (leftJumpSet x).Countable := by
  refine (countable_iUnion fun N : ℕ ↦ (finite_setOf_le_norm_jump hx N
    (Nat.one_div_pos_of_nat (α := ℝ) (n := N))).countable).mono fun s hs ↦ mem_iUnion.2 ?_
  have h0 : 0 < ‖x s - leftLim x s‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hs))
  obtain ⟨N, hN⟩ := exists_nat_ge s
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt h0
  refine ⟨max N M, hN.trans (by exact_mod_cast le_max_left N M), le_trans ?_ hM.le⟩
  exact Nat.one_div_le_one_div (le_max_right N M)

/-- Let a càdlàg path and its left limits stay in `D`. A function of time and space which is
continuous for the space variable in `D` gives a càdlàg path, and its left limits are the values at
the left limits of the path. -/
theorem isCadlag_comp_of_continuousOn {D : Set E} {F : Type*} [TopologicalSpace F] [T2Space F]
    (hx : IsCadlag x) (hD : ∀ s, x s ∈ D ∧ leftLim x s ∈ D) {φ : ℝ≥0 × E → F}
    (hφ : ContinuousOn φ (univ ×ˢ D)) : IsCadlag (fun s ↦ φ (s, x s)) ∧
      ∀ s, leftLim (fun s ↦ φ (s, x s)) s = φ (s, leftLim x s) := by
  have hl (s : ℝ≥0) : Tendsto (fun r ↦ φ (r, x r)) (𝓝[<] s) (𝓝 (φ (s, leftLim x s))) := by
    refine (hφ (s, leftLim x s) ⟨mem_univ _, (hD s).2⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun r ↦ ⟨mem_univ _, (hD r).1⟩⟩)
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hx.tendsto_nhdsLT_leftLim s)
  refine ⟨⟨fun s ↦ ?_, fun s ↦ ⟨_, hl s⟩⟩, fun s ↦ ?_⟩
  · refine (hφ (s, x s) ⟨mem_univ _, (hD s).1⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun r ↦ ⟨mem_univ _, (hD r).1⟩⟩)
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hx.isRightContinuous s)
  · rcases eq_or_neBot (𝓝[<] s) with h | h
    · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
    · exact leftLim_eq_of_tendsto (hl s)

/-- A continuous function of time and a càdlàg path is càdlàg, and its left limits are the values at
the left limits of the path. -/
theorem isCadlag_comp_prodMk {F : Type*} [TopologicalSpace F] [T2Space F] (hx : IsCadlag x)
    {φ : ℝ≥0 × E → F} (hφ : Continuous φ) : IsCadlag (fun s ↦ φ (s, x s)) ∧
      ∀ s, leftLim (fun s ↦ φ (s, x s)) s = φ (s, leftLim x s) :=
  isCadlag_comp_of_continuousOn hx (fun _ ↦ ⟨mem_univ _, mem_univ _⟩) hφ.continuousOn

/-- **On a bounded time interval a càdlàg path in an open set stays in a compact subset**, if its
left limits stay in the open set too. -/
theorem exists_isCompact_subset_of_isCadlag [LocallyCompactSpace E] {D : Set E} {t : ℝ≥0}
    (hx : IsCadlag x) (hD : IsOpen D) (h : ∀ s ≤ t, x s ∈ D ∧ leftLim x s ∈ D) :
    ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ s ≤ t, x s ∈ K ∧ leftLim x s ∈ K := by
  have key : ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ s ∈ Icc 0 t, x s ∈ K := by
    refine isCompact_Icc.induction_on (p := fun S ↦ ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ s ∈ S, x s ∈ K)
      ⟨∅, isCompact_empty, empty_subset _, by simp⟩ ?_ ?_ fun s hs ↦ ?_
    · rintro S T hST ⟨K, h1, h2, h3⟩
      exact ⟨K, h1, h2, fun s hs ↦ h3 s (hST hs)⟩
    · rintro S T ⟨K, h1, h2, h3⟩ ⟨K', h1', h2', h3'⟩
      exact ⟨K ∪ K', h1.union h1', union_subset h2 h2', fun s hs ↦ hs.imp (h3 s) (h3' s)⟩
    · obtain ⟨K, hK, h1, h2⟩ := exists_compact_subset hD (h s hs.2).1
      obtain ⟨K', hK', h1', h2'⟩ := exists_compact_subset hD (h s hs.2).2
      refine ⟨{r | x r ∈ K ∪ K'}, mem_nhdsWithin_of_mem_nhds ?_, K ∪ K', hK.union hK',
        union_subset h2 h2', fun r hr ↦ hr⟩
      rw [← nhdsLT_sup_nhdsGE, mem_sup]
      refine ⟨?_, ?_⟩
      · filter_upwards [(hx.tendsto_nhdsLT_leftLim s).eventually
          (mem_interior_iff_mem_nhds.1 h1')] with r hr using .inr hr
      · filter_upwards [(continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous s)).eventually
          (mem_interior_iff_mem_nhds.1 h1)] with r hr using .inl hr
  obtain ⟨K, h1, h2, h3⟩ := key
  refine ⟨K, h1, h2, fun s hs ↦ ⟨h3 s ⟨zero_le, hs⟩, ?_⟩⟩
  rcases eq_or_neBot (𝓝[<] s) with h0 | h0
  · rw [leftLim_eq_of_eq_bot _ h0]
    exact h3 s ⟨zero_le, hs⟩
  · refine h1.isClosed.mem_of_tendsto (hx.tendsto_nhdsLT_leftLim s) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h3 r ⟨zero_le, (mem_Iio.1 hr).le.trans hs⟩

/-- **The modulus of a càdlàg path.** For each `T` and `ε > 0` there is a length `δ > 0` such that
the path moves by at most `3 ε` from `a` to `b ≤ T`, if `b ≤ a + δ` and no jump in `(a, b]` is
larger than `ε`. -/
theorem exists_norm_sub_le_of_jump_le (hx : IsCadlag x) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ≥0, a ≤ b → b ≤ T → b ≤ a + δ →
      (∀ s ∈ Ioc a b, ‖x s - leftLim x s‖ ≤ ε) → ‖x b - x a‖ ≤ 3 * ε := by
  have key (s : ℝ≥0) : ∃ U, IsOpen U ∧ s ∈ U ∧ ∀ r ∈ U,
      (r < s → ‖x r - leftLim x s‖ < ε) ∧ (s ≤ r → ‖x r - x s‖ < ε) := by
    have h1 := eventually_nhdsWithin_iff.1
      ((hx.tendsto_nhdsLT_leftLim s).eventually (Metric.ball_mem_nhds _ hε))
    have h2 := eventually_nhdsWithin_iff.1 ((continuousWithinAt_Ioi_iff_Ici.1
      (hx.isRightContinuous s)).tendsto.eventually (Metric.ball_mem_nhds _ hε))
    obtain ⟨U, hU, ho, hs⟩ := eventually_nhds_iff.1 (h1.and h2)
    exact ⟨U, ho, hs, fun r hr ↦ ⟨fun h ↦ by simpa [dist_eq_norm] using (hU r hr).1 h,
      fun h ↦ by simpa [dist_eq_norm] using (hU r hr).2 h⟩⟩
  choose U hUo hsU hU using key
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := 0) (b := T)) hUo
    fun s _ ↦ mem_iUnion.2 ⟨s, hsU s⟩
  lift δ to ℝ≥0 using hδ.le
  refine ⟨δ / 2, half_pos hδ, fun a b hab hb hba hJ ↦ ?_⟩
  obtain ⟨s, hs⟩ := hδU a ⟨zero_le, hab.trans hb⟩
  have ha' := hU s a (hs (Metric.mem_ball_self hδ))
  have hb' := hU s b (hs (by
    have h1 : (b : ℝ) ≤ a + δ / 2 := by exact_mod_cast hba
    have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith))
  rcases lt_or_ge b s with h | h
  · have h1 := ha'.1 (hab.trans_lt h)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (x b) (leftLim x s) (x a)
    rw [norm_sub_rev (leftLim x s)] at h2
    linarith [hb'.1 h]
  rcases lt_or_ge a s with h' | h'
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (x b) (x s) (x a)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (x s) (leftLim x s) (x a)
    rw [norm_sub_rev (leftLim x s)] at h2
    linarith [hb'.2 h, ha'.1 h', hJ s ⟨h', h⟩]
  · have h2 := norm_sub_le_norm_sub_add_norm_sub (x b) (x s) (x a)
    rw [norm_sub_rev (x s)] at h2
    linarith [hb'.2 h, ha'.2 h']

/-- A càdlàg path and its left limits have a common bound on `[0, T]`. -/
theorem exists_norm_le_and_norm_leftLim_le (hx : IsCadlag x) (T : ℝ≥0) :
    ∃ R, ∀ s ≤ T, ‖x s‖ ≤ R ∧ ‖leftLim x s‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isBounded_image_of_isCadlag_of_isCompact hx
    (isCompact_Icc (a := 0) (b := T))).exists_norm_le
  have h (s : ℝ≥0) (hs : s ≤ T) : ‖x s‖ ≤ R := hR _ (mem_image_of_mem _ ⟨zero_le, hs⟩)
  refine ⟨R, fun s hs ↦ ⟨h s hs, ?_⟩⟩
  rcases eq_or_neBot (𝓝[<] s) with h0 | h0
  · rw [leftLim_eq_of_eq_bot _ h0]
    exact h s hs
  · refine le_of_tendsto (hx.tendsto_nhdsLT_leftLim s).norm ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using h r ((le_of_lt hr).trans hs)

end Path

/-- A right-continuous path which is nonnegative on a dense set of times is nonnegative. -/
theorem nonneg_of_isRightContinuous_of_dense {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x)
    {D : Set ℝ≥0} (hD : Dense D) (h : ∀ t ∈ D, 0 ≤ x t) (t : ℝ≥0) : 0 ≤ x t := by
  by_contra! h1
  obtain ⟨u, hu, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hx t).eventually (gt_mem_nhds h1))
  obtain ⟨d, hd, h3⟩ := hD.exists_between hu
  exact (h d hd).not_gt (h2 h3)

/-- A family of càdlàg paths, Lipschitz in a parameter, stays càdlàg if the parameter moves along a
càdlàg path. The constant may grow with the time. -/
theorem isCadlag_comp_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    {g : ℝ≥0 → E → ℝ} {k : ℝ≥0 → ℝ≥0} (hk : Monotone k) (hg : ∀ x, IsCadlag (g · x))
    (hL : ∀ t x y, |g t x - g t y| ≤ k t * ‖x - y‖) {x : ℝ≥0 → E} (hx : IsCadlag x) :
    IsCadlag fun t ↦ g t (x t) := by
  -- one estimate for limits from the right and from the left
  have key {l : Filter ℝ≥0} {T : ℝ≥0} (hl : ∀ᶠ s in l, s ≤ T) {y : E}
      (hy : Tendsto x l (𝓝 y)) {a : ℝ} (ha : Tendsto (g · y) l (𝓝 a)) :
      Tendsto (fun s ↦ g s (x s)) l (𝓝 a) := by
    have h1 : Tendsto (fun s ↦ g s (x s) - g s y) l (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s ↦ (k T : ℝ) * ‖x s - y‖) ?_ ?_
      · filter_upwards [hl] with s hs
        refine (hL s _ _).trans ?_
        gcongr
        exact hk hs
      · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hy).const_mul (k T : ℝ)
    simpa using h1.add ha
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine key (T := t + 1) ?_ (hx.isRightContinuous t) ((hg _).isRightContinuous t)
    exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t))
  · obtain ⟨y, hy⟩ := hx.tendsto_nhdsLT t
    obtain ⟨a, ha⟩ := (hg y).tendsto_nhdsLT t
    exact ⟨a, key (T := t) (eventually_nhdsWithin_of_forall fun _ ↦ le_of_lt) hy ha⟩

/-- The left limits of a linear combination of càdlàg paths. -/
theorem leftLim_add_mul {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) (a : ℝ) (t : ℝ≥0) :
    leftLim (fun s ↦ f s + a * g s) t = leftLim f t + a * leftLim g t := by
  rcases eq_or_neBot (𝓝[<] t) with h0 | h0
  · simp only [leftLim_eq_of_eq_bot _ h0]
  · exact leftLim_eq_of_tendsto
      ((hf.tendsto_nhdsLT_leftLim t).add ((hg.tendsto_nhdsLT_leftLim t).const_mul a))

/-- A bound of a càdlàg path before the time `t` is a bound of its left limit at `t`. -/
theorem abs_leftLim_le_of_forall_lt {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {t : ℝ≥0} (ht : 0 < t) {a : ℝ}
    (h : ∀ s < t, |f s| ≤ a) : |leftLim f t| ≤ a := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact le_of_tendsto (hf.tendsto_nhdsLT_leftLim t).abs (eventually_nhdsWithin_of_forall h)

/-- For an increasing path the jumps at finitely many times in `(a, t]` sum to at most the increment
over `[a, t]`. The path need not be right-continuous. -/
theorem _root_.Monotone.sum_sub_leftLim_le {q : ℝ≥0 → ℝ} (hq : Monotone q) {a : ℝ≥0}
    (F : Finset ℝ≥0) : ∀ {t : ℝ≥0}, a ≤ t → (∀ s ∈ F, s ∈ Ioc a t) →
      ∑ s ∈ F, (q s - leftLim q s) ≤ q t - q a := by
  induction F using Finset.induction_on_max with
  | empty => exact fun h _ ↦ by simpa using hq h
  | insert r F hr ih =>
    intro t _ hF
    rw [Finset.sum_insert fun h ↦ lt_irrefl r (hr r h)]
    obtain ⟨h1, h2⟩ := hF r (Finset.mem_insert_self r F)
    have hb : max a (F.sup id) < r :=
      max_lt h1 ((Finset.sup_lt_iff (zero_le.trans_lt h1)).2 hr)
    have h3 := ih (le_max_left a (F.sup id)) fun s hs ↦
      ⟨(hF s (Finset.mem_insert_of_mem hs)).1,
        (Finset.le_sup (f := id) hs).trans (le_max_right _ _)⟩
    linarith [hq.le_leftLim hb, hq h2]

/-! ### Grids whose steps tend to `0` -/

/-- Grids from `0`, increasing, whose steps on bounded intervals tend to `0` and whose last points
tend to infinity. A single grid of `[0, T]` that contains given times is an `IsGrid`, and one with a
bound on its steps is an `IsGridOfMesh`. -/
structure IsGridSequence (g : ℕ → ℕ → ℝ≥0) (n : ℕ → ℕ) : Prop where
  zero : ∀ m, g m 0 = 0
  mono : ∀ m, Monotone (g m)
  tendsto_last : Tendsto (fun m ↦ g m (n m)) atTop atTop
  mesh : ∀ T : ℝ≥0, ∀ ε > 0, ∀ᶠ m in atTop, ∀ k < n m, g m k ≤ T → g m (k + 1) ≤ g m k + ε

/-- The grids `i 2⁻ᵐ`, `i ≤ m 2ᵐ`. -/
theorem isGridSequence_dyadic :
    IsGridSequence (fun m i ↦ (i : ℝ≥0) / 2 ^ m) (fun m ↦ m * 2 ^ m) where
  zero m := by simp
  mono m i j hij := by dsimp only; gcongr
  tendsto_last := by
    refine tendsto_natCast_atTop_atTop.congr fun m ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]
  mesh T ε hε := by
    have h := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)
    filter_upwards [h.eventually (eventually_lt_nhds hε)] with m hm i _ _
    rw [Nat.cast_add, Nat.cast_one, add_div, ← one_div_pow]
    gcongr

/-- The uniform partitions of `[0, T]` into `m + 1` cells, continued with the same step to
`(m + 1) T`. -/
theorem isGridSequence_unifPart {T : ℝ≥0} (hT : 0 < T) :
    IsGridSequence (fun m ↦ unifPart T (m + 1)) fun m ↦ (m + 1) * (m + 1) where
  zero m := unifPart_zero T _
  mono m := unifPart_mono T _
  tendsto_last := by
    refine ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
      hT).congr fun m ↦ ?_
    simp only [comp_apply, unifPart, Nat.cast_mul]
    rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 m.succ_ne_zero)]
  mesh S ε hε := by
    filter_upwards [((tendsto_const_div_atTop_nhds_zero_nat T).comp
      (tendsto_add_atTop_nat 1)).eventually (eventually_lt_nhds hε)] with m hm k _ _
    refine le_trans (le_of_eq ?_) (add_le_add_right hm.le _)
    simp only [comp_apply, unifPart]
    push_cast
    ring

/-- A grid sequence stretched by a positive factor is a grid sequence. -/
theorem IsGridSequence.const_mul {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} (hg : IsGridSequence g n) {c : ℝ≥0}
    (hc : 0 < c) : IsGridSequence (fun m i ↦ c * g m i) n where
  zero m := by rw [hg.zero, mul_zero]
  mono m _ _ h := mul_le_mul_right (hg.mono m h) c
  tendsto_last := hg.tendsto_last.const_mul_atTop hc
  mesh T ε hε := by
    filter_upwards [hg.mesh (T / c) (ε / c) (div_pos hε hc)] with m hm i hi hT
    refine (mul_le_mul_right (hm i hi ((le_div_iff₀' hc).2 hT)) c).trans_eq ?_
    rw [mul_add, mul_div_cancel₀ _ hc.ne']

/-- A subsequence of a grid sequence is a grid sequence. -/
theorem IsGridSequence.comp {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} (hg : IsGridSequence g n) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsGridSequence (fun m ↦ g (φ m)) (fun m ↦ n (φ m)) where
  zero _ := hg.zero _
  mono _ := hg.mono _
  tendsto_last := hg.tendsto_last.comp hφ
  mesh T ε hε := hφ.eventually (hg.mesh T ε hε)

/-! ### The cell of a grid that contains a date -/

section Cell

variable {g : ℕ → ℝ≥0} {n k : ℕ} {s : ℝ≥0}

/-- A time after the first and up to the `n`-th point of a grid lies in a cell. -/
theorem exists_mem_cell (hg : Monotone g) (hs : s ∈ Ioc (g 0) (g n)) :
    ∃ k < n, s ∈ Ioc (g k) (g (k + 1)) := by
  rw [← hg.biUnion_Ico_Ioc_map_succ 0 n] at hs
  obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 hs
  exact ⟨k, (mem_Ico.1 hk).2, h⟩

/-- A step function on the cells takes the value of the cell. -/
theorem sum_indicator_cell (hg : Monotone g) (hk : k < n)
    (hs : s ∈ Ioc (g k) (g (k + 1))) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (Ioc (g i) (g (i + 1))).indicator (fun _ ↦ a i) s = a k := by
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk) fun j _ hj ↦ ?_, indicator_of_mem hs]
  exact indicator_of_notMem
    (fun h ↦ disjoint_left.1 (hg.pairwise_disjoint_on_Ioc_succ hj) h hs) _

open scoped Classical in
/-- The index `k` of the cell `(gₖ, gₖ₊₁]` that contains `s`, among the first `n` cells. -/
noncomputable def cellIndex (g : ℕ → ℝ≥0) (n : ℕ) (s : ℝ≥0) : ℕ :=
  Nat.findGreatest (fun k ↦ g k < s) n

/-- The index of the cell increases with the date. -/
theorem monotone_cellIndex (g : ℕ → ℝ≥0) (n : ℕ) : Monotone (cellIndex g n) := fun _ _ h ↦ by
  classical
  exact Nat.findGreatest_mono_left (fun _ hk ↦ lt_of_lt_of_le hk h) n

/-- A date lies in one cell only. -/
theorem cellIndex_eq (hg : Monotone g) (hk : k < n) (h : s ∈ Ioc (g k) (g (k + 1))) :
    cellIndex g n s = k := by
  classical
  refine Nat.findGreatest_eq_iff.2 ⟨hk.le, fun _ ↦ h.1, fun j hj _ hs ↦ ?_⟩
  exact (h.2.trans (hg hj)).not_gt hs

end Cell

section Cells

variable {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {s t : ℝ≥0}

/-- From some grid on, a date `s > 0` lies in one of the cells. -/
theorem IsGridSequence.eventually_cellIndex (hg : IsGridSequence g n) (hs : 0 < s) :
    ∀ᶠ m in atTop, cellIndex (g m) (n m) s < n m ∧
      s ∈ Ioc (g m (cellIndex (g m) (n m) s)) (g m (cellIndex (g m) (n m) s + 1)) := by
  classical
  filter_upwards [hg.tendsto_last.eventually_ge_atTop s] with m hm
  have h1 : g m (cellIndex (g m) (n m) s) < s :=
    Nat.findGreatest_spec (P := fun k ↦ g m k < s) (Nat.zero_le _) (by rwa [hg.zero])
  have h2 : cellIndex (g m) (n m) s < n m := by
    refine lt_of_le_of_ne (Nat.findGreatest_le _) fun h ↦ ?_
    rw [h] at h1
    exact hm.not_gt h1
  exact ⟨h2, h1, not_lt.1 (Nat.findGreatest_is_greatest (P := fun k ↦ g m k < s)
    (Nat.lt_succ_self _) h2)⟩

/-- The left ends of the cells that contain `s` tend to `s` strictly from the left. -/
theorem IsGridSequence.tendsto_cell_left (hg : IsGridSequence g n) (hs : 0 < s) :
    Tendsto (fun m ↦ g m (cellIndex (g m) (n m) s)) atTop (𝓝[<] s) := by
  have h := hg.eventually_cellIndex hs
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
    h.mono fun m hm ↦ hm.2.1⟩
  · filter_upwards [h, hg.mesh s ((s - a) / 2) (half_pos (tsub_pos_of_lt ha))] with m hm hm'
    have h1 := hm.2.2.trans (hm' _ hm.1 hm.2.1.le)
    rw [← NNReal.coe_lt_coe]
    have h2 : (s : ℝ) ≤ g m (cellIndex (g m) (n m) s) + (s - a) / 2 := by
      have := NNReal.coe_le_coe.2 h1
      rwa [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sub ha.le] at this
    have h3 : (a : ℝ) < s := ha
    linarith
  · filter_upwards [h] with m hm using hm.2.1.trans ha

/-- The right ends of the cells that contain `s` tend to `s` from the right. -/
theorem IsGridSequence.tendsto_cell_right (hg : IsGridSequence g n) (hs : 0 < s) :
    Tendsto (fun m ↦ g m (cellIndex (g m) (n m) s + 1)) atTop (𝓝[≥] s) := by
  have h := hg.eventually_cellIndex hs
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
    h.mono fun m hm ↦ hm.2.2⟩
  · filter_upwards [h] with m hm using ha.trans_le hm.2.2
  · filter_upwards [h, hg.mesh s ((a - s) / 2) (half_pos (tsub_pos_of_lt ha))] with m hm hm'
    refine (hm' _ hm.1 hm.2.1.le).trans_lt ?_
    calc _ < s + (a - s) := add_lt_add_of_lt_of_le hm.2.1 (half_le_self zero_le)
      _ = a := add_tsub_cancel_of_le ha.le

/-- The right ends of the cells that contain `s`, stopped at `t ≥ s`, tend to `s` from the
right. -/
theorem IsGridSequence.tendsto_min_cell_right (hg : IsGridSequence g n) (hs : 0 < s)
    (hst : s ≤ t) :
    Tendsto (fun m ↦ min (g m (cellIndex (g m) (n m) s + 1)) t) atTop (𝓝[≥] s) := by
  have h : ContinuousWithinAt (fun r ↦ min r t) (Ici s) s :=
    (continuous_id.min continuous_const).continuousWithinAt
  have h1 := h.tendsto_nhdsWithin (t := Ici s) fun r hr ↦ le_min hr hst
  rw [min_eq_left hst] at h1
  exact h1.comp (hg.tendsto_cell_right hs)

/-- Two different dates lie in different cells from some grid on. -/
theorem IsGridSequence.eventually_cellIndex_ne (hg : IsGridSequence g n) {r : ℝ≥0} (hs : 0 < s)
    (hr : 0 < r) (h : s ≠ r) :
    ∀ᶠ m in atTop, cellIndex (g m) (n m) s ≠ cellIndex (g m) (n m) r := by
  wlog hsr : s < r generalizing s r
  · exact (this hr hs h.symm (lt_of_le_of_ne (not_lt.1 hsr) h.symm)).mono fun m hm ↦ hm.symm
  filter_upwards [hg.eventually_cellIndex hs, ((hg.tendsto_cell_left hr).mono_right
    nhdsWithin_le_nhds).eventually_const_lt hsr] with m h1 h2 h3
  rw [← h3] at h2
  exact h2.not_gt h1.2.1

/-- The increment of a càdlàg path over the cell that contains `s`, stopped at `t ≥ s`, tends to the
jump at `s`. -/
theorem IsGridSequence.tendsto_increment (hg : IsGridSequence g n) {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hs : 0 < s) (hst : s ≤ t) :
    Tendsto (fun m ↦ x (min (g m (cellIndex (g m) (n m) s + 1)) t)
      - x (min (g m (cellIndex (g m) (n m) s)) t)) atTop (𝓝 (x s - leftLim x s)) := by
  refine (((continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous s)).tendsto.comp
    (hg.tendsto_min_cell_right hs hst)).sub
    ((hx.tendsto_nhdsLT_leftLim s).comp (hg.tendsto_cell_left hs))).congr' ?_
  filter_upwards [hg.eventually_cellIndex hs] with m hm
  simp only [comp_apply, min_eq_left (hm.2.1.le.trans hst)]

end Cells

/-! ### Sums over the cells and sums over the jumps -/

/-- **Sums whose main terms sit at finitely many moving indices.** For each `s` in a set `S` the
`m`-th sum has one index `κ m s`, different ones for different `s`, and the term there converges.
All other terms are small compared with terms `d` whose sum stays bounded: for each `ε` finitely
many `s` suffice. Then the family of the limits is summable, and the sums converge to its sum. -/
theorem summable_and_tendsto_sum_of_index {S : Type*} {κ : ℕ → S → ℕ} {n : ℕ → ℕ}
    {c d : ℕ → ℕ → ℝ} {c' d' : S → ℝ} {C : ℝ} (hκ : ∀ s, ∀ᶠ m in atTop, κ m s < n m)
    (hne : ∀ s r, s ≠ r → ∀ᶠ m in atTop, κ m s ≠ κ m r)
    (hc : ∀ s, Tendsto (fun m ↦ c m (κ m s)) atTop (𝓝 (c' s)))
    (hd : ∀ s, Tendsto (fun m ↦ d m (κ m s)) atTop (𝓝 (d' s))) (hd0 : ∀ m k, 0 ≤ d m k)
    (hC : ∀ᶠ m in atTop, ∑ k ∈ Finset.range (n m), d m k ≤ C)
    (h : ∀ ε > 0, ∃ J : Finset S, ∀ᶠ m in atTop, ∀ k < n m, (∀ s ∈ J, k ≠ κ m s) →
      |c m k| ≤ ε * d m k) :
    Summable c' ∧
      Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m), c m k) atTop (𝓝 (∑' s, c' s)) := by
  classical
  have hinj (J : Finset S) : ∀ᶠ m in atTop, InjOn (κ m) J ∧ J.image (κ m) ⊆ Finset.range (n m) := by
    have h1 : ∀ᶠ m in atTop, ∀ s ∈ J, κ m s < n m := J.eventually_all.2 fun s _ ↦ hκ s
    have h2 : ∀ᶠ m in atTop, ∀ s ∈ J, ∀ r ∈ J, s ≠ r → κ m s ≠ κ m r :=
      J.eventually_all.2 fun s _ ↦ J.eventually_all.2 fun r _ ↦ by
        by_cases hsr : s = r
        · simp [hsr]
        · exact (hne s r hsr).mono fun m hm _ ↦ hm
    filter_upwards [h1, h2] with m h1 h2
    refine ⟨fun s hs r hr hsr ↦ not_not.1 fun hn ↦ h2 s hs r hr hn hsr, fun k hk ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 (h1 s hs)
  have hd'0 (s : S) : 0 ≤ d' s := ge_of_tendsto' (hd s) fun m ↦ hd0 _ _
  have hdJ (J : Finset S) : ∑ s ∈ J, d' s ≤ C := by
    refine le_of_tendsto (tendsto_finsetSum J fun s _ ↦ hd s) ?_
    filter_upwards [hinj J, hC] with m h1 h2
    rw [← Finset.sum_image h1.1]
    exact (Finset.sum_le_sum_of_subset_of_nonneg h1.2 fun k _ _ ↦ hd0 m k).trans h2
  have hds : Summable d' := summable_of_sum_le hd'0 hdJ
  have hC0 : 0 ≤ C := by simpa using hdJ ∅
  have hsmall {ε : ℝ} {J : Finset S} (hJ : ∀ᶠ m in atTop, ∀ k < n m, (∀ s ∈ J, k ≠ κ m s) →
      |c m k| ≤ ε * d m k) {s : S} (hs : s ∉ J) : |c' s| ≤ ε * d' s := by
    refine le_of_tendsto_of_tendsto (hc s).abs ((hd s).const_mul ε) ?_
    have h1 : ∀ᶠ m in atTop, ∀ r ∈ J, κ m s ≠ κ m r :=
      J.eventually_all.2 fun r hr ↦ hne s r (ne_of_mem_of_not_mem hr hs).symm
    filter_upwards [hJ, h1, hκ s] with m h1 h2 h3 using h1 _ h3 h2
  have hcs : Summable c' := by
    obtain ⟨J, hJ⟩ := h 1 one_pos
    refine Summable.of_norm_bounded_eventually (hds.mul_left 1) ?_
    filter_upwards [J.finite_toSet.compl_mem_cofinite] with s hs using hsmall hJ hs
  refine ⟨hcs, Metric.tendsto_atTop'.2 fun ε hε ↦ ?_⟩
  set η := ε / (4 * (C + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨J, hJ⟩ := h η hη0
  have h1 : ‖∑' s, c' s - ∑ s ∈ J, c' s‖ ≤ η * C := by
    rw [← hcs.sum_add_tsum_subtype_compl J, add_sub_cancel_left]
    have h2 := hds.subtype (· ∉ J)
    refine (tsum_of_norm_bounded (h2.hasSum.mul_left η) fun s ↦ hsmall hJ s.2).trans ?_
    gcongr
    refine h2.tsum_le_of_sum_le fun F ↦ ?_
    exact (Finset.sum_map F (Embedding.subtype _) d').symm.trans_le (hdJ _)
  have h2 := (Metric.tendsto_nhds.1 (tendsto_finsetSum J fun s _ ↦ hc s)) (ε / 4) (by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hinj J |>.and (hJ.and (hC.and h2)))
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨⟨h3, h4⟩, h5, h6, h7⟩ := hm₀ m hm.le
  have h8 : ‖∑ k ∈ Finset.range (n m), c m k - ∑ s ∈ J, c m (κ m s)‖ ≤ η * C := by
    rw [← Finset.sum_image (f := c m) h3, ← Finset.sum_sdiff h4, add_sub_cancel_right]
    calc _ ≤ ∑ k ∈ Finset.range (n m) \ J.image (κ m), η * d m k := by
          refine norm_sum_le_of_le _ fun k hk ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] at hk
          exact h5 k hk.1 fun s hs hks ↦ hk.2 ⟨s, hs, hks.symm⟩
      _ ≤ η * C := by
          rw [← Finset.mul_sum]
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun k _ _ ↦ hd0 m k).trans h6
  have h9 : η * C ≤ ε / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [dist_eq_norm] at h7 ⊢
  have h10 := norm_sub_le_norm_sub_add_norm_sub (∑ k ∈ Finset.range (n m), c m k)
    (∑ s ∈ J, c m (κ m s)) (∑' s, c' s)
  have h11 := norm_sub_le_norm_sub_add_norm_sub (∑ s ∈ J, c m (κ m s)) (∑ s ∈ J, c' s)
    (∑' s, c' s)
  rw [norm_sub_rev (∑ s ∈ J, c' s)] at h11
  linarith

/-! ### Sums over a grid for one path -/

section Sums

/-- The sum `∑ y(tₖ) (x(tₖ₊₁ ∧ t) - x(tₖ ∧ t))` over the first `n` steps of a grid. -/
noncomputable def pathLeftSum (y x : ℝ≥0 → ℝ) (g : ℕ → ℝ≥0) (n : ℕ) (t : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range n, y (g k) * (x (min (g (k + 1)) t) - x (min (g k) t))

/-- The product of the increments of `x` and `y` over the cell `(gₖ, gₖ₊₁]`, stopped at `t`. -/
noncomputable def cellProduct (x y : ℝ≥0 → ℝ) (g : ℕ → ℝ≥0) (t : ℝ≥0) (k : ℕ) : ℝ :=
  (x (min (g (k + 1)) t) - x (min (g k) t)) * (y (min (g (k + 1)) t) - y (min (g k) t))

/-- The sum of the products of the increments of `x` and `y` over the first `n` steps of a grid,
stopped at `t`. -/
noncomputable def pathProductSum (x y : ℝ≥0 → ℝ) (g : ℕ → ℝ≥0) (n : ℕ) (t : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range n, cellProduct x y g t k

variable {x y : ℝ≥0 → ℝ} {g : ℕ → ℝ≥0} {s t : ℝ≥0} {k : ℕ}

/-- A cell that starts at `t` or later contributes nothing to a sum stopped at `t`. -/
theorem cellProduct_eq_zero (hg : Monotone g) (h : t ≤ g k) : cellProduct x y g t k = 0 := by
  simp [cellProduct, h, h.trans (hg k.le_succ)]

/-- Below the end of a cell, stopping at a later date makes no difference. -/
theorem cellProduct_congr (hg : Monotone g) (hs : g (k + 1) ≤ s) (ht : g (k + 1) ≤ t) :
    cellProduct x y g s k = cellProduct x y g t k := by
  have h := hg k.le_succ
  simp only [cellProduct, min_eq_left hs, min_eq_left ht, min_eq_left (h.trans hs),
    min_eq_left (h.trans ht)]

/-- **Summation by parts**: the sum of the products of the increments is the increment of the
product minus the two sums with the integrand at the left end points. -/
theorem pathProductSum_eq (x y : ℝ≥0 → ℝ) (hg : Monotone g) (h0 : g 0 = 0) (n : ℕ) (t : ℝ≥0) :
    pathProductSum x y g n t = x (min (g n) t) * y (min (g n) t) - x 0 * y 0
      - pathLeftSum y x g n t - pathLeftSum x y g n t := by
  have h := Finset.sum_range_sub (fun k ↦ x (min (g k) t) * y (min (g k) t)) n
  rw [h0, min_eq_left zero_le] at h
  rw [pathProductSum, pathLeftSum, pathLeftSum, ← h, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cellProduct]
  rcases le_total (g k) t with h1 | h1
  · rw [min_eq_left h1]
    ring
  · rw [min_eq_right h1, min_eq_right (h1.trans (hg k.le_succ))]
    ring

/-- **The sums of squared increments are almost increasing in time.** For a càdlàg path the sum
stopped at `t ≥ s` is at least the sum stopped at `s`, up to an error that tends to `0` along the
grids. The two sums differ in the cell of `s` by the error, and in the later cells by squares. -/
theorem IsGridSequence.exists_tendsto_zero_le_sub {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) (hx : IsCadlag x) (hst : s ≤ t) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m in atTop,
      e m ≤ pathProductSum x x (g m) (n m) t - pathProductSum x x (g m) (n m) s := by
  have hnn (g : ℕ → ℝ≥0) (t : ℝ≥0) (k : ℕ) : 0 ≤ cellProduct x x g t k := mul_self_nonneg _
  rcases eq_or_ne s 0 with rfl | hs
  · refine ⟨0, tendsto_const_nhds, .of_forall fun m ↦ ?_⟩
    rw [pathProductSum, pathProductSum,
      Finset.sum_eq_zero fun k _ ↦ cellProduct_eq_zero (hg.mono m) zero_le, sub_zero]
    exact Finset.sum_nonneg fun k _ ↦ hnn _ _ k
  have hs := pos_iff_ne_zero.2 hs
  set κ : ℕ → ℕ := fun m ↦ cellIndex (g m) (n m) s
  have h0 := ((hg.tendsto_increment hx hs hst).mul (hg.tendsto_increment hx hs hst)).sub
    ((hg.tendsto_increment hx hs le_rfl).mul (hg.tendsto_increment hx hs le_rfl))
  rw [sub_self] at h0
  refine ⟨_, h0, ?_⟩
  filter_upwards [hg.eventually_cellIndex hs] with m ⟨hκ, hm1, hm2⟩
  have hmono := hg.mono m
  change cellProduct x x (g m) t (κ m) - cellProduct x x (g m) s (κ m) ≤ _
  rw [pathProductSum, pathProductSum, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hκ)]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ ?_)
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hik | hik
  · have h1 : g m (i + 1) ≤ s := (hmono (Nat.succ_le_of_lt hik)).trans hm1.le
    rw [cellProduct_congr hmono h1 (h1.trans hst), sub_self]
  · rw [cellProduct_eq_zero hmono (hm2.trans (hmono (Nat.succ_le_of_lt hik))), sub_zero]
    exact hnn _ _ i

/-- **A limit of sums of squared increments is increasing**, for a càdlàg path and any grids whose
steps tend to `0`. The sums themselves need not be increasing in time inside a cell. -/
theorem monotone_of_tendsto_pathProductSum (hx : IsCadlag x) {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) {q : ℝ≥0 → ℝ}
    (h : ∀ t, Tendsto (fun m ↦ pathProductSum x x (g m) (n m) t) atTop (𝓝 (q t))) :
    Monotone q := fun s t hst ↦
  have ⟨_, he, h1⟩ := hg.exists_tendsto_zero_le_sub hx hst
  sub_nonneg.1 (le_of_tendsto_of_tendsto he ((h t).sub (h s)) h1)

/-- **Sums of squared increments which converge on a dense set of times converge at all times**, if
the limit is continuous. They are almost increasing in time, and so they are squeezed between the
sums at two times of the dense set. -/
theorem IsGridSequence.tendsto_pathProductSum_of_dense {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) (hx : IsCadlag x) {q : ℝ≥0 → ℝ} (hq : Continuous q) (h0 : q 0 = 0)
    {T : ℝ≥0} {D : Set ℝ≥0} (hD : Dense D) (h : ∀ d ∈ D, Tendsto (fun m ↦
      pathProductSum x x (g m) (n m) (min d T)) atTop (𝓝 (q (min d T)))) (ht : t ≤ T) :
    Tendsto (fun m ↦ pathProductSum x x (g m) (n m) t) atTop (𝓝 (q t)) := by
  have hq' : ContinuousAt (fun s ↦ q (min s T)) t :=
    (hq.comp (continuous_id.min continuous_const)).continuousAt
  have ht' : q (min t T) = q t := by rw [min_eq_left ht]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rcases eq_or_ne t 0 with rfl | h1
    · refine .of_forall fun m ↦ ha.trans_eq ?_
      rw [h0, pathProductSum, Finset.sum_eq_zero fun k _ ↦ cellProduct_eq_zero (hg.mono m) zero_le]
    obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds (hq'.eventually (lt_mem_nhds (ha.trans_eq
      ht'.symm))) ⟨0, pos_iff_ne_zero.2 h1⟩
    obtain ⟨d, hd, hd'⟩ := hD.exists_between hl
    obtain ⟨e, he, h2⟩ := hg.exists_tendsto_zero_le_sub hx (hd'.2.le : d ≤ t)
    have h3 := (h d hd).add he
    rw [min_eq_left (hd'.2.le.trans ht), add_zero] at h3
    have h4 : a < q (min d T) := hl' ⟨hd'.1, hd'.2.le⟩
    rw [min_eq_left (hd'.2.le.trans ht)] at h4
    filter_upwards [h2, h3.eventually (lt_mem_nhds h4)] with m h2 h3 using by linarith
  · obtain ⟨l, hl, hl'⟩ := exists_Ico_subset_of_mem_nhds (hq'.eventually (gt_mem_nhds (ht'.trans_lt
      ha))) (exists_gt t)
    obtain ⟨d, hd, hd'⟩ := hD.exists_between hl
    obtain ⟨e, he, h2⟩ := hg.exists_tendsto_zero_le_sub hx (le_min hd'.1.le ht)
    have h3 := (h d hd).sub he
    rw [sub_zero] at h3
    have h4 : q (min d T) < a := hl' ⟨hd'.1.le, hd'.2⟩
    filter_upwards [h2, h3.eventually (gt_mem_nhds h4)] with m h2 h3 using by linarith

end Sums

end MathFinLib
