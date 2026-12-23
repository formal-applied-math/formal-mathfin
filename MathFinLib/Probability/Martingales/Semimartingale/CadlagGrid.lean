/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import BrownianMotion.StochasticIntegral.Cadlag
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
* `IsGridSequence.tendsto_cell_left`, `IsGridSequence.tendsto_cell_right`: the ends of the cells
  that contain a date tend to it from the two sides.
* `pathProductSum_eq`: summation by parts.
* `monotone_of_tendsto_pathProductSum`: a limit of sums of squared increments is increasing.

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

end Path

/-- The left limits of a linear combination of càdlàg paths. -/
theorem leftLim_add_mul {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) (a : ℝ) (t : ℝ≥0) :
    leftLim (fun s ↦ f s + a * g s) t = leftLim f t + a * leftLim g t := by
  rcases eq_or_neBot (𝓝[<] t) with h0 | h0
  · simp only [leftLim_eq_of_eq_bot _ h0]
  · exact leftLim_eq_of_tendsto
      ((hf.tendsto_nhdsLT_leftLim t).add ((hg.tendsto_nhdsLT_leftLim t).const_mul a))

/-- A bound of a càdlàg path before the time `t` is a bound of its left limit at `t`. -/
theorem abs_leftLim_le {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {t : ℝ≥0} (ht : 0 < t) {a : ℝ}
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
tend to infinity. -/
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

/-- The right ends of the cells that contain `s`, stopped at `t ≥ s`, tend to `s` from the
right. -/
theorem IsGridSequence.tendsto_cell_right (hg : IsGridSequence g n) (hs : 0 < s) (hst : s ≤ t) :
    Tendsto (fun m ↦ min (g m (cellIndex (g m) (n m) s + 1)) t) atTop (𝓝[≥] s) := by
  have h := hg.eventually_cellIndex hs
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
    h.mono fun m hm ↦ le_min hm.2.2 hst⟩
  · filter_upwards [h] with m hm using ha.trans_le (le_min hm.2.2 hst)
  · filter_upwards [h, hg.mesh s ((a - s) / 2) (half_pos (tsub_pos_of_lt ha))] with m hm hm'
    refine (min_le_left _ _).trans_lt ((hm' _ hm.1 hm.2.1.le).trans_lt ?_)
    calc _ < s + (a - s) := add_lt_add_of_lt_of_le hm.2.1 (half_le_self zero_le)
      _ = a := add_tsub_cancel_of_le ha.le

/-- The increment of a càdlàg path over the cell that contains `s`, stopped at `t ≥ s`, tends to the
jump at `s`. -/
theorem IsGridSequence.tendsto_increment (hg : IsGridSequence g n) {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hs : 0 < s) (hst : s ≤ t) :
    Tendsto (fun m ↦ x (min (g m (cellIndex (g m) (n m) s + 1)) t)
      - x (min (g m (cellIndex (g m) (n m) s)) t)) atTop (𝓝 (x s - leftLim x s)) := by
  refine (((continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous s)).tendsto.comp
    (hg.tendsto_cell_right hs hst)).sub
    ((hx.tendsto_nhdsLT_leftLim s).comp (hg.tendsto_cell_left hs))).congr' ?_
  filter_upwards [hg.eventually_cellIndex hs] with m hm
  simp only [comp_apply, min_eq_left (hm.2.1.le.trans hst)]

end Cells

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

/-- **A limit of sums of squared increments is increasing**, for a càdlàg path and any grids whose
steps tend to `0`. The sums themselves need not be increasing in time inside a cell. -/
theorem monotone_of_tendsto_pathProductSum (hx : IsCadlag x) {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) {q : ℝ≥0 → ℝ}
    (h : ∀ t, Tendsto (fun m ↦ pathProductSum x x (g m) (n m) t) atTop (𝓝 (q t))) :
    Monotone q := by
  have hnn (g : ℕ → ℝ≥0) (t : ℝ≥0) (k : ℕ) : 0 ≤ cellProduct x x g t k := mul_self_nonneg _
  intro s t hst
  rcases eq_or_ne s 0 with rfl | hs
  · refine le_of_tendsto_of_tendsto' (h 0) (h t) fun m ↦ ?_
    rw [pathProductSum, Finset.sum_eq_zero fun k _ ↦ cellProduct_eq_zero (hg.mono m) zero_le]
    exact Finset.sum_nonneg fun k _ ↦ hnn _ _ k
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have hs := pos_iff_ne_zero.2 hs
  -- the two sums differ in the cell of `s` by a quantity which tends to `0`
  set κ : ℕ → ℕ := fun m ↦ cellIndex (g m) (n m) s
  have h0 := ((hg.tendsto_increment hx hs hst.le).mul (hg.tendsto_increment hx hs hst.le)).sub
    ((hg.tendsto_increment hx hs le_rfl).mul (hg.tendsto_increment hx hs le_rfl))
  rw [sub_self] at h0
  refine sub_nonneg.1 (le_of_tendsto_of_tendsto h0 ((h t).sub (h s)) ?_)
  filter_upwards [hg.eventually_cellIndex hs] with m ⟨hκ, hm1, hm2⟩
  have hmono := hg.mono m
  change cellProduct x x (g m) t (κ m) - cellProduct x x (g m) s (κ m) ≤ _
  rw [pathProductSum, pathProductSum, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hκ)]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ ?_)
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hik | hik
  · have h1 : g m (i + 1) ≤ s := (hmono (Nat.succ_le_of_lt hik)).trans hm1.le
    rw [cellProduct_congr hmono h1 (h1.trans hst.le), sub_self]
  · rw [cellProduct_eq_zero hmono (hm2.trans (hmono (Nat.succ_le_of_lt hik))), sub_zero]
    exact hnn _ _ i

end Sums

end MathFinLib
