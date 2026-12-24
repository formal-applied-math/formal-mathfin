/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CadlagGrid
public import MathFinLib.Probability.Martingales.Semimartingale.ElementaryIntegral
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Order.Interval.Set.Union

/-!
# The quadratic covariation of one càdlàg path along a sequence of grids

Fix grids of dates whose steps tend to `0`, and a càdlàg path `x` with real coordinates `xᵢ`. The
path has the covariation `q` along the grids if for each date `s ≤ T` the sums of the products of
the increments of `xᵢ` and `xⱼ`, stopped at `s`, converge to `qᵢⱼ(s)`, and the diagonal `qᵢᵢ` is
right-continuous. No probability is involved. Convergence is asked for at each date alone and need
not be uniform.

The rest follows from Cauchy's inequality for the sums. The diagonal is increasing, the increments
of `qᵢⱼ` are bounded by those of the diagonal, and so `qᵢⱼ` is right-continuous and of bounded
variation. It therefore defines a signed measure on `(0, T]`.

Two limit theorems prepare Itô's formula for one path.

* Sums of the products, weighted with the values of a càdlàg path `z` at the left ends of the cells,
  converge to the integral of `z_{s-}` against this measure. The proof replaces `z` by a step
  function.
* Sums over the cells of a remainder that is small compared with the squared increment converge to
  the sum of the remainder over the jumps.

Föllmer asks for vague convergence of the point measures with the weights `(Δx)²` at the dates of
the grid, and in several dimensions for this of all `xᵢ + xⱼ`. Here the sums stopped at each date
converge, for each pair of coordinates. In Föllmer's definition the atoms of the covariation are the
products of the jumps of the path. Here this is not part of the definition, because the formula with
the whole covariation does not need it. If the diagonal jumps by the squares of the jumps of `x`,
then `qᵢⱼ` jumps by the products `Δxᵢ Δxⱼ`. These are the atoms of its measure, and without them the
measure has none. So `qᵢⱼ` is the sum of a continuous path `qᶜᵢⱼ` and of the products of the jumps.

## Main definitions

* `HasCovariationAlong`: a path has a given covariation along the grids.
* `continuousCovariation`: the covariation without the products of the jumps.

## Main results

* `HasCovariationAlong.of_dense`: it is enough that the sums of products converge at a dense set of
  dates, if the limits are continuous.
* `HasCovariationAlong.boundedVariationOn`, `HasCovariationAlong.vectorMeasure_Ioc`: the measure of
  the covariation.
* `IsGridSequence.tendsto_pathLeftSum`: the sums with left end points against a signed measure
  converge to the integral of the left limits.
* `IsGridSequence.tendsto_sum_mul_cellProduct`: weighted sums of products of increments converge to
  an integral.
* `IsGridSequence.summable_and_tendsto_sum_remainder`: sums of a remainder over the cells converge
  to its sum over the jumps.
* `HasCovariationAlong.continuous_continuousCovariation`,
  `HasCovariationAlong.boundedVariationOn_continuousCovariation`: the continuous part is continuous
  and has bounded variation.
* `HasCovariationAlong.hasSum_leftLim_mul_jump`: an integral against the covariation is the one
  against the continuous part plus a sum over the jumps.

## References

* [H. Föllmer, *Calcul d'Itô sans probabilités*][Follmer1981]

## Tags

quadratic variation, quadratic covariation, càdlàg path, pathwise calculus, bounded variation,
signed measure, atom, continuous part, MSC 26A45, MSC 60G17
-/

@[expose] public section

open Filter Set Function MeasureTheory
open scoped NNReal ENNReal Topology

namespace MathFinLib

/-! ### Sums over a grid for one path -/

section Sums

variable {x y : ℝ≥0 → ℝ} {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {s t r : ℝ≥0}

/-- The product of two increments is at most the mean of their squares. -/
theorem abs_cellProduct_le (x y : ℝ≥0 → ℝ) (g : ℕ → ℝ≥0) (t : ℝ≥0) (k : ℕ) :
    |cellProduct x y g t k| ≤ (cellProduct x x g t k + cellProduct y y g t k) / 2 := by
  simp only [cellProduct]
  set a := x (min (g (k + 1)) t) - x (min (g k) t)
  set b := y (min (g (k + 1)) t) - y (min (g k) t)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

/-- A sum with the terms of another sum below the index `κ` and no terms above it. -/
theorem sum_range_eq_sum_range_add {F G : ℕ → ℝ} {κ n : ℕ} (hκ : κ < n) (h1 : ∀ k < κ, F k = G k)
    (h2 : ∀ k > κ, F k = 0) :
    ∑ k ∈ Finset.range n, F k = ∑ k ∈ Finset.range κ, G k + F κ := by
  rw [← Finset.sum_range_add_sum_Ico F (Nat.succ_le_of_lt hκ), Finset.sum_range_succ,
    Finset.sum_congr rfl fun k hk ↦ h1 k (Finset.mem_range.1 hk),
    Finset.sum_eq_zero fun k hk ↦ h2 k (Finset.mem_Ico.1 hk).1, add_zero]

/-- The stopped sum at a date `r` in the cell `κ` is the sum over the full cells before it and the
part of the cell `κ` up to `r`. -/
private lemma pathProductSum_eq_of_cell {g : ℕ → ℝ≥0} (hg : Monotone g) {κ n : ℕ} (hκ : κ < n)
    (hr : r ∈ Ioc (g κ) (g (κ + 1))) (hrt : r ≤ t) :
    pathProductSum x y g n r
      = ∑ k ∈ Finset.range κ, cellProduct x y g t k + cellProduct x y g r κ :=
  sum_range_eq_sum_range_add hκ
    (fun _ hk ↦ cellProduct_congr hg ((hg hk).trans hr.1.le) (((hg hk).trans hr.1.le).trans hrt))
    fun _ hk ↦ cellProduct_eq_zero hg (hr.2.trans (hg hk))

/-- The product of the increments over the cell that contains `s` tends to the product of the
jumps at `s`. -/
theorem IsGridSequence.tendsto_cellProduct (hg : IsGridSequence g n) (hx : IsCadlag x)
    (hy : IsCadlag y) (hs : 0 < s) (hst : s ≤ t) :
    Tendsto (fun m ↦ cellProduct x y (g m) t (cellIndex (g m) (n m) s)) atTop
      (𝓝 ((x s - leftLim x s) * (y s - leftLim y s))) :=
  (hg.tendsto_increment hx hs hst).mul (hg.tendsto_increment hy hs hst)

/-- If the sums stopped at `s ≤ t` converge, then the sums over all cells that start before `s` have
the same limit. In them the last cell is not cut at `s`, only at `t`. -/
theorem IsGridSequence.tendsto_sum_lt (hg : IsGridSequence g n) (hx : IsCadlag x)
    (hy : IsCadlag y) (hst : s ≤ t) {a : ℝ}
    (h : Tendsto (fun m ↦ pathProductSum x y (g m) (n m) s) atTop (𝓝 a)) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m),
      if g m k < s then cellProduct x y (g m) t k else 0) atTop (𝓝 a) := by
  rcases eq_or_ne s 0 with rfl | hs
  · refine h.congr fun m ↦ ?_
    simp [pathProductSum, cellProduct]
  replace hs := pos_iff_ne_zero.2 hs
  have h1 := (h.add (hg.tendsto_cellProduct hx hy hs hst)).sub
    (hg.tendsto_cellProduct hx hy hs le_rfl)
  rw [add_sub_cancel_right] at h1
  refine h1.congr' ?_
  filter_upwards [hg.eventually_cellIndex hs] with m hm
  rw [pathProductSum_eq_of_cell (hg.mono m) hm.1 hm.2 hst,
    sum_range_eq_sum_range_add (G := cellProduct x y (g m) t) hm.1
      (fun k hk ↦ ite_eq_left ((hg.mono m hk.le).trans_lt hm.2.1))
      fun k hk ↦ ite_eq_right (hm.2.2.trans (hg.mono m hk)).not_gt, ite_eq_left hm.2.1]
  ring

/-- The same for the cells that start in `[r, s)`. -/
theorem IsGridSequence.tendsto_sum_Ico (hg : IsGridSequence g n) (hx : IsCadlag x)
    (hy : IsCadlag y) (hrs : r ≤ s) (hst : s ≤ t) {a b : ℝ}
    (hr : Tendsto (fun m ↦ pathProductSum x y (g m) (n m) r) atTop (𝓝 a))
    (hs : Tendsto (fun m ↦ pathProductSum x y (g m) (n m) s) atTop (𝓝 b)) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m),
      (Ico r s).indicator (fun _ ↦ cellProduct x y (g m) t k) (g m k)) atTop (𝓝 (b - a)) := by
  refine ((hg.tendsto_sum_lt hx hy hst hs).sub (hg.tendsto_sum_lt hx hy (hrs.trans hst) hr)).congr
    fun m ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h1 : g m k < r
  · simp [h1, h1.trans_le hrs]
  · simp [h1, not_lt.1 h1, indicator, mem_Ico]

end Sums

/-! ### Limit theorems for sums over the cells -/

section Limits

variable {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} {s t : ℝ≥0}

/-- The mass of `(a, b]` is the difference of the masses of `(0, b]` and `(0, a]`. -/
theorem vectorMeasure_Ioc_eq_sub {F : Type*} [AddCommGroup F] [TopologicalSpace F] [T2Space F]
    (μ : VectorMeasure ℝ≥0 F) {a b : ℝ≥0} (hab : a ≤ b) :
    μ (Ioc a b) = μ (Ioc 0 b) - μ (Ioc 0 a) := by
  rw [← Ioc_union_Ioc_eq_Ioc zero_le hab, VectorMeasure.of_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc measurableSet_Ioc, add_sub_cancel_left]

/-- **Left-point sums converge to the Stieltjes integral of the left limits.** Let `z` be càdlàg and
let `μ` be a signed measure of finite variation with `μ (0, s] = y s - y 0` for `s ≤ t`. Then
`∑ z(tₖ) (y(tₖ₊₁ ∧ t) - y(tₖ ∧ t))` converges to `∫_{(0,t]} z_{s-} dμ` along grids whose steps
tend to `0`. -/
theorem IsGridSequence.tendsto_pathLeftSum (hg : IsGridSequence g n) {y z : ℝ≥0 → ℝ}
    (hz : IsCadlag z) {μ : VectorMeasure ℝ≥0 ℝ} [IsFiniteMeasure μ.variation]
    (hμ : ∀ s ≤ t, μ (Ioc 0 s) = y s - y 0) :
    Tendsto (fun m ↦ pathLeftSum z y (g m) (n m) t) atTop
      (𝓝 (∫ᵛ s in Ioc 0 t, leftLim z s ∂•μ)) := by
  obtain ⟨R, hR⟩ := exists_norm_le_and_norm_leftLim_le hz t
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 zero_le).1
  -- the step functions on the cells, cut off at `t`
  set c : ℕ → ℕ → Set ℝ≥0 := fun m k ↦ Ioc (min (g m k) t) (min (g m (k + 1)) t) with hc
  set F : ℕ → ℝ≥0 → ℝ := fun m s ↦
    ∑ k ∈ Finset.range (n m), (c m k).indicator (fun _ ↦ z (g m k)) s with hF
  have hmono (m : ℕ) : Monotone fun k ↦ min (g m k) t := fun _ _ h ↦
    min_le_min_right t (hg.mono m h)
  have hzero (m : ℕ) : min (g m 0) t = 0 := by rw [hg.zero, min_eq_left zero_le]
  have hcell (m k : ℕ) (hk : k < n m) {s : ℝ≥0} (hs : s ∈ c m k) : F m s = z (g m k) :=
    sum_indicator_cell (g := fun k ↦ min (g m k) t) (hmono m) hk hs fun k ↦ z (g m k)
  have hout (m : ℕ) {s : ℝ≥0} (hs : ∀ k < n m, s ∉ c m k) : F m s = 0 :=
    Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hs k (Finset.mem_range.1 hk)) _
  have hint (m : ℕ) : ∫ᵛ s, F m s ∂•μ = pathLeftSum z y (g m) (n m) t := by
    rw [hF, VectorMeasure.integral_finsetSum _ fun k _ ↦
      (integrable_const _).indicator measurableSet_Ioc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : μ (c m k) = y (min (g m (k + 1)) t) - y (min (g m k) t) := by
      have h2 := hμ _ (min_le_right (g m (k + 1)) t)
      rw [← Ioc_union_Ioc_eq_Ioc zero_le (hmono m k.le_succ), VectorMeasure.of_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc measurableSet_Ioc,
        hμ _ (min_le_right _ _)] at h2
      linear_combination h2
    rw [VectorMeasure.integral_indicator_const _ measurableSet_Ioc, h1]
    rfl
  rw [← VectorMeasure.integral_indicator measurableSet_Ioc]
  simp only [← hint]
  refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (.of_forall fun m ↦ (Finset.measurable_fun_sum _ fun k _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    ⟨R, .of_forall fun m ↦ ae_of_all _ fun s ↦ ?_⟩ (ae_of_all _ fun s ↦ ?_)
  · by_cases hs : ∃ k < n m, s ∈ c m k
    · obtain ⟨k, hk, hs⟩ := hs
      rw [hcell m k hk hs]
      have h1 : g m k ≤ t := by
        by_contra! h
        have h2 := hs.1.trans_le (hs.2.trans (min_le_right _ _))
        rw [min_eq_right h.le] at h2
        exact lt_irrefl _ h2
      exact (hR _ h1).1
    · push Not at hs
      rw [hout m hs, norm_zero]
      exact hR0
  · by_cases hs : s ∈ Ioc 0 t
    · rw [indicator_of_mem hs]
      refine ((hz.tendsto_nhdsLT_leftLim s).comp (hg.tendsto_cell_left hs.1)).congr' ?_
      filter_upwards [hg.eventually_cellIndex hs.1] with m hm
      exact (hcell m _ hm.1 ⟨min_lt_of_left_lt hm.2.1, le_min hm.2.2 hs.2⟩).symm
    · rw [indicator_of_notMem hs]
      refine tendsto_const_nhds.congr fun m ↦ (hout m fun k _ hk ↦ hs ?_).symm
      exact ⟨zero_le.trans_lt hk.1, hk.2.trans (min_le_right _ _)⟩

/-- The integral of the left limits of a càdlàg path over `(0, t]` depends only on the values of the
measure on the intervals `(0, s]`. -/
theorem setIntegral_leftLim_congr {z : ℝ≥0 → ℝ} (hz : IsCadlag z) {μ ν : VectorMeasure ℝ≥0 ℝ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ s ≤ t, μ (Ioc 0 s) = ν (Ioc 0 s)) :
    ∫ᵛ s in Ioc 0 t, leftLim z s ∂•μ = ∫ᵛ s in Ioc 0 t, leftLim z s ∂•ν :=
  tendsto_nhds_unique
    (isGridSequence_dyadic.tendsto_pathLeftSum (y := fun s ↦ μ (Ioc 0 s)) hz (by simp))
    (isGridSequence_dyadic.tendsto_pathLeftSum hz fun s hs ↦ by simp [h s hs])

/-- **A càdlàg path is close to a step function.** There are finitely many dates from `0` to `t`
such that the path moves by at most `ε` from each date up to the next one, that one excluded. The
left limits are then close to the left-continuous step function with the same values. -/
theorem exists_step_near {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E} (hx : IsCadlag x)
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℕ → ℝ≥0) (N : ℕ), Monotone u ∧ u 0 = 0 ∧ u N = t ∧ ∀ i < N,
      (∀ r ∈ Ico (u i) (u (i + 1)), ‖x r - x (u i)‖ ≤ ε) ∧
      ∀ r ∈ Ioc (u i) (u (i + 1)), ‖leftLim x r - x (u i)‖ ≤ ε := by
  classical
  obtain ⟨δ, hδ, hx'⟩ := exists_norm_sub_le_of_jump_le hx t (ε := ε / 3) (by positivity)
  set J := finite_setOf_le_norm_jump hx t (ε := ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_ge (t / δ)
  -- a grid through the large jumps and the multiples of `δ`
  obtain ⟨u, N, hu⟩ := exists_isGrid
    (J.toFinset ∪ (Finset.range (M + 1)).image fun k : ℕ ↦ (k : ℝ≥0) * δ) t
  have hgap {i : ℕ} {r : ℝ≥0} (hr : r ∈ J.toFinset ∪ (Finset.range (M + 1)).image fun k : ℕ ↦
      (k : ℝ≥0) * δ) (h : r < u (i + 1)) : r ≤ u i := (hu.le_or_le r hr i).resolve_right h.not_ge
  have key {i : ℕ} {r : ℝ≥0} (hr : r ∈ Ico (u i) (u (i + 1))) : ‖x r - x (u i)‖ ≤ ε := by
    have hrt : r ≤ t := hr.2.le.trans (hu.le _)
    refine (hx' (u i) r hr.1 hrt ?_ fun s hs ↦ ?_).trans_eq (by ring)
    · set k := ⌊r / δ⌋₊
      have h1 : (k : ℝ≥0) * δ ≤ r := (le_div_iff₀ hδ).1 (Nat.floor_le zero_le)
      have h2 : r < (k + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
      have hk : k ≤ M := Nat.floor_le_of_le (((div_le_div_iff_of_pos_right hδ).2 hrt).trans hM)
      have h3 : (k : ℝ≥0) * δ ≤ u i := hgap (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk)))) (h1.trans_lt hr.2)
      calc r ≤ k * δ + δ := by rw [← add_one_mul]; exact h2.le
        _ ≤ u i + δ := by gcongr
    · by_contra! h
      exact hs.1.not_ge (hgap (Finset.mem_union_left _ (J.mem_toFinset.2 ⟨hs.2.trans hrt, h.le⟩))
        (hs.2.trans_lt hr.2))
  refine ⟨u, N, hu.mono, hu.zero, hu.eq_of_le N le_rfl,
    fun i _ ↦ ⟨fun r hr ↦ key hr, fun r hr ↦ ?_⟩⟩
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hr.1⟩
  refine le_of_tendsto ((hx.tendsto_nhdsLT_leftLim r).sub_const _).norm ?_
  filter_upwards [Ico_mem_nhdsLT hr.1] with v hv using key ⟨hv.1, hv.2.trans_le hr.2⟩

/-- The left limits of a càdlàg path form a measurable function. -/
theorem stronglyMeasurable_leftLim {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E}
    (hx : IsCadlag x) : StronglyMeasurable (leftLim x) := by
  refine stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) r ↦ x (r - 1 / ((n : ℝ≥0) + 1)))
    (fun n ↦ hx.isRightContinuous.stronglyMeasurable.comp_measurable
      (measurable_id.sub_const _)) (tendsto_pi_nhds.2 fun r ↦ ?_)
  rcases eq_or_ne r 0 with rfl | hr
  · simp [leftLim_eq_of_isBot (fun _ ↦ zero_le : IsBot (0 : ℝ≥0))]
  refine (hx.tendsto_nhdsLT_leftLim r).comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦
    tsub_lt_self (pos_iff_ne_zero.2 hr) (by positivity)⟩)
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    (f := fun _ : ℕ ↦ r)

/-- The left limits of a càdlàg path are integrable on `(0, t]` against a signed measure of finite
variation. -/
theorem integrableOn_leftLim {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (μ : VectorMeasure ℝ≥0 ℝ)
    [IsFiniteMeasure μ.variation] (t : ℝ≥0) : μ.IntegrableOn (leftLim z) (Ioc 0 t) := by
  obtain ⟨R, hR⟩ := exists_norm_le_and_norm_leftLim_le hz t
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_Ioc]
  exact Integrable.of_bound (stronglyMeasurable_leftLim hz).aestronglyMeasurable R
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hR s hs.2).2)

/-- **The integral of the left limits is close to a finite sum.** If the left limits of `z` stay
within `η` of the value at the left end of each interval of a partition of `(0, u N]`, then the
integral differs from the sum by at most `η` times the variation. -/
theorem norm_sum_sub_setIntegral_leftLim_le {z : ℝ≥0 → ℝ} (hz : IsCadlag z)
    (μ : VectorMeasure ℝ≥0 ℝ) [IsFiniteMeasure μ.variation] {u : ℕ → ℝ≥0} (hu : Monotone u)
    (hu0 : u 0 = 0) {η : ℝ} (hη : 0 ≤ η) {N : ℕ}
    (h : ∀ i < N, ∀ r ∈ Ioc (u i) (u (i + 1)), ‖leftLim z r - z (u i)‖ ≤ η) :
    ‖∑ i ∈ Finset.range N, z (u i) * μ (Ioc (u i) (u (i + 1)))
      - ∫ᵛ s in Ioc 0 (u N), leftLim z s ∂•μ‖ ≤ η * μ.variation.real (Ioc 0 (u N)) := by
  induction N with
  | zero => simp [hu0]
  | succ N ih =>
    have hd : Disjoint (Ioc 0 (u N)) (Ioc (u N) (u (N + 1))) := Ioc_disjoint_Ioc_of_le le_rfl
    have hU := Ioc_union_Ioc_eq_Ioc (zero_le (a := u N)) (hu N.le_succ)
    have h2 := (integrableOn_leftLim hz μ (u (N + 1))).mono measurableSet_Ioc
      (Ioc_subset_Ioc_left (zero_le (a := u N)))
    have h3 : z (u N) * μ (Ioc (u N) (u (N + 1)))
        = ∫ᵛ _ in Ioc (u N) (u (N + 1)), z (u N) ∂•μ := by
      rw [VectorMeasure.setIntegral_const]; simp
    rw [Finset.sum_range_succ, ← hU, VectorMeasure.setIntegral_union hd measurableSet_Ioc
      measurableSet_Ioc (integrableOn_leftLim hz μ _) h2, measureReal_union hd measurableSet_Ioc,
      mul_add, add_sub_add_comm]
    refine (norm_add_le _ _).trans (add_le_add (ih fun i hi ↦ h i (hi.trans N.lt_succ_self)) ?_)
    rw [h3, ← VectorMeasure.integral_fun_sub (integrable_const _) h2]
    refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const (C := η) fun s hs ↦ ?_).trans ?_
    · rw [norm_sub_rev]
      exact h N N.lt_succ_self s hs
    · gcongr
      exact mul_le_of_le_one_right hη ContinuousLinearMap.opNorm_lsmul_le

/-- **Weighted sums of products of increments converge to an integral.** Let the stopped sums of the
products converge to `p` at all dates up to `t`, let the sums of their absolute values stay bounded,
and let `μ` be a signed measure of finite variation with `μ (0, s] = p s` for `s ≤ t`. Then the sums
weighted with the values of a càdlàg path `z` at the left ends converge to `∫_{(0,t]} z_{s-} dμ`. -/
theorem IsGridSequence.tendsto_sum_mul_cellProduct {x y z p : ℝ≥0 → ℝ} (hg : IsGridSequence g n)
    (hx : IsCadlag x) (hy : IsCadlag y) (hz : IsCadlag z)
    (hp : ∀ s ≤ t, Tendsto (fun m ↦ pathProductSum x y (g m) (n m) s) atTop (𝓝 (p s))) {C : ℝ}
    (hC : ∀ᶠ m in atTop, ∑ k ∈ Finset.range (n m), |cellProduct x y (g m) t k| ≤ C)
    {μ : VectorMeasure ℝ≥0 ℝ} [IsFiniteMeasure μ.variation] (hμ : ∀ s ≤ t, μ (Ioc 0 s) = p s) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m), z (g m k) * cellProduct x y (g m) t k) atTop
      (𝓝 (∫ᵛ s in Ioc 0 t, leftLim z s ∂•μ)) := by
  have hμI {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ t) : μ (Ioc a b) = p b - p a := by
    rw [vectorMeasure_Ioc_eq_sub μ hab, hμ b hb, hμ a (hab.trans hb)]
  set V := μ.variation.real (Ioc 0 t)
  have hV : 0 ≤ V := measureReal_nonneg
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set η := ε / (4 * (|C| + V + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨u, N, hu, hu0, huN, hstep⟩ := exists_step_near hz t hη0
  have hut {i : ℕ} (hi : i ≤ N) : u i ≤ t := (hu hi).trans_eq huN
  -- the step function with the values of `z`, against the products and against `μ`
  have hlim : Tendsto (fun m ↦ ∑ i ∈ Finset.range N, z (u i) * ∑ k ∈ Finset.range (n m),
      (Ico (u i) (u (i + 1))).indicator (fun _ ↦ cellProduct x y (g m) t k) (g m k)) atTop
      (𝓝 (∑ i ∈ Finset.range N, z (u i) * μ (Ioc (u i) (u (i + 1))))) := by
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hi := Finset.mem_range.1 hi
    rw [hμI (hu i.le_succ) (hut hi)]
    exact (hg.tendsto_sum_Ico hx hy (hu i.le_succ) (hut hi) (hp _ (hut hi.le))
      (hp _ (hut hi))).const_mul _
  have hI := norm_sum_sub_setIntegral_leftLim_le hz μ hu hu0 hη0.le fun i hi ↦ (hstep i hi).2
  rw [huN] at hI
  have hηC : η * |C| + η * V ≤ ε / 4 := by
    rw [← mul_add, hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  filter_upwards [hC, (Metric.tendsto_nhds.1 hlim) (ε / 4) (by positivity)] with m hm hm'
  have h1 : ‖∑ k ∈ Finset.range (n m), z (g m k) * cellProduct x y (g m) t k
      - ∑ i ∈ Finset.range N, z (u i) * ∑ k ∈ Finset.range (n m),
        (Ico (u i) (u (i + 1))).indicator (fun _ ↦ cellProduct x y (g m) t k) (g m k)‖
      ≤ η * |C| := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun k _ ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self C)) hη0.le))
    rcases le_or_gt t (g m k) with hk | hk
    · simp [cellProduct_eq_zero (hg.mono m) hk]
    have hk' : g m k ∈ Ico (u 0) (u N) := ⟨by rw [hu0]; exact zero_le, by rwa [huN]⟩
    obtain ⟨i, hi, hki⟩ : ∃ i < N, g m k ∈ Ico (u i) (u (i + 1)) := by
      simpa [and_left_comm] using Ico_subset_biUnion_Ico N u hk'
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j _ hj ↦ ?_,
      indicator_of_mem hki, ← sub_mul, norm_mul, Real.norm_eq_abs (cellProduct _ _ _ _ _)]
    · gcongr
      exact (hstep i hi).1 _ hki
    · have hd : Disjoint (Ico (u j) (u (j + 1))) (Ico (u i) (u (i + 1))) :=
        hu.pairwise_disjoint_on_Ico_succ hj
      rw [indicator_of_notMem fun h ↦ disjoint_left.1 hd h hki, mul_zero]
  rw [dist_eq_norm] at hm' ⊢
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    (lt_of_le_of_lt (add_le_add h1 (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      (lt_of_le_of_lt (add_le_add_right (add_le_add hm'.le hI) _) ?_))
  linarith

variable {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E}

/-- The left ends of the cells that contain `s`, stopped at `t ≥ s`, tend to `s` strictly from the
left. -/
theorem IsGridSequence.tendsto_min_cell_left (hg : IsGridSequence g n) (hs : 0 < s)
    (hst : s ≤ t) :
    Tendsto (fun m ↦ min (g m (cellIndex (g m) (n m) s)) t) atTop (𝓝[<] s) :=
  (hg.tendsto_cell_left hs).congr' ((hg.eventually_cellIndex hs).mono fun _ hm ↦
    (min_eq_left (hm.2.1.le.trans hst)).symm)

/-- **Sums of a remainder over the cells converge to its sum over the jumps.** Let `ρ s u v` be
continuous and small compared with `‖v - u‖ ^ 2` for close `u` and `v`, uniformly on bounded sets.
Let the sums of the squared increments of the càdlàg path `x` stay bounded. Then
`∑ ρ (tₖ, x(tₖ), x(tₖ₊₁))` converges to the sum of `ρ (s, x_{s-}, x_s)` over `0 < s ≤ t`, which
converges absolutely. -/
theorem IsGridSequence.summable_and_tendsto_sum_remainder (hg : IsGridSequence g n)
    (hx : IsCadlag x) {ρ : ℝ≥0 → E → E → ℝ}
    (hρ : Continuous fun p : ℝ≥0 × E × E ↦ ρ p.1 p.2.1 p.2.2)
    (hsmall : ∀ R, ∀ ε > 0, ∃ δ > 0, ∀ s ≤ t, ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖v - u‖ ≤ δ →
      |ρ s u v| ≤ ε * ‖v - u‖ ^ 2) {C : ℝ}
    (hC : ∀ᶠ m in atTop, ∑ k ∈ Finset.range (n m),
      ‖x (min (g m (k + 1)) t) - x (min (g m k) t)‖ ^ 2 ≤ C) :
    Summable (fun s : Ioc 0 t ↦ ρ s (leftLim x s) (x s)) ∧
      Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m),
        ρ (min (g m k) t) (x (min (g m k) t)) (x (min (g m (k + 1)) t))) atTop
        (𝓝 (∑' s : Ioc 0 t, ρ s (leftLim x s) (x s))) := by
  have hl (s : Ioc 0 t) := (hx.tendsto_nhdsLT_leftLim s).comp
    (hg.tendsto_min_cell_left s.2.1 s.2.2)
  have hr (s : Ioc 0 t) := (continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous s)).tendsto.comp
    (hg.tendsto_min_cell_right s.2.1 s.2.2)
  refine summable_and_tendsto_sum_of_index
    (κ := fun m (s : Ioc 0 t) ↦ cellIndex (g m) (n m) s)
    (c := fun m k ↦ ρ (min (g m k) t) (x (min (g m k) t)) (x (min (g m (k + 1)) t)))
    (d := fun m k ↦ ‖x (min (g m (k + 1)) t) - x (min (g m k) t)‖ ^ 2)
    (d' := fun s : Ioc 0 t ↦ ‖x s - leftLim x s‖ ^ 2)
    (fun s ↦ (hg.eventually_cellIndex s.2.1).mono fun _ h ↦ h.1)
    (fun s r hsr ↦ hg.eventually_cellIndex_ne s.2.1 r.2.1 (Subtype.coe_ne_coe.2 hsr))
    (fun s ↦ ?_) (fun s ↦ ((hr s).sub (hl s)).norm.pow 2) (fun _ _ ↦ by positivity) hC ?_
  · have h1 := ((hg.tendsto_min_cell_left s.2.1 s.2.2).mono_right
      nhdsWithin_le_nhds).prodMk_nhds ((hl s).prodMk_nhds (hr s))
    exact (hρ.tendsto ((s : ℝ≥0), leftLim x s, x s)).comp h1
  intro ε hε
  obtain ⟨R, hR⟩ := exists_norm_le_and_norm_leftLim_le hx t
  obtain ⟨δ, hδ, hδρ⟩ := hsmall R ε hε
  obtain ⟨η, hη, hxη⟩ := exists_norm_sub_le_of_jump_le hx t (ε := δ / 3) (by positivity)
  have hJ : {s : Ioc 0 t | δ / 3 ≤ ‖x s - leftLim x s‖}.Finite :=
    ((finite_setOf_le_norm_jump hx t (ε := δ / 3) (by positivity)).preimage
      Subtype.val_injective.injOn).subset fun s hs ↦ ⟨s.2.2, hs⟩
  refine ⟨hJ.toFinset, ?_⟩
  filter_upwards [hg.mesh t η hη] with m hm k hk hkJ
  refine hδρ _ (min_le_right _ _) _ _ (hR _ (min_le_right _ _)).1 (hR _ (min_le_right _ _)).1 ?_
  have hmono := hg.mono m k.le_succ
  refine (hxη _ _ (min_le_min_right t hmono) (min_le_right _ _) ?_ fun s hs ↦ ?_).trans_eq
    (by ring)
  · rcases le_or_gt (g m k) t with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (hm k hk h)
    · rw [min_eq_right h.le]
      exact (min_le_right _ _).trans le_self_add
  · by_contra! h
    have hst : s ≤ t := hs.2.trans (min_le_right _ _)
    have hks : g m k < s := by
      rcases min_lt_iff.1 hs.1 with h | h
      · exact h
      · exact absurd hst h.not_ge
    refine hkJ ⟨s, zero_le.trans_lt hs.1, hst⟩ (by simpa using h.le) ?_
    exact (cellIndex_eq (hg.mono m) hk ⟨hks, hs.2.trans (min_le_left _ _)⟩).symm

end Limits

/-- **A path which moves only by jumps has locally bounded variation.** If the sum of `w s` over the
times `s` in `(0, t]` converges absolutely for each `t`, it has locally bounded variation as a
function of `t`. -/
theorem locallyBoundedVariationOn_tsum_Ioc {w : ℝ≥0 → ℝ}
    (h : ∀ t : ℝ≥0, Summable fun s : Ioc 0 t ↦ w s) :
    LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ ∑' s : Ioc 0 t, w s) univ := by
  have key {u : ℝ≥0 → ℝ} (hu : ∀ t : ℝ≥0, Summable fun s : Ioc 0 t ↦ u s) (h0 : ∀ s, 0 ≤ u s) :
      LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ ∑' s : Ioc 0 t, u s) univ :=
    MonotoneOn.locallyBoundedVariationOn fun a _ b _ hab ↦
      (hu a).tsum_le_tsum_of_inj (inclusion (Ioc_subset_Ioc_right hab)) (inclusion_injective _)
        (fun s _ ↦ h0 s) (fun _ ↦ le_rfl) (hu b)
  have h1 := locallyBoundedVariationOn_sub (key (u := fun s ↦ |w s|) (fun t ↦ (h t).abs)
    fun s ↦ abs_nonneg _) (key (u := fun s ↦ |w s| - w s) (fun t ↦ (h t).abs.sub (h t))
      fun s ↦ sub_nonneg.2 (le_abs_self _))
  simpa only [(h _).abs.tsum_sub (h _), sub_sub_cancel] using h1

/-! ### Paths with a covariation along the grids -/

section Covariation

variable {ι : Type*} {x : ℝ≥0 → ι → ℝ} {q : ι → ι → ℝ≥0 → ℝ} {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
  {T r s t : ℝ≥0} {i j : ι}

/-- The path `x` has the **covariation** `q` on `[0, T]` along the grids `g`: for all `i`, `j` and
all `s ≤ T` the sums of the products of the increments of `xᵢ` and `xⱼ`, stopped at `s`, converge
to `qᵢⱼ(s)`, and the paths `qᵢᵢ` are right-continuous on `[0, T]`. -/
structure HasCovariationAlong (g : ℕ → ℕ → ℝ≥0) (n : ℕ → ℕ) (T : ℝ≥0) (x : ℝ≥0 → ι → ℝ)
    (q : ι → ι → ℝ≥0 → ℝ) : Prop where
  tendsto : ∀ i j, ∀ s ≤ T,
    Tendsto (fun m ↦ pathProductSum (x · i) (x · j) (g m) (n m) s) atTop (𝓝 (q i j s))
  rightContinuousOn : ∀ i, IsRightContinuousOn (q i i) (Iic T)

/-- The coordinates of a càdlàg path are càdlàg. -/
theorem isCadlag_coord (hx : IsCadlag x) (i : ι) : IsCadlag (x · i) :=
  hx.continuous_comp (continuous_apply i)

/-- A path is càdlàg if and only if its coordinates are. -/
theorem isCadlag_iff_coord : IsCadlag x ↔ ∀ i, IsCadlag (x · i) := by
  refine ⟨isCadlag_coord, fun hx ↦ ⟨fun s ↦ continuousWithinAt_pi.2 fun i ↦
    (hx i).isRightContinuous s, fun s ↦ ?_⟩⟩
  choose l hl using fun i ↦ (hx i).tendsto_nhdsLT s
  exact ⟨l, tendsto_pi_nhds.2 hl⟩

/-- The left limit of a càdlàg path is taken coordinate by coordinate. -/
theorem leftLim_coord (hx : IsCadlag x) (i : ι) (s : ℝ≥0) :
    leftLim (x · i) s = leftLim x s i := by
  rcases eq_or_neBot (𝓝[<] s) with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto (tendsto_pi_nhds.1 (hx.tendsto_nhdsLT_leftLim s) i)

/-- **Convergence on a dense set of times is enough** if the limits `qᵢⱼ` are continuous. The sums
for `i = j` are almost increasing in time, and the product of the increments of `xᵢ` and `xⱼ` is a
combination of the squared increments of `xᵢ`, `xⱼ` and `xᵢ + xⱼ`. -/
theorem HasCovariationAlong.of_dense (hg : IsGridSequence g n) (hx : IsCadlag x)
    (hq : ∀ i j, Continuous (q i j)) (h0 : ∀ i j, q i j 0 = 0) {D : Set ℝ≥0} (hD : Dense D)
    (h : ∀ i j, ∀ d ∈ D, Tendsto (fun m ↦ pathProductSum (x · i) (x · j) (g m) (n m) (min d T))
      atTop (𝓝 (q i j (min d T)))) : HasCovariationAlong g n T x q := by
  refine ⟨fun i j s hs ↦ ?_, fun i ↦ (hq i i).isRightContinuous.isRightContinuousOn⟩
  have hd (i : ι) := hg.tendsto_pathProductSum_of_dense (isCadlag_coord hx i) (hq i i) (h0 i i) hD
    (h i i) hs
  have e (m : ℕ) (s : ℝ≥0) : pathProductSum (fun s ↦ x s i + x s j) (fun s ↦ x s i + x s j) (g m)
      (n m) s = pathProductSum (x · i) (x · i) (g m) (n m) s
        + pathProductSum (x · j) (x · j) (g m) (n m) s
        + 2 * pathProductSum (x · i) (x · j) (g m) (n m) s := by
    simp only [pathProductSum, cellProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h1 := hg.tendsto_pathProductSum_of_dense
    (x := fun s ↦ x s i + x s j) (q := fun s ↦ q i i s + q j j s + 2 * q i j s)
    ((isCadlag_coord hx i).add (isCadlag_coord hx j))
    (((hq i i).add (hq j j)).add ((hq i j).const_mul 2)) (by simp [h0]) hD (fun d hd ↦ by
      simpa only [e] using ((h i i d hd).add (h j j d hd)).add ((h i j d hd).const_mul 2)) hs
  simp only [e] at h1
  refine (((h1.sub (hd i)).sub (hd j)).div_const 2).congr' (.of_forall fun m ↦ by ring) |>.trans ?_
  rw [show (q i i s + q j j s + 2 * q i j s - q i i s - q j j s) / 2 = q i j s by ring]

namespace HasCovariationAlong

variable (h : HasCovariationAlong g n T x q)

include h

/-- The covariation starts at `0`. -/
theorem apply_zero (i j : ι) : q i j 0 = 0 :=
  tendsto_nhds_unique (h.tendsto i j 0 zero_le) (by simp [pathProductSum, cellProduct])

variable (hg : IsGridSequence g n) (hx : IsCadlag x)

include hg hx

/-- **The increments of the covariation without the last jump.** Take the product of the jumps of
the path at `s` away from the increment of `qᵢⱼ` over `(r, s]`. The rest is at most the mean of the
same expressions for `qᵢᵢ` and `qⱼⱼ`. -/
theorem abs_sub_sub_mul_le (i j : ι) (hrs : r < s) (hs : s ≤ T) :
    |q i j s - q i j r - (x s i - leftLim x s i) * (x s j - leftLim x s j)|
      ≤ ((q i i s - q i i r - (x s i - leftLim x s i) ^ 2)
        + (q j j s - q j j r - (x s j - leftLim x s j) ^ 2)) / 2 := by
  have hs0 : 0 < s := zero_le.trans_lt hrs
  have key (i j : ι) : Tendsto (fun m ↦ ∑ k ∈ (Finset.range (n m)).erase (cellIndex (g m) (n m) s),
      (Ico r s).indicator (fun _ ↦ cellProduct (x · i) (x · j) (g m) s k) (g m k)) atTop
      (𝓝 (q i j s - q i j r - (x s i - leftLim x s i) * (x s j - leftLim x s j))) := by
    have h1 := (hg.tendsto_sum_Ico (isCadlag_coord hx i) (isCadlag_coord hx j) hrs.le le_rfl
      (h.tendsto i j r (hrs.le.trans hs)) (h.tendsto i j s hs)).sub
      (hg.tendsto_cellProduct (isCadlag_coord hx i) (isCadlag_coord hx j) hs0 le_rfl)
    rw [leftLim_coord hx, leftLim_coord hx] at h1
    refine h1.congr' ?_
    filter_upwards [hg.eventually_cellIndex hs0, ((hg.tendsto_cell_left hs0).mono_right
      nhdsWithin_le_nhds).eventually_const_lt hrs] with m hm hm'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hm.1),
      indicator_of_mem (show g m _ ∈ Ico r s from ⟨hm'.le, hm.2.1⟩), add_sub_cancel_left]
  have h2 := ((key i i).add (key j j)).div_const 2
  simp only [← pow_two] at h2
  refine le_of_tendsto_of_tendsto' (key i j).abs h2 fun m ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hk : g m k ∈ Ico r s
  · simpa only [indicator_of_mem hk] using abs_cellProduct_le _ _ _ _ _
  · simp [indicator_of_notMem hk]

/-- An increment of the diagonal is at least the square of the last jump. -/
theorem sq_le_sub (i : ι) (hrs : r < s) (hs : s ≤ T) :
    (x s i - leftLim x s i) ^ 2 ≤ q i i s - q i i r := by
  have h1 := (abs_nonneg _).trans (h.abs_sub_sub_mul_le hg hx i i hrs hs)
  linarith

/-- The diagonal of the covariation is increasing. -/
theorem monotoneOn_self (i : ι) : MonotoneOn (q i i) (Iic T) := fun r _ s hs hrs ↦ by
  rcases hrs.eq_or_lt with rfl | hrs
  · exact le_rfl
  · linarith [h.sq_le_sub hg hx i hrs hs, sq_nonneg (x s i - leftLim x s i)]

/-- An increment of `qᵢⱼ` is at most the mean of the increments of `qᵢᵢ` and `qⱼⱼ`. -/
theorem abs_sub_le (i j : ι) (hrs : r ≤ s) (hs : s ≤ T) :
    |q i j s - q i j r| ≤ ((q i i s - q i i r) + (q j j s - q j j r)) / 2 := by
  rcases hrs.eq_or_lt with rfl | hrs
  · simp
  have h1 := h.abs_sub_sub_mul_le hg hx i j hrs hs
  set a := x s i - leftLim x s i
  set b := x s j - leftLim x s j
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

/-- The covariation, stopped at `T`, has bounded variation. -/
theorem boundedVariationOn (i j : ι) : BoundedVariationOn (fun s ↦ q i j (min s T)) univ := by
  set v : ℝ≥0 → ℝ := fun s ↦ (q i i (min s T) + q j j (min s T)) / 2 with hv
  have hm {r s : ℝ≥0} (hrs : r ≤ s) : |q i j (min s T) - q i j (min r T)| ≤ v s - v r := by
    have := h.abs_sub_le hg hx i j (min_le_min_right T hrs) (min_le_right s T)
    simp only [hv]
    linarith
  have hmono : Monotone v := fun r s hrs ↦ sub_nonneg.1 ((abs_nonneg _).trans (hm hrs))
  have hbv : BoundedVariationOn v univ := by
    refine (hmono.monotoneOn univ).boundedVariationOn (C := v T) fun s _ ↦ ?_
    have h0 : v 0 = 0 := by simp [hv, h.apply_zero]
    have h1 : v s ≤ v T := by simpa [hv] using hmono (min_le_right s T)
    rw [abs_of_nonneg (h0.symm.trans_le (hmono zero_le))]
    exact h1
  refine ((iSup_le ?_).trans_lt hbv.lt_top).ne
  rintro ⟨N, u, hu, hus⟩
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (eVariationOn.sum_le (f := v) (n := N) hu hus)
  have h1 := hm (hu k.le_succ)
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h1.trans (le_abs_self _))

/-- The covariation, stopped at `T`, is right-continuous. -/
theorem continuousWithinAt (i j : ι) (s : ℝ≥0) :
    ContinuousWithinAt (fun s ↦ q i j (min s T)) (Ici s) s := by
  rcases le_or_gt T s with hs | hs
  · refine continuousWithinAt_const.congr (fun r hr ↦ ?_) (rfl : _ = q i j (min s T))
    rw [min_eq_right hs, min_eq_right (hs.trans hr)]
  have hd (i : ι) : Tendsto (fun r ↦ q i i (min r T)) (𝓝[≥] s) (𝓝 (q i i s)) := by
    have h1 := isRightContinuousOn_iff_continuousWithinAt_inter_Ici.1 (h.rightContinuousOn i) s
      hs.le
    have h2 : Tendsto (fun r ↦ min r T) (𝓝[≥] s) (𝓝[Iic T ∩ Ici s] s) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r ↦ min r T) (𝓝 s) (𝓝 (min s T)) :=
          (continuous_id.min continuous_const).tendsto s
        rw [min_eq_left hs.le] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact ⟨min_le_right _ _, le_min hr hs.le⟩
    exact h1.tendsto.comp h2
  have h3 : Tendsto (fun r ↦ ((q i i (min r T) - q i i s) + (q j j (min r T) - q j j s)) / 2)
      (𝓝[≥] s) (𝓝 0) := by
    simpa using (((hd i).sub_const (q i i s)).add ((hd j).sub_const (q j j s))).div_const 2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h3)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.dist_eq, min_eq_left hs.le]
  exact h.abs_sub_le hg hx i j (le_min hr hs.le) (min_le_right _ _)

/-- The measure of the covariation gives `(0, s]` the mass `qᵢⱼ(s)`. -/
theorem vectorMeasure_Ioc (i j : ι) (hs : s ≤ T) :
    (h.boundedVariationOn hg hx i j).vectorMeasure (Ioc 0 s) = q i j s := by
  rw [BoundedVariationOn.vectorMeasure_Ioc _ zero_le,
    (h.continuousWithinAt hg hx i j s).rightLim_eq, (h.continuousWithinAt hg hx i j 0).rightLim_eq,
    min_eq_left hs, min_eq_left zero_le, h.apply_zero, sub_zero]

/-- If the diagonal of the covariation jumps by the squares of the jumps of the path, then the
covariation jumps by the products of the jumps of the path. -/
theorem sub_leftLim_eq (hs0 : 0 < s) (hs : s ≤ T)
    (hj : ∀ i, q i i s - leftLim (q i i) s = (x s i - leftLim x s i) ^ 2) (i j : ι) :
    q i j s - leftLim (q i j) s = (x s i - leftLim x s i) * (x s j - leftLim x s j) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  have hl (i j : ι) : Tendsto (q i j) (𝓝[<] s) (𝓝 (leftLim (q i j) s)) := by
    refine tendsto_leftLim_of_tendsto
      ⟨_, ((h.boundedVariationOn hg hx i j).tendsto_leftLim s).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [min_eq_left ((mem_Iio.1 hr).le.trans hs)]
  have h1 := (((hl i j).const_sub (q i j s)).sub_const
    ((x s i - leftLim x s i) * (x s j - leftLim x s j))).abs
  have h2 := ((((hl i i).const_sub (q i i s)).sub_const ((x s i - leftLim x s i) ^ 2)).add
    (((hl j j).const_sub (q j j s)).sub_const ((x s j - leftLim x s j) ^ 2))).div_const 2
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [self_mem_nhdsWithin] with r hr using h.abs_sub_sub_mul_le hg hx i j hr hs)
  rw [hj, hj, sub_self, sub_self, add_zero, zero_div] at h3
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h3)

end HasCovariationAlong

end Covariation

/-! ### Atoms of a signed measure -/

section Atoms

variable {μ : VectorMeasure ℝ≥0 ℝ} {t : ℝ≥0}

/-- **Atoms and the rest.** If the atoms of `μ` in `(0, t]` lie in a countable set `J` and `φ` is
integrable on `(0, t]`, then the integral over `(0, t]` is the integral off `J` plus the sum over
the atoms, which converges absolutely. -/
theorem hasSum_mul_singleton {φ : ℝ≥0 → ℝ} (hφ : μ.IntegrableOn φ (Ioc 0 t)) {J : Set ℝ≥0}
    (hJ : J.Countable) (h0 : ∀ s ∈ Ioc 0 t, s ∉ J → μ {s} = 0) :
    HasSum (fun s : Ioc 0 t ↦ φ s * μ {(s : ℝ≥0)})
      (∫ᵛ s in Ioc 0 t, φ s ∂•μ - ∫ᵛ s in Ioc 0 t \ J, φ s ∂•μ) := by
  set S := Ioc 0 t ∩ J with hS
  have hc : S.Countable := hJ.mono inter_subset_right
  have := hc.to_subtype
  have hU : ⋃ s : S, {(s : ℝ≥0)} = S := by simp
  have h1 := VectorMeasure.hasSum_setIntegral_iUnion (μ := μ) (f := φ)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (s := fun s : S ↦ {(s : ℝ≥0)})
    (fun s ↦ measurableSet_singleton _) (fun s r h ↦ by simpa [Subtype.ext_iff] using h)
    (by rw [hU]; exact hφ.mono measurableSet_Ioc inter_subset_left)
  rw [hU] at h1
  simp only [VectorMeasure.integral_singleton, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h1
  rw [← sdiff_self_inter, ← hS, VectorMeasure.setIntegral_sdiff measurableSet_Ioc hc.measurableSet
    hφ inter_subset_left, sub_sub_cancel]
  -- from the atoms to all dates in `(0, t]`
  set a : ℝ≥0 → ℝ := (Ioc 0 t).indicator fun s ↦ φ s * μ {s} with ha
  have h2 : HasSum a (∫ᵛ s in S, φ s ∂•μ) := by
    refine (hasSum_subtype_iff_of_support_subset (s := S) fun s hs ↦ ?_).1
      (h1.congr_fun fun s ↦ by rw [ha, comp_apply, indicator_of_mem s.2.1])
    by_contra hsS
    refine hs ?_
    by_cases hst : s ∈ Ioc 0 t
    · rw [ha, indicator_of_mem hst, h0 s hst fun hsJ ↦ hsS ⟨hst, hsJ⟩, mul_zero]
    · exact indicator_of_notMem hst _
  exact hasSum_subtype_iff_indicator.2 h2

/-- The primitive `s ↦ μ (0, s]` of a signed measure of finite variation has bounded variation. -/
theorem boundedVariationOn_measure_Ioc (μ : VectorMeasure ℝ≥0 ℝ)
    [IsFiniteMeasure μ.variation] : BoundedVariationOn (fun s ↦ μ (Ioc 0 s)) univ := by
  refine ((iSup_le ?_).trans_lt (measure_lt_top μ.variation univ)).ne
  rintro ⟨N, u, hu, -⟩
  have h (i : ℕ) : edist (μ (Ioc 0 (u (i + 1)))) (μ (Ioc 0 (u i)))
      ≤ μ.variation (Ioc (u i) (u (i + 1))) := by
    rw [eDist_eq_eNorm_sub, ← vectorMeasure_Ioc_eq_sub μ (hu i.le_succ)]
    exact VectorMeasure.eNorm_measure_le_variation _ _
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  have hd : Pairwise (Function.onFun Disjoint fun i ↦ Ioc (u i) (u (i + 1))) :=
    Monotone.pairwise_disjoint_on_Ioc_succ hu
  rw [← measure_biUnion_finset (hd.set_pairwise _) fun _ _ ↦ measurableSet_Ioc]
  exact measure_mono (subset_univ _)

/-- The primitive of a signed measure of finite variation without atoms is continuous. -/
theorem continuous_measure_Ioc (μ : VectorMeasure ℝ≥0 ℝ) [IsFiniteMeasure μ.variation]
    (h0 : ∀ s, μ {s} = 0) : Continuous fun s ↦ μ (Ioc 0 s) := by
  have h1 (s : ℝ≥0) : ∫ᵛ r, (Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) r ∂•μ = μ (Ioc 0 s) := by
    rw [VectorMeasure.integral_indicator_const _ measurableSet_Ioc]; simp
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  have h2 : Tendsto (fun r ↦ ∫ᵛ v, (Ioc 0 r).indicator (fun _ ↦ (1 : ℝ)) v ∂•μ) (𝓝 s)
      (𝓝 (∫ᵛ v, (Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) v ∂•μ)) := by
    refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (.of_forall fun r ↦ (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
      ⟨1, .of_forall fun r ↦ ae_of_all _ fun v ↦ ?_⟩ ?_
    · by_cases hv : v ∈ Ioc 0 r <;> simp [hv]
    · have hs : ∀ᵐ v ∂μ.variation, v ≠ s := by
        rw [ae_iff]
        simp [h0]
      filter_upwards [hs] with v hv
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne hv with hv | hv
      · filter_upwards [Ioi_mem_nhds hv] with r hr
        simp [indicator, hv.le, (mem_Ioi.1 hr).le]
      · filter_upwards [Iio_mem_nhds hv] with r hr
        simp [indicator, hv.not_ge, (mem_Iio.1 hr).not_ge]
  simpa only [ContinuousAt, h1] using h2

end Atoms

/-! ### The continuous part of the covariation -/

section ContinuousPart

variable {ι : Type*} {x : ℝ≥0 → ι → ℝ} {q : ι → ι → ℝ≥0 → ℝ} {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
  {s t T : ℝ≥0}

/-- The **continuous part** of the covariation: `qᵢⱼ(s)` without the products `Δxᵢ Δxⱼ` of the
jumps at the dates in `(0, s]`. -/
noncomputable def continuousCovariation (x : ℝ≥0 → ι → ℝ) (q : ι → ι → ℝ≥0 → ℝ) (i j : ι)
    (s : ℝ≥0) : ℝ :=
  q i j s - ∑' r : Ioc 0 s, (x r i - leftLim x r i) * (x r j - leftLim x r j)

namespace HasCovariationAlong

variable (h : HasCovariationAlong g n T x q) (hg : IsGridSequence g n) (hx : IsCadlag x)
  (hj : ∀ i, ∀ s ∈ Ioc 0 T, q i i s - leftLim (q i i) s = (x s i - leftLim x s i) ^ 2)

include hj in
/-- **The atoms of the measure of the covariation.** If the diagonal of the covariation jumps by the
squares of the jumps of the path, then the atom of the measure of `qᵢⱼ` at `s` in `(0, T]` is the
product of the jumps of `xᵢ` and `xⱼ`. -/
theorem vectorMeasure_singleton (i j : ι) (hs : s ∈ Ioc 0 T) :
    (h.boundedVariationOn hg hx i j).vectorMeasure {s}
      = (x s i - leftLim x s i) * (x s j - leftLim x s j) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
  rw [BoundedVariationOn.vectorMeasure_singleton, (h.continuousWithinAt hg hx i j s).rightLim_eq,
    min_eq_left hs.2, ← h.sub_leftLim_eq hg hx hs.1 hs.2 (fun i ↦ hj i s hs) i j]
  congr 1
  refine (leftLim_eq_of_tendsto
    (((h.boundedVariationOn hg hx i j).tendsto_leftLim s).congr' ?_)).symm
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [min_eq_left ((mem_Iio.1 hr).le.trans hs.2)]

include h hg hx hj

variable [Finite ι]

/-- If the diagonal of the covariation jumps by the squares of the jumps of the path, then the sum
of the products `Δxᵢ Δxⱼ` over `(0, s]` converges absolutely. It is `qᵢⱼ(s)` less the mass of
`(0, s]` off the jump times. -/
theorem hasSum_mul_jump (i j : ι) (hs : s ≤ T) :
    HasSum (fun r : Ioc 0 s ↦ (x r i - leftLim x r i) * (x r j - leftLim x r j))
      (q i j s - (h.boundedVariationOn hg hx i j).vectorMeasure (Ioc 0 s \ leftJumpSet x)) := by
  have := Fintype.ofFinite ι
  set μ := (h.boundedVariationOn hg hx i j).vectorMeasure
  have hat (r : ℝ≥0) (hr : r ∈ Ioc 0 s) : μ {r} = _ :=
    h.vectorMeasure_singleton hg hx hj i j ⟨hr.1, hr.2.trans hs⟩
  have h1 := hasSum_mul_singleton (μ := μ) (φ := fun _ ↦ 1) (t := s) (integrable_const _)
    (countable_leftJumpSet_of_isCadlag hx) fun r hr hrJ ↦ by
      have h2 : leftLim x r = x r := not_not.1 hrJ
      rw [hat r hr, h2, sub_self, zero_mul]
  simp only [VectorMeasure.setIntegral_const, one_mul, ContinuousLinearMap.lsmul_apply, one_smul]
    at h1
  rw [h.vectorMeasure_Ioc hg hx i j hs] at h1
  exact h1.congr_fun fun r ↦ (hat r r.2).symm

/-- If the diagonal of the covariation jumps by the squares of the jumps of the path, then the
measure of `qᵢⱼ` gives `(0, s]` off the jump times the mass `qᶜᵢⱼ(s)` of the continuous part. -/
theorem vectorMeasure_sdiff (i j : ι) (hs : s ≤ T) :
    (h.boundedVariationOn hg hx i j).vectorMeasure (Ioc 0 s \ leftJumpSet x)
      = continuousCovariation x q i j s := by
  rw [continuousCovariation, (h.hasSum_mul_jump hg hx hj i j hs).tsum_eq, sub_sub_cancel]

/-- The measure of the covariation on `(0, T]` without the jump times. -/
private lemma exists_measure (i j : ι) : ∃ κ : VectorMeasure ℝ≥0 ℝ, IsFiniteMeasure κ.variation ∧
    (∀ s, κ {s} = 0) ∧ (∀ s, κ (Ioc 0 s) = continuousCovariation x q i j (min s T)) ∧
    ∀ t ≤ T, κ.restrict (Ioc 0 t) = (h.boundedVariationOn hg hx i j).vectorMeasure.restrict
      (Ioc 0 t \ leftJumpSet x) := by
  have := Fintype.ofFinite ι
  set μ := (h.boundedVariationOn hg hx i j).vectorMeasure with hμ
  have hJ : MeasurableSet (leftJumpSet x) := (countable_leftJumpSet_of_isCadlag hx).measurableSet
  have hm (s : ℝ≥0) : MeasurableSet (Ioc 0 s \ leftJumpSet x) := measurableSet_Ioc.diff hJ
  refine ⟨μ.restrict (Ioc 0 T \ leftJumpSet x), ?_, fun s ↦ ?_, fun s ↦ ?_, fun t ht ↦ ?_⟩
  · rw [VectorMeasure.variation_restrict (hm T)]
    infer_instance
  · rw [VectorMeasure.restrict_apply _ (hm T) (measurableSet_singleton s)]
    by_cases hs : s ∈ Ioc 0 T \ leftJumpSet x
    · rw [inter_eq_left.2 (singleton_subset_iff.2 hs), h.vectorMeasure_singleton hg hx hj i j hs.1,
        show leftLim x s = x s from not_not.1 hs.2, sub_self, zero_mul]
    · rw [singleton_inter_eq_empty.2 hs, VectorMeasure.empty]
  · rw [VectorMeasure.restrict_apply _ (hm T) measurableSet_Ioc, ← inter_sdiff_assoc,
      Ioc_inter_Ioc, max_self, h.vectorMeasure_sdiff hg hx hj i j (min_le_right s T)]
  · rw [VectorMeasure.restrict_restrict _ measurableSet_Ioc (hm T), ← inter_sdiff_assoc,
      Ioc_inter_Ioc, max_self, min_eq_left ht]

/-- If the diagonal of the covariation jumps by the squares of the jumps of the path, then the
continuous part of the covariation, stopped at `T`, is continuous. -/
theorem continuous_continuousCovariation (i j : ι) :
    Continuous fun s ↦ continuousCovariation x q i j (min s T) := by
  obtain ⟨κ, _, h1, h2, -⟩ := h.exists_measure hg hx hj i j
  simpa only [h2] using continuous_measure_Ioc κ h1

/-- If the diagonal of the covariation jumps by the squares of the jumps of the path, then the
continuous part of the covariation, stopped at `T`, has bounded variation. -/
theorem boundedVariationOn_continuousCovariation (i j : ι) :
    BoundedVariationOn (fun s ↦ continuousCovariation x q i j (min s T)) univ := by
  obtain ⟨κ, _, -, h2, -⟩ := h.exists_measure hg hx hj i j
  simpa only [h2] using boundedVariationOn_measure_Ioc κ

/-- **An integral against the continuous part** of the covariation is the integral against the
covariation off the jump times of the path, if the diagonal of the covariation jumps by the squares
of the jumps of the path. The integrand is the left limit of a càdlàg path. -/
theorem setIntegral_continuousCovariation {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (i j : ι) (ht : t ≤ T) :
    ∫ᵛ s in Ioc 0 t, leftLim z s
        ∂•(h.boundedVariationOn_continuousCovariation hg hx hj i j).vectorMeasure
      = ∫ᵛ s in Ioc 0 t \ leftJumpSet x, leftLim z s
        ∂•(h.boundedVariationOn hg hx i j).vectorMeasure := by
  obtain ⟨κ, _, -, h2, h3⟩ := h.exists_measure hg hx hj i j
  rw [← h3 t ht]
  refine setIntegral_leftLim_congr hz fun s _ ↦ ?_
  have hc := h.continuous_continuousCovariation hg hx hj i j
  have h0 : continuousCovariation x q i j 0 = 0 := by
    simpa using (h2 0).symm
  rw [BoundedVariationOn.vectorMeasure_Ioc _ zero_le, hc.continuousWithinAt.rightLim_eq,
    hc.continuousWithinAt.rightLim_eq, min_eq_left zero_le, h0, sub_zero, h2]

/-- **The jumps of an integral against the covariation.** If the diagonal of the covariation jumps
by the squares of the jumps of the path, then the integral of `z_{s-}` over `(0, t]` is the integral
against the continuous part plus the sum of `z_{s-} Δxᵢ Δxⱼ`, which converges absolutely. Here `z`
is a càdlàg path. -/
theorem hasSum_leftLim_mul_jump {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (i j : ι) (ht : t ≤ T) :
    HasSum (fun s : Ioc 0 t ↦
        leftLim z s * ((x s i - leftLim x s i) * (x s j - leftLim x s j)))
      (∫ᵛ s in Ioc 0 t, leftLim z s ∂•(h.boundedVariationOn hg hx i j).vectorMeasure
        - ∫ᵛ s in Ioc 0 t, leftLim z s
          ∂•(h.boundedVariationOn_continuousCovariation hg hx hj i j).vectorMeasure) := by
  have := Fintype.ofFinite ι
  rw [h.setIntegral_continuousCovariation hg hx hj hz i j ht]
  have hat (r : ℝ≥0) (hr : r ∈ Ioc 0 t) :=
    h.vectorMeasure_singleton hg hx hj i j ⟨hr.1, hr.2.trans ht⟩
  refine (hasSum_mul_singleton (integrableOn_leftLim hz _ t)
    (countable_leftJumpSet_of_isCadlag hx) fun r hr hrJ ↦ ?_).congr_fun fun r ↦ by rw [hat r r.2]
  rw [hat r hr, show leftLim x r = x r from not_not.1 hrJ, sub_self, zero_mul]

end HasCovariationAlong

end ContinuousPart

end MathFinLib
