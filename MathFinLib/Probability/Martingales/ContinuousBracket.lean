/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.QuadraticSums
public import MathFinLib.Probability.Martingales.ContinuousMartingaleLimit
public import MathFinLib.Probability.Martingales.DoleansMeasure

/-!
# The quadratic variation of a continuous martingale

A *bracket* of a process `M` is an adapted, continuous, nondecreasing process `A` with `A₀ = 0`
such that `M² − A` is a martingale (`IsBracket`). It is unique up to indistinguishability: the
difference of two brackets is a continuous martingale of locally finite variation started at `0`.

For a martingale `M` with continuous paths, `M₀ = 0` and `|M| ≤ K`, a horizon `T` and a
filtration complete for `P`, the stopped process `t ↦ M_{t∧T}` has a bracket, and the sums of
squared increments of `M` over the dyadic grids of `[0, T]` converge to it uniformly in time in
mean square. No Doob–Meyer decomposition is used: the left-point sums `∑ M_{tₖ} ΔMₖ` are
martingales, they are Cauchy in mean square by the fourth-moment bound on the sums of squared
increments, Doob's maximal inequality gives a uniformly convergent subsequence with limit `N`,
and the bracket is `M² − 2N`.

The bracket of an unbounded martingale or of a local martingale is constructed in `LocalBracket`.

## Main definitions

* `IsIncreasingProcess`: continuous, adapted, nondecreasing, started at `0`; the increasing
  processes `IsCadlagIncreasing` with continuous paths.
* `IsBracket`: `A` is a bracket of `M`.

## Main results

* `IsBracket.ae_eq`: uniqueness.
* `IsBracket.integral_eq`: `E[A_t] = E[M_t²]` when `M₀ = 0`.
* `exists_isBracket`: existence for a bounded continuous martingale, with uniform convergence of
  the sums of squared increments.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §1.5

## Tags

quadratic variation, bracket, continuous martingale, dyadic partition, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {M A A' : ℝ≥0 → Ω → ℝ} {K : ℝ}

/-- `A` is a **continuous increasing process**: adapted, with continuous nondecreasing paths,
started at `0`. Its path measures and its integral are those of `IsCadlagIncreasing`. -/
structure IsIncreasingProcess (𝓕 : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) : Prop
    extends IsCadlagIncreasing 𝓕 A where
  continuous : ∀ ω, Continuous fun t ↦ A t ω
  rightContinuous := fun ω ↦ (continuous ω).isRightContinuous

/-- `A` is a **continuous bracket** of `M`: a continuous increasing process such that `M² − A` is a
martingale. For a continuous `M` it is the quadratic variation. For an `M` with jumps it is the
predictable bracket `⟨M⟩` and not `[M, M]`: the compensated Poisson process `N_t − λt` has the
continuous bracket `λt`, and its quadratic variation is `N_t`. -/
structure IsBracket (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (M A : ℝ≥0 → Ω → ℝ) : Prop
    extends IsIncreasingProcess 𝓕 A where
  martingale : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) 𝓕 P

namespace IsBracket

theorem integrable (hA : IsBracket 𝓕 P M A) {t : ℝ≥0}
    (hM : Integrable (fun ω ↦ M t ω ^ 2) P) : Integrable (A t) P :=
  (hM.sub (hA.martingale.integrable t)).congr (.of_forall fun ω ↦ by simp)

/-- The mean of the bracket is the mean square, for a process started at `0`. -/
theorem integral_eq [IsFiniteMeasure P] (hA : IsBracket 𝓕 P M A) (h0 : ∀ ω, M 0 ω = 0)
    {t : ℝ≥0} (hM : Integrable (fun ω ↦ M t ω ^ 2) P) :
    ∫ ω, A t ω ∂P = ∫ ω, M t ω ^ 2 ∂P := by
  have h := hA.martingale.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [setIntegral_univ, h0, hA.zero] at h
  rw [integral_sub hM (hA.integrable hM)] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
    integral_zero] at h
  linarith

/-- **The bracket is unique**: two brackets of the same process are indistinguishable. -/
theorem ae_eq [IsProbabilityMeasure P] (hA : IsBracket 𝓕 P M A) (hA' : IsBracket 𝓕 P M A') :
    ∀ᵐ ω ∂P, ∀ t, A t ω = A' t ω := by
  have hD : Martingale (fun t ω ↦ A t ω - A' t ω) 𝓕 P := by
    have h := hA'.martingale.sub hA.martingale
    have e : ((fun t ω ↦ M t ω ^ 2 - A' t ω) - fun t ω ↦ M t ω ^ 2 - A t ω)
        = fun t ω ↦ A t ω - A' t ω := by
      funext t ω
      simp
    rwa [e] at h
  have hloc : IsLocalMartingale (fun t ω ↦ A t ω - A' t ω) 𝓕 P :=
    Locally.of_prop ⟨hD, fun ω ↦ ((hA.continuous ω).sub (hA'.continuous ω)).isCadlag⟩
  have h := ae_forall_eq_zero_of_isLocalMartingale_of_locallyBoundedVariation hloc
    (fun t ↦ (hA.adapted t).sub (hA'.adapted t))
    (fun ω ↦ (hA.continuous ω).sub (hA'.continuous ω))
    (fun ω ↦ locallyBoundedVariationOn_sub
      ((hA.mono ω).monotoneOn _).locallyBoundedVariationOn
      ((hA'.mono ω).monotoneOn _).locallyBoundedVariationOn)
    fun ω ↦ by simp [hA.zero ω, hA'.zero ω]
  filter_upwards [h] with ω hω t
  exact sub_eq_zero.1 (hω t)

end IsBracket

/-! ### Existence -/

/-- The left-point sum of `M` against itself over the dyadic grid of level `n`, as a process. -/
private noncomputable def dyadicCross (M : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    ℝ :=
  crossSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω

section

variable {T : ℝ≥0}

private theorem dyadicCross_eq_sum (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    dyadicCross M T n t ω = ∑ k ∈ range (2 ^ n), M (dyadicNode T n k) ω *
      (M (min (dyadicNode T n (k + 1)) t) ω - M (min (dyadicNode T n k) t) ω) := by
  unfold dyadicCross crossSum
  refine sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rcases le_total (dyadicNode T n k) t with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, min_eq_right (h.trans (dyadicNode_mono T n k.le_succ)), sub_self,
      mul_zero, mul_zero]

private theorem dyadicCross_min (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    dyadicCross M T n (min t T) ω = dyadicCross M T n t ω := by
  have h (k : ℕ) (hk : k ≤ 2 ^ n) :
      min (dyadicNode T n k) (min t T) = min (dyadicNode T n k) t := by
    rw [min_comm t, ← min_assoc, min_eq_left (dyadicNode_le hk)]
  unfold dyadicCross crossSum
  refine sum_congr rfl fun k hk ↦ ?_
  dsimp only
  rw [h k (mem_range.1 hk).le, h (k + 1) (mem_range.1 hk)]

private theorem dyadicCross_self (n : ℕ) (ω : Ω) :
    dyadicCross M T n T ω = crossSum M (dyadicNode T n) (2 ^ n) ω := by
  unfold dyadicCross crossSum
  refine sum_congr rfl fun k hk ↦ ?_
  dsimp only
  rw [min_eq_left (dyadicNode_le (mem_range.1 hk).le),
    min_eq_left (dyadicNode_le (mem_range.1 hk))]

private theorem memLp_dyadicCross [IsFiniteMeasure P] (hM : Martingale M 𝓕 P)
    (hK : ∀ t ω, |M t ω| ≤ K) (n : ℕ) (t : ℝ≥0) : MemLp (dyadicCross M T n t) 2 P := by
  have hMm (s : ℝ≥0) : StronglyMeasurable (M s) := (hM.stronglyAdapted s).mono (𝓕.le s)
  refine MemLp.of_bound (by
    unfold dyadicCross crossSum
    exact (Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
      (hMm _).mul ((hMm _).sub (hMm _))).aestronglyMeasurable)
    (∑ _k ∈ range (2 ^ n), K * (2 * K)) (.of_forall fun ω ↦ ?_)
  unfold dyadicCross crossSum
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hK _ ω) (LevyQuadraticSums.abs_sub_le_two_mul hK _ _ ω) (norm_nonneg _)
    ((abs_nonneg _).trans (hK 0 ω))

private theorem continuous_dyadicCross (hc : ∀ ω, Continuous fun t ↦ M t ω) (n : ℕ) (ω : Ω) :
    Continuous fun t ↦ dyadicCross M T n t ω := by
  unfold dyadicCross crossSum
  exact continuous_finsetSum _ fun _ _ ↦
    ((hc ω).comp (continuous_const.min continuous_id)).mul
      (((hc ω).comp (continuous_const.min continuous_id)).sub
        ((hc ω).comp (continuous_const.min continuous_id)))

private theorem dyadicCross_zero (n : ℕ) (ω : Ω) : dyadicCross M T n 0 ω = 0 := by
  unfold dyadicCross crossSum
  exact sum_eq_zero fun _ _ ↦ by simp

private theorem martingale_dyadicCross [IsFiniteMeasure P] (hM : Martingale M 𝓕 P)
    (hK : ∀ t ω, |M t ω| ≤ K) (n : ℕ) : Martingale (dyadicCross M T n) 𝓕 P := by
  have e : dyadicCross M T n = ∑ k ∈ range (2 ^ n), fun t ω ↦ M (dyadicNode T n k) ω *
      (M (min (dyadicNode T n (k + 1)) t) ω - M (min (dyadicNode T n k) t) ω) := by
    funext t ω
    simp only [dyadicCross_eq_sum, Finset.sum_apply]
  rw [e]
  exact sum_induction _ (fun X ↦ Martingale X 𝓕 P) (fun _ _ ↦ Martingale.add)
    (martingale_zero _ _ _) fun k _ ↦
      martingale_mul_increment hM (dyadicNode_mono T n k.le_succ) (hM.stronglyAdapted _)
        (C := K) fun ω ↦ hK _ ω

/-- The sum of squared increments is what the left-point sum leaves of the square. -/
private theorem sqSum_dyadic_eq (h0 : ∀ ω, M 0 ω = 0) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    sqSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω
      = M (min t T) ω ^ 2 - 2 * dyadicCross M T n t ω := by
  have h := two_mul_crossSum_add_sqSum (M := M) (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω
  simp only [dyadicNode_top, dyadicNode_zero, min_comm T, zero_min, h0, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  exact eq_sub_of_add_eq' h

/-- At a node of the grid, the sum of squared increments only sees the cells before the node. -/
private theorem sqSum_dyadic_node (n : ℕ) {a : ℕ} (ha : a ≤ 2 ^ n) (ω : Ω) :
    sqSum M (fun k ↦ min (dyadicNode T n k) (dyadicNode T n a)) (2 ^ n) ω
      = sqSum M (dyadicNode T n) a ω := by
  have hz : ∀ k ∈ range (2 ^ n), k ∉ range a →
      (M (min (dyadicNode T n (k + 1)) (dyadicNode T n a)) ω
        - M (min (dyadicNode T n k) (dyadicNode T n a)) ω) ^ 2 = 0 := fun k _ hk ↦ by
    have hak : a ≤ k := not_lt.1 (mt mem_range.2 hk)
    rw [min_eq_right (dyadicNode_mono T n hak),
      min_eq_right (dyadicNode_mono T n (hak.trans k.le_succ)), sub_self, sq, mul_zero]
  refine (sum_subset (range_mono ha) hz).symm.trans (sum_congr rfl fun k hk ↦ ?_)
  rw [min_eq_left (dyadicNode_mono T n (mem_range.1 hk).le),
    min_eq_left (dyadicNode_mono T n (mem_range.1 hk))]

/-- A function that is monotone on the dyadic nodes of `[0, T]` and continuous is monotone on
`[0, T]`. -/
private theorem monotoneOn_of_dyadicNode {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (h : ∀ m a b : ℕ, a ≤ b → b ≤ 2 ^ m → f (dyadicNode T m a) ≤ f (dyadicNode T m b)) :
    MonotoneOn f (Set.Icc 0 T) := by
  intro s hs t ht hst
  rcases eq_or_ne T 0 with hT | hT
  · rw [le_antisymm (hs.2.trans_eq hT) zero_le, le_antisymm (ht.2.trans_eq hT) zero_le]
  have hT' : (0 : ℝ) < T := by exact_mod_cast pos_iff_ne_zero.2 hT
  set c : ℝ≥0 → ℕ → ℕ := fun x m ↦ ⌊(x : ℝ) / T * 2 ^ m⌋₊ with hc
  have hcle {x : ℝ≥0} (hx : x ≤ T) (m : ℕ) : c x m ≤ 2 ^ m := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hT').2 (NNReal.coe_le_coe.2 hx))
  have hlim (x : ℝ≥0) : Tendsto (fun m ↦ dyadicNode T m (c x m)) atTop (𝓝 x) := by
    refine NNReal.tendsto_coe.1 ?_
    have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have h3 := ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (x : ℝ) / T)
      (by positivity)).comp h2).mul_const (T : ℝ)
    rw [div_mul_cancel₀ _ hT'.ne'] at h3
    exact h3.congr fun m ↦ (coe_dyadicNode T m (c x m)).symm
  refine le_of_tendsto_of_tendsto' ((hf.tendsto s).comp (hlim s))
    ((hf.tendsto t).comp (hlim t)) fun m ↦ h m _ _ ?_ (hcle ht.2 m)
  exact Nat.floor_le_floor (by gcongr)

/-- The mean square of the gap between the left-point sums of level `n` and a finer level is
at most `√(E oscₙ⁴) √(12 K⁴)`. -/
private theorem integral_sq_dyadicCross_sub_le [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P)
    (hK : ∀ t ω, |M t ω| ≤ K) {n m : ℕ} (hnm : n ≤ m) :
    ∫ ω, (dyadicCross M T n T ω - dyadicCross M T m T ω) ^ 2 ∂P
      ≤ Real.sqrt (∫ ω, dyadicOsc M T n ω ^ 4 ∂P) * Real.sqrt (12 * K ^ 4) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hMm (s : ℝ≥0) : StronglyMeasurable (M s) := (hM.stronglyAdapted s).mono (𝓕.le s)
  simp only [dyadicCross_self]
  refine (integral_sq_crossSum_sub_le hM hK T n i).trans ?_
  set f : Ω → ℝ := fun ω ↦ dyadicOsc M T n ω ^ 2 with hf
  set g : Ω → ℝ := sqSum M (dyadicNode T (n + i)) (2 ^ (n + i)) with hg
  have hfm : MemLp f 2 P := by
    refine MemLp.of_bound ((measurable_dyadicOsc (fun t ↦ (hMm t).measurable) T n).pow_const
      2).aestronglyMeasurable ((2 * K) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [hf, Real.norm_eq_abs, abs_pow, abs_of_nonneg (dyadicOsc_nonneg T n ω)]
    exact pow_le_pow_left₀ (dyadicOsc_nonneg T n ω) (dyadicOsc_le hK T n ω) 2
  have hgm : MemLp g 2 P :=
    MemLp.of_bound (stronglyMeasurable_sqSum hMm _ _).aestronglyMeasurable _
      (.of_forall fun ω ↦ abs_sqSum_le hK _ _ ω)
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
    (f := f) (g := g) (.of_forall fun ω ↦ sq_nonneg _)
    (.of_forall fun ω ↦ sqSum_nonneg _ _ ω) (h2 ▸ hfm) (h2 ▸ hgm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine h.trans (mul_le_mul (le_of_eq ?_) (Real.sqrt_le_sqrt
    (integral_sq_sqSum_le hM hK (dyadicNode_mono T _) _)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))
  exact congrArg _ (integral_congr_ae (.of_forall fun ω ↦ by simp only [hf]; ring))

private theorem tendsto_integral_dyadicOsc_pow [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P)
    (hK : ∀ t ω, |M t ω| ≤ K) (hc : ∀ ω, Continuous fun t ↦ M t ω) :
    Tendsto (fun n ↦ ∫ ω, dyadicOsc M T n ω ^ 4 ∂P) atTop (𝓝 0) := by
  have hMm (s : ℝ≥0) : Measurable (M s) := ((hM.stronglyAdapted s).mono (𝓕.le s)).measurable
  have h := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω ↦ dyadicOsc M T n ω ^ 4) (f := fun _ ↦ 0) (fun _ ↦ (2 * K) ^ 4)
    (fun n ↦ ((measurable_dyadicOsc hMm T n).pow_const 4).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (dyadicOsc_nonneg T n ω)]
      exact pow_le_pow_left₀ (dyadicOsc_nonneg T n ω) (dyadicOsc_le hK T n ω) 4)
    (.of_forall fun ω ↦ by simpa using (tendsto_dyadicOsc (T := T) (hc ω)).pow 4)
  simpa using h

end

/-- **A bounded continuous martingale has a quadratic variation.** Let `M` be a martingale with
continuous paths, `M₀ = 0` and `|M| ≤ K`, for a filtration complete for `P`. Then
`t ↦ M_{t∧T}` has a bracket `A`, and the sums of squared increments of `M` over the dyadic grids
of `[0, T]` converge to `A` uniformly in time in mean square. -/
theorem exists_isBracket [IsProbabilityMeasure P] [𝓕.IsComplete P] (hM : Martingale M 𝓕 P)
    (hK : ∀ t ω, |M t ω| ≤ K) (hc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ ω, M 0 ω = 0)
    (T : ℝ≥0) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsBracket 𝓕 P (fun t ω ↦ M (min t T) ω) A ∧
      (∀ t ω, A t ω = A (min t T) ω) ∧
      Tendsto (fun n ↦ ∫⁻ ω, (⨆ t,
        ‖sqSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω - A t ω‖ₑ) ^ 2 ∂P)
        atTop (𝓝 0) := by
  set X : ℕ → ℝ≥0 → Ω → ℝ := dyadicCross M T with hX
  have hXmart (n : ℕ) : Martingale (X n) 𝓕 P := martingale_dyadicCross hM hK n
  have hXc (n : ℕ) (ω : Ω) : Continuous fun t ↦ X n t ω := continuous_dyadicCross hc n ω
  -- the mean-square modulus
  set β : ℕ → ℝ := fun n ↦ Real.sqrt (∫ ω, dyadicOsc M T n ω ^ 4 ∂P) * Real.sqrt (12 * K ^ 4)
    with hβ
  have hβ0 : Tendsto β atTop (𝓝 0) := by
    have h := ((tendsto_integral_dyadicOsc_pow (T := T) hM hK hc).sqrt).mul_const
      (Real.sqrt (12 * K ^ 4))
    rwa [Real.sqrt_zero, zero_mul] at h
  obtain ⟨N, hNmart, hNc, hNT, -, hN0, hsup, φ, hφ, hunif⟩ :=
    exists_martingale_limit (ItoLocalMartingale.nullsAlg_le_of_isComplete 0) (T := T) hXmart hXc
      (fun n t ω ↦ dyadicCross_min n t ω)
      (fun n ↦ memLp_dyadicCross hM hK n T) hβ0
      fun n m hnm ↦ integral_sq_dyadicCross_sub_le hM hK hnm
  have hNm (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (N t) := hNmart.stronglyAdapted t
  -- the good event
  obtain ⟨G, hGae, hGu, hGnull⟩ : ∃ G : Set Ω, (∀ᵐ ω ∂P, ω ∈ G) ∧
      (∀ ω ∈ G, TendstoUniformly (fun n t ↦ X (φ n) t ω) (fun t ↦ N t ω) atTop) ∧ P Gᶜ = 0 := by
    obtain ⟨F, hF, -, hF0⟩ := exists_measurable_superset_of_null (ae_iff.1 hunif)
    have hae : ∀ᵐ ω ∂P, ω ∈ Fᶜ := by
      rw [ae_iff]
      simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hF0
    exact ⟨Fᶜ, hae, fun ω hω ↦ by_contra fun h ↦ hω (hF h), by rwa [compl_compl]⟩
  have hG0 (t : ℝ≥0) : MeasurableSet[𝓕 t] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) hGnull t).of_compl
  have hlim (t : ℝ≥0) {ω : Ω} (hω : ω ∈ G) :
      Tendsto (fun n ↦ X (φ n) t ω) atTop (𝓝 (N t ω)) := (hGu ω hω).tendsto_at t
  -- the bracket
  set A : ℝ≥0 → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ M (min t T) ω ^ 2 - 2 * N t ω with hA
  have hAon {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) : A t ω = M (min t T) ω ^ 2 - 2 * N t ω :=
    Set.indicator_of_mem hω _
  have hAoff {ω : Ω} (hω : ω ∉ G) (t : ℝ≥0) : A t ω = 0 := Set.indicator_of_notMem hω _
  have hAc (ω : Ω) : Continuous fun t ↦ A t ω := by
    by_cases hω : ω ∈ G
    · simp only [hAon hω]
      exact (((hc ω).comp (continuous_id.min continuous_const)).pow 2).sub
        ((hNc ω).const_mul 2)
    · simp only [hAoff hω]
      exact continuous_const
  have hMT (t : ℝ≥0) : StronglyMeasurable[𝓕 t] fun ω ↦ M (min t T) ω ^ 2 :=
    ((hM.stronglyAdapted _).mono (𝓕.mono (min_le_left _ _))).pow 2
  have hAm : StronglyAdapted 𝓕 A := fun t ↦
    ((hMT t).sub ((hNm t).const_mul 2)).indicator (hG0 t)
  have hAT (t : ℝ≥0) (ω : Ω) : A t ω = A (min t T) ω := by
    simp only [hA, hNT, min_assoc, min_self]
  have hQlim (t : ℝ≥0) {ω : Ω} (hω : ω ∈ G) :
      Tendsto (fun n ↦ sqSum M (fun k ↦ min (dyadicNode T (φ n) k) t) (2 ^ φ n) ω) atTop
        (𝓝 (A t ω)) := by
    rw [hAon hω]
    exact (((hlim t hω).const_mul 2).const_sub _).congr fun n ↦
      (sqSum_dyadic_eq h0 (φ n) t ω).symm
  have hAmono (ω : Ω) : Monotone fun t ↦ A t ω := by
    by_cases hω : ω ∈ G
    swap
    · simp only [hAoff hω]
      exact monotone_const
    have hon : MonotoneOn (fun t ↦ A t ω) (Set.Icc 0 T) := by
      refine monotoneOn_of_dyadicNode (hAc ω) fun m a b hab hb ↦ ?_
      refine le_of_tendsto_of_tendsto (hQlim _ hω) (hQlim _ hω)
        ((eventually_ge_atTop m).mono fun n hn ↦ ?_)
      dsimp only
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (hn.trans (hφ.id_le n))
      have hle {c : ℕ} (hc : c ≤ 2 ^ m) : 2 ^ i * c ≤ 2 ^ (m + i) := by
        rw [pow_add, mul_comm (2 ^ m)]
        exact Nat.mul_le_mul_left _ hc
      rw [hi, ← dyadicNode_add_mul T m i a, ← dyadicNode_add_mul T m i b,
        sqSum_dyadic_node _ (hle (hab.trans hb)), sqSum_dyadic_node _ (hle hb)]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_le_mul_left _ hab))
        fun _ _ _ ↦ sq_nonneg _
    intro s t hst
    change A s ω ≤ A t ω
    rw [hAT s, hAT t]
    exact hon ⟨zero_le, min_le_right _ _⟩ ⟨zero_le, min_le_right _ _⟩ (min_le_min hst le_rfl)
  refine ⟨A, ⟨{ adapted := hAm, continuous := hAc, zero := fun ω ↦ ?_, mono := hAmono }, ?_⟩,
    hAT, ?_⟩
  · by_cases hω : ω ∈ G
    · rw [hAon hω, zero_min, h0, hN0 ω fun n ↦ dyadicCross_zero n ω]
      ring
    · exact hAoff hω 0
  · have h2 : Martingale (fun t ω ↦ 2 * N t ω) 𝓕 P := by
      have e : (fun t ω ↦ 2 * N t ω) = (2 : ℝ) • N := by
        funext t ω
        simp
      rw [e]
      exact hNmart.smul 2
    have hae (t : ℝ≥0) : (fun ω ↦ 2 * N t ω) =ᵐ[P] fun ω ↦ M (min t T) ω ^ 2 - A t ω :=
      hGae.mono fun ω hω ↦ by
        change 2 * N t ω = M (min t T) ω ^ 2 - A t ω
        rw [hAon hω]
        ring
    exact ⟨fun t ↦ (hMT t).sub (hAm t), fun s t hst ↦
      (condExp_congr_ae (hae t).symm).trans ((h2.condExp_ae_eq hst).trans (hae s))⟩
  · have h2 : Tendsto (fun n ↦ 4 * ∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := 4) hsup (.inr (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ ?_
    change ∫⁻ ω, _ ∂P ≤ 4 * ∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono_ae (hGae.mono fun ω hω ↦ ?_)
    have h3 (t : ℝ≥0) : ‖sqSum M (fun k ↦ min (dyadicNode T n k) t) (2 ^ n) ω - A t ω‖ₑ
        = 2 * ‖X n t ω - N t ω‖ₑ := by
      rw [sqSum_dyadic_eq h0, hAon hω,
        show M (min t T) ω ^ 2 - 2 * dyadicCross M T n t ω
          - (M (min t T) ω ^ 2 - 2 * N t ω) = -(2 * (X n t ω - N t ω)) by rw [hX]; ring,
        eNorm_neg, eNorm_mul]
      congr 1
      rw [Real.eNorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat]
    simp only [h3, ← ENNReal.mul_iSup]
    rw [mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]

end MathFinLib
