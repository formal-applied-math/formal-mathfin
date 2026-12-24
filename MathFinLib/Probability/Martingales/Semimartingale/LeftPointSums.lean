/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CadlagGrid
public import MathFinLib.Probability.Martingales.Semimartingale.Integral

/-!
# Left limits as integrands and left-point Riemann sums

The left limits `Z₋` of an adapted càdlàg process `Z` form a predictable, locally bounded process,
so `∫ Z₋ dX` is defined for every process `X` with an integral operator. The left-point sums
`∑ Z(tₖ) (X(tₖ₊₁ ∧ t) - X(tₖ ∧ t))` along deterministic grids whose steps tend to `0` converge to
it, uniformly on bounded intervals in probability.

The filtration need not be right-continuous or complete. The time at which the running supremum of
`|Z|` reaches a level is a stopping time for every filtration, and the left limits are bounded up to
and including this time, although `Z` itself may jump by an unbounded amount there.

## Main definitions

* `leftProcess`: the left limits of a process.
* `leftSum`: the left-point sums.
* `supReachTime`: the time at which the running supremum of `|Z|` reaches a level.
* `IsPrelocallyBounded`: `Z` is bounded on `[0, ρₙ)` for a localising sequence `ρₙ`.

## Main results

* `isLocalizingSequence_supReachTime`: these times localise an adapted càdlàg process.
* `stronglyMeasurable_leftProcess`, `isLocallyBounded_leftProcess`: the left limits of an adapted
  càdlàg process are predictable and locally bounded.
* `isLocallyBounded_uncurry_of_continuous`: an adapted process with continuous paths is locally
  bounded.
* `leftProcess_comp`, `leftProcess_mul`: the left limits of a continuous function of a process and
  of a product.
* `IsIntegralOperator.tendstoUcp_leftSum`: the left-point sums of an adapted càdlàg process.
* `IsIntegralOperator.tendstoUcp_leftSum_of_leftContinuous`: the left-point sums of an adapted,
  left-continuous and locally bounded process.
* `IsIntegralOperator.tendstoUcp_leftSum_of_isPrelocallyBounded`: the common generalisation.
* `IsSemimartingaleIntegral.tendsto_measure_leftPointSum`: the case of a continuous semimartingale.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §3.3
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

stochastic integral, Riemann sum, càdlàg process, left limit, predictable process, localisation,
MSC 60H05, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X Y Z : ℝ≥0 → Ω → ℝ} {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {ω : Ω} {s t : ℝ≥0}

/-! ### Left limits -/

/-- The left limits of a process, as a function of time and state. At time `0`, where there is no
earlier time, the left limit is the value `Z 0`. -/
noncomputable def leftProcess (Z : ℝ≥0 → Ω → ℝ) (z : ℝ≥0 × Ω) : ℝ :=
  Function.leftLim (Z · z.2) z.1

/-- At time `0` the left limit is the value. -/
theorem leftProcess_zero (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) : leftProcess Z (0, ω) = Z 0 ω :=
  leftLim_eq_of_isBot fun _ ↦ zero_le

/-- Two processes with the same path have the same left limits. -/
theorem leftProcess_congr {ω : Ω} (h : ∀ t, X t ω = Y t ω) (t : ℝ≥0) :
    leftProcess X (t, ω) = leftProcess Y (t, ω) := by
  rw [leftProcess, leftProcess, show (X · ω) = (Y · ω) from funext h]

/-- The left limits of a continuous function of a process. -/
theorem leftProcess_comp (hXc : ∀ ω, IsCadlag (X · ω)) {f : ℝ → ℝ} (hf : Continuous f) :
    leftProcess (fun t ω ↦ f (X t ω)) = fun z ↦ f (leftProcess X z) := by
  ext ⟨t, ω⟩
  exact (isCadlag_comp_prodMk (hXc ω) (φ := fun p ↦ f p.2) (hf.comp continuous_snd)).2 t

/-- The left limits of a product are the products of the left limits. -/
theorem leftProcess_mul (hX : ∀ ω, IsCadlag (X · ω)) (hY : ∀ ω, IsCadlag (Y · ω)) :
    leftProcess (X * Y) = leftProcess X * leftProcess Y := by
  ext ⟨t, ω⟩
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · simp only [leftProcess, Pi.mul_apply, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto (((hX ω).tendsto_nhdsLT_leftLim t).mul
      ((hY ω).tendsto_nhdsLT_leftLim t))

theorem tendsto_leftProcess (h : ∃ y, Tendsto (Z · ω) (𝓝[<] t) (𝓝 y)) :
    Tendsto (Z · ω) (𝓝[<] t) (𝓝 (leftProcess Z (t, ω))) :=
  tendsto_leftLim_of_tendsto h

theorem neBot_nhdsLT_of_pos (ht : 0 < t) : (𝓝[<] t).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨0, ht⟩

/-- The left limits of an adapted process whose paths have left limits form a predictable
process. -/
theorem stronglyMeasurable_leftProcess_of_tendsto (hZ : StronglyAdapted 𝓕 Z)
    (hl : ∀ ω t, ∃ y, Tendsto (Z · ω) (𝓝[<] t) (𝓝 y)) :
    StronglyMeasurable[𝓕.predictable] (leftProcess Z) := by
  have ha : StronglyAdapted 𝓕 fun t ω ↦ leftProcess Z (t, ω) := fun t ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · simpa only [leftProcess_zero] using hZ 0
    have := neBot_nhdsLT_of_pos (pos_iff_ne_zero.2 ht)
    obtain ⟨u, hu⟩ := (𝓝[<] t).exists_seq_tendsto
    refine @stronglyMeasurable_of_tendsto _ _ _ (𝓕 t) _ _ atTop _ _ (fun n ↦ Z (min (u n) t)) _
      (fun n ↦ (hZ _).mono (𝓕.mono (min_le_right _ _))) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    refine ((tendsto_leftProcess (hl ω t)).comp hu).congr' ?_
    filter_upwards [hu.eventually self_mem_nhdsWithin] with n (hn : u n < t)
    rw [Function.comp_apply, min_eq_left hn.le]
  exact ha.isStronglyPredictable_of_leftContinuous fun ω t ↦
    (continuousWithinAt_leftLim_Iic (tendsto_leftProcess (hl ω t))).mono Iio_subset_Iic_self

/-- **The left limits of an adapted càdlàg process form a predictable process.** -/
theorem stronglyMeasurable_leftProcess (hZ : StronglyAdapted 𝓕 Z) (hc : ∀ ω, IsCadlag (Z · ω)) :
    StronglyMeasurable[𝓕.predictable] (leftProcess Z) :=
  stronglyMeasurable_leftProcess_of_tendsto hZ fun ω ↦ (hc ω).tendsto_nhdsLT

/-! ### The time at which the running supremum reaches a level -/

/-- The first time at which `sup_{s ≤ t} |Z s|` reaches the level `r`. -/
noncomputable def supReachTime (Z : ℝ≥0 → Ω → ℝ) (r : ℝ≥0∞) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω ↦ supUpTo t Z ω) (Ici r) 0

/-- On a right-continuous path the level `r` is reached by the time `t` if and only if the supremum
up to and including `t` is at least `r`. -/
theorem supReachTime_le_iff (hc : IsRightContinuous (Z · ω)) {r : ℝ≥0∞} :
    supReachTime Z r ω ≤ t ↔ r ≤ supUpTo t Z ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ hittingAfter_le_of_mem zero_le h⟩
  by_contra hr
  obtain ⟨r', h1, h2⟩ := exists_between (not_le.1 hr)
  have hev : ∀ᶠ s in 𝓝[>] t, ‖Z s ω‖ₑ < r' :=
    (hc t).eNorm.eventually (eventually_lt_nhds ((enorm_le_supUpTo Z le_rfl ω).trans_lt h1))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have h3 : supUpTo u Z ω ≤ r' := supUpTo_le_iff.2 fun s hs ↦ by
    rcases le_or_gt s t with hst | hst
    · exact (enorm_le_supUpTo Z hst ω).trans h1.le
    · exact le_of_lt (hsub ⟨hst, hs⟩)
  obtain ⟨j, hj, hj'⟩ := hittingAfter_lt_iff.1 (h.trans_lt (WithTop.coe_lt_coe.2 (mem_Ioi.1 hu)))
  exact ((mem_Ici.1 hj').trans ((supUpTo_mono hj.2.le Z ω).trans h3)).not_gt h2

/-- The time at which the running supremum of an adapted right-continuous process reaches a level is
a stopping time. The filtration need not be right-continuous or complete. -/
theorem isStoppingTime_supReachTime (hZ : StronglyAdapted 𝓕 Z)
    (hc : ∀ ω, IsRightContinuous (Z · ω)) (r : ℝ≥0∞) : IsStoppingTime 𝓕 (supReachTime Z r) :=
  fun t ↦ by
    simp only [supReachTime_le_iff (hc _)]
    exact measurable_supUpTo hZ hc t measurableSet_Ici

theorem isLocalizingSequence_supReachTime (hZ : StronglyAdapted 𝓕 Z)
    (hc : ∀ ω, IsCadlag (Z · ω)) : IsLocalizingSequence 𝓕 (fun n : ℕ ↦ supReachTime Z n) P where
  isStoppingTime n := isStoppingTime_supReachTime hZ (fun ω ↦ (hc ω).isRightContinuous) n
  mono := .of_forall fun ω m n hmn ↦ hittingAfter_anti (fun t ω ↦ supUpTo t Z ω) 0
    (Ici_subset_Ici.2 (Nat.cast_le.2 hmn : (m : ℝ≥0∞) ≤ n)) ω
  tendsto_top := .of_forall fun ω ↦ nhds_top_basis.tendsto_right_iff.2 fun a ha ↦ by
    lift a to ℝ≥0 using ha.ne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (supUpTo_lt_top (hc ω) a).ne
    filter_upwards [eventually_ge_atTop n] with m hm
    have h1 := mt (supReachTime_le_iff (t := a) (r := m) (hc ω).isRightContinuous).1
      (not_le.2 (hn.trans_le (Nat.cast_le.2 hm)))
    exact not_le.1 h1

/-- Before the running supremum reaches `n`, the path is bounded by `n`. -/
theorem abs_le_of_lt_supReachTime (hc : IsRightContinuous (Z · ω)) {n : ℕ}
    (h : (t : WithTop ℝ≥0) < supReachTime Z n ω) : |Z t ω| ≤ n := by
  have h1 := mt (supReachTime_le_iff hc).2 (not_le.2 h)
  have h2 := (enorm_le_supUpTo Z le_rfl ω).trans_lt (not_le.1 h1)
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast] at h2
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 h2).le

/-! ### Prelocally bounded processes -/

/-- `Z` is **prelocally bounded**: bounded on `[0, ρₙ)` for a localising sequence `ρₙ`. The value at
the time `ρₙ` itself is free, so a process that jumps by an unbounded amount at `ρₙ` is allowed. -/
def IsPrelocallyBounded (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (c : ℕ → ℝ), IsLocalizingSequence 𝓕 ρ P ∧
    ∀ n ω (t : ℝ≥0), (t : WithTop ℝ≥0) < ρ n ω → |Z t ω| ≤ c n

/-- An adapted càdlàg process is prelocally bounded. -/
theorem isPrelocallyBounded_of_isCadlag (hZ : StronglyAdapted 𝓕 Z)
    (hc : ∀ ω, IsCadlag (Z · ω)) : IsPrelocallyBounded 𝓕 P Z :=
  ⟨_, fun n ↦ n, isLocalizingSequence_supReachTime hZ hc,
    fun _ ω _ ht ↦ abs_le_of_lt_supReachTime (hc ω).isRightContinuous ht⟩

/-- A locally bounded process known at time `0` is prelocally bounded. -/
theorem IsLocallyBounded.isPrelocallyBounded (hZ : IsLocallyBounded 𝓕 P (Function.uncurry Z))
    (h0 : StronglyMeasurable[𝓕 0] (Z 0)) : IsPrelocallyBounded 𝓕 P Z := by
  obtain ⟨ρ, c, hρ, hb⟩ := hZ.exists_bound_of_pos h0
  exact ⟨ρ, c, hρ, fun n ω t ht ↦ hb n ω t (zero_le.trans_lt ht) ht.le⟩

/-- The left limits of a prelocally bounded process are locally bounded. -/
theorem IsPrelocallyBounded.isLocallyBounded_leftProcess (hb : IsPrelocallyBounded 𝓕 P Z)
    (hl : ∀ ω t, ∃ y, Tendsto (Z · ω) (𝓝[<] t) (𝓝 y)) :
    IsLocallyBounded 𝓕 P (leftProcess Z) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hb
  refine ⟨ρ, c, hρ, fun n ω t h0 ht ↦ ?_⟩
  have := neBot_nhdsLT_of_pos h0
  refine le_of_tendsto (tendsto_leftProcess (hl ω t)).abs ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hb n ω s ((WithTop.coe_lt_coe.2 (mem_Iio.1 hs)).trans_le ht)

/-- **The left limits of an adapted càdlàg process are locally bounded.** -/
theorem isLocallyBounded_leftProcess (hZ : StronglyAdapted 𝓕 Z) (hc : ∀ ω, IsCadlag (Z · ω)) :
    IsLocallyBounded 𝓕 P (leftProcess Z) :=
  (isPrelocallyBounded_of_isCadlag hZ hc).isLocallyBounded_leftProcess
    fun ω ↦ (hc ω).tendsto_nhdsLT

/-- **An adapted process with continuous paths is locally bounded.** -/
theorem isLocallyBounded_uncurry_of_continuous (hZ : StronglyAdapted 𝓕 Z)
    (hc : ∀ ω, Continuous (Z · ω)) : IsLocallyBounded 𝓕 P (Function.uncurry Z) :=
  ⟨_, _, isLocalizingSequence_exitTime_of_measurable (fun t ↦ (hZ t).measurable) hc,
    fun _ _ _ h0 ht ↦ abs_le_N_of_le_exitTime hc h0 ht⟩

/-! ### Dominated convergence along a localising sequence -/

theorem tendsto_clampM_of_tendsto {a : ℕ → ℝ} {y : ℝ} (h : Tendsto a atTop (𝓝 y)) :
    Tendsto (fun m : ℕ ↦ clampM m (a m)) atTop (𝓝 y) := by
  refine h.congr' ?_
  filter_upwards [h.abs.eventually (eventually_lt_nhds (lt_add_one |y|)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (|y| + 1)] with m h1 h2
  exact (clampM_eq_self (h1.le.trans h2)).symm

/-- **Dominated convergence**, with a common bound along one localising sequence in place of a
dominating process. -/
theorem IsIntegralOperator.tendstoUcp_of_bound (hI : IsIntegralOperator 𝓕 P X I)
    {Hn : ℕ → ℝ≥0 × Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} (hHn : ∀ m, StronglyMeasurable[𝓕.predictable] (Hn m))
    (hlim : ∀ z, Tendsto (fun m ↦ Hn m z) atTop (𝓝 (H z))) {ρ : ℕ → Ω → WithTop ℝ≥0} {c : ℕ → ℝ}
    (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hb : ∀ m n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |Hn m (t, ω)| ≤ c n) :
    TendstoUcp P (fun m ↦ I (Hn m)) atTop (I H) := by
  have hbdd (z : ℝ≥0 × Ω) : BddAbove (range fun m ↦ |Hn m z|) := (hlim z).abs.bddAbove_range
  have hH : StronglyMeasurable[𝓕.predictable] H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact stronglyMeasurable_of_tendsto atTop hHn (tendsto_pi_nhds.2 hlim)
  refine hI.tendsto Hn H (fun z ↦ ⨆ m, |Hn m z|) hHn hH ⟨ρ, c, hρ, fun n ω t h0 ht ↦ ?_⟩
    (fun m z ↦ le_ciSup (hbdd z) m) hlim
  rw [abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  exact ciSup_le fun m ↦ hb m n ω t h0 ht

/-! ### Left-point Riemann sums -/

/-- The sum `∑ Z(tₖ) (X(tₖ₊₁ ∧ t) - X(tₖ ∧ t))` over the first `n` steps of a grid. -/
noncomputable def leftSum (Z X : ℝ≥0 → Ω → ℝ) (g : ℕ → ℝ≥0) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pathLeftSum (Z · ω) (X · ω) g n t

/-- The simple process with the values `Z (g i)`, cut off at `c`, on the cells of a grid. -/
theorem exists_simpleProcess_leftStep (hZ : StronglyAdapted 𝓕 Z) {g : ℕ → ℝ≥0} (hg : Monotone g)
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ V : SimpleProcess ℝ 𝓕, (∀ ω, V 0 ω = clampM c (Z 0 ω)) ∧
      (∀ s ω, 0 < s → V s ω = ∑ i ∈ Finset.range n,
        (Ioc (g i) (g (i + 1))).indicator (fun _ ↦ clampM c (Z (g i) ω)) s) ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, simpleInt V Y = leftSum (fun t ω ↦ clampM c (Z t ω)) Y g n := by
  have hm (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ clampM c (Z t ω) :=
    (measurable_clampM c).comp (hZ t).measurable
  obtain ⟨V, hV, hVi⟩ := exists_stepProcess (𝓕 := 𝓕) g hg (fun i ω ↦ clampM c (Z (g i) ω))
    (fun i ↦ hm (g i)) (fun i ↦ ⟨c, fun ω ↦ clampM_abs_le hc _⟩) n
  let B : SimpleProcess ℝ 𝓕 :=
    { valueBot := fun ω ↦ clampM c (Z 0 ω)
      value := 0
      le_of_mem_support_value := by simp
      measurable_valueBot := hm 0
      measurable_value' := by simp
      bounded_valueBot := ⟨c, fun ω ↦ clampM_abs_le hc _⟩
      bounded_value := ⟨0, by simp⟩ }
  have hB (s : ℝ≥0) (ω : Ω) : B s ω = ({0} : Set ℝ≥0).indicator (fun _ ↦ clampM c (Z 0 ω)) s := by
    rw [SimpleProcess.apply_eq]
    exact add_zero _
  refine ⟨V + B, fun ω ↦ ?_, fun s ω hs ↦ ?_, fun Y ↦ funext₂ fun u ω ↦ ?_⟩
  · rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply, hV, hB, indicator_of_mem rfl,
      Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun h ↦ (mem_Ioc.1 h).1.not_ge zero_le) _,
      zero_add]
  · rw [SimpleProcess.coe_add, Pi.add_apply, Pi.add_apply, hV, hB,
      indicator_of_notMem (by simpa using hs.ne'), add_zero]
  · have h : SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) B Y u ω = 0 := by
      rw [simpleIntegral_apply]
      exact Finset.sum_empty
    rw [simpleInt, SimpleProcess.integral_add_left, Pi.add_apply, Pi.add_apply, hVi, h, add_zero]
    rfl

/-- **Left-point Riemann sums** converge to `∫ Z₋ dX` uniformly on bounded intervals in probability,
for an adapted, prelocally bounded `Z` whose paths have left limits. The grids are deterministic.
Nothing is assumed about `X` except that it has an integral operator. -/
theorem IsIntegralOperator.tendstoUcp_leftSum_of_isPrelocallyBounded [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P X I) (hZ : StronglyAdapted 𝓕 Z)
    (hl : ∀ ω t, ∃ y, Tendsto (Z · ω) (𝓝[<] t) (𝓝 y)) (hb : IsPrelocallyBounded 𝓕 P Z)
    {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} (hg : IsGridSequence g n) :
    TendstoUcp P (fun m ↦ leftSum Z X (g m) (n m)) atTop (I (leftProcess Z)) := by
  obtain ⟨ρ, c, hρ, hb⟩ := hb
  choose V hV0 hV hVi using fun m : ℕ ↦
    exists_simpleProcess_leftStep hZ (hg.mono m) (n m) (Nat.cast_nonneg (α := ℝ) m)
  have hlim (z : ℝ≥0 × Ω) :
      Tendsto (fun m ↦ Function.uncurry ⇑(V m) z) atTop (𝓝 (leftProcess Z z)) := by
    obtain ⟨s, ω⟩ := z
    simp only [Function.uncurry_apply_pair]
    rcases eq_or_ne s 0 with rfl | hs
    · simpa only [hV0, leftProcess_zero] using tendsto_clampM (Z 0 ω)
    replace hs := pos_iff_ne_zero.2 hs
    refine (tendsto_clampM_of_tendsto ((tendsto_leftProcess (hl ω s)).comp
      (hg.tendsto_cell_left hs))).congr' ?_
    filter_upwards [hg.eventually_cellIndex hs] with m hm
    rw [hV m s ω hs, sum_indicator_cell (hg.mono m) hm.1 hm.2 fun i ↦ clampM m (Z (g m i) ω)]
    rfl
  have hbound (m N : ℕ) (ω : Ω) (t : ℝ≥0) (h0 : 0 < t) (ht : (t : WithTop ℝ≥0) ≤ ρ N ω) :
      |Function.uncurry ⇑(V m) (t, ω)| ≤ max (c N) 0 := by
    rw [Function.uncurry_apply_pair, hV m t ω h0]
    by_cases h : t ≤ g m (n m)
    · obtain ⟨k, hk, hk1⟩ := exists_mem_cell (hg.mono m) ⟨(hg.zero m).trans_lt h0, h⟩
      rw [sum_indicator_cell (hg.mono m) hk hk1 fun i ↦ clampM m (Z (g m i) ω)]
      exact ((abs_clampM_le_abs m.cast_nonneg _).trans
        (hb N ω _ ((WithTop.coe_lt_coe.2 hk1.1).trans_le ht))).trans (le_max_left _ _)
    · rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (fun h1 ↦ h
        ((mem_Ioc.1 h1).2.trans (hg.mono m (Nat.succ_le_of_lt (Finset.mem_range.1 hi))))) _,
        abs_zero]
      exact le_max_right _ _
  have h1 := hI.tendstoUcp_of_bound (fun m ↦ (V m).isStronglyPredictable) hlim hρ hbound
  -- the cut-off is not seen on `[0, T]` before the time `ρ N`, for `m` large
  refine tendstoUcp_of_eventually_le fun T ε hε ↦ ?_
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 (hρ.tendsto_measure_le T) (ε / 2) hε2).exists
  filter_upwards [h1.eventually_le T hε hε2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (c N)] with m h2 h3
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h2 hN).trans_eq (ENNReal.add_halves ε)))
  filter_upwards [hI.simple (V m)] with ω h4 h5
  by_cases h6 : ρ N ω ≤ T
  · exact .inr h6
  refine .inl (le_trans h5 (supUpTo_le_iff.2 fun t ht ↦ ?_))
  refine le_trans (le_of_eq ?_) (enorm_le_supUpTo _ ht ω)
  simp only [Pi.sub_apply, h4 t, hVi, leftSum, pathLeftSum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total (g m i) t with h7 | h7
  · rw [clampM_eq_self ((hb N ω _ ((WithTop.coe_le_coe.2 (h7.trans ht)).trans_lt
      (not_le.1 h6))).trans h3)]
  · rw [min_eq_right h7, min_eq_right (h7.trans (hg.mono m i.le_succ)), sub_self, mul_zero,
      mul_zero]

/-- **Left-point Riemann sums** of an adapted càdlàg `Z` converge to `∫ Z₋ dX` uniformly on bounded
intervals in probability. -/
theorem IsIntegralOperator.tendstoUcp_leftSum [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hZ : StronglyAdapted 𝓕 Z) (hc : ∀ ω, IsCadlag (Z · ω)) {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hg : IsGridSequence g n) :
    TendstoUcp P (fun m ↦ leftSum Z X (g m) (n m)) atTop (I (leftProcess Z)) :=
  hI.tendstoUcp_leftSum_of_isPrelocallyBounded hZ (fun ω ↦ (hc ω).tendsto_nhdsLT)
    (isPrelocallyBounded_of_isCadlag hZ hc) hg

/-- **Left-point Riemann sums** of an adapted, left-continuous and locally bounded `Z` converge to
`∫ Z dX` uniformly on bounded intervals in probability. -/
theorem IsIntegralOperator.tendstoUcp_leftSum_of_leftContinuous [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P X I) (hZ : StronglyAdapted 𝓕 Z)
    (hc : ∀ ω, IsLeftContinuous (Z · ω)) (hb : IsLocallyBounded 𝓕 P (Function.uncurry Z))
    {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} (hg : IsGridSequence g n) :
    TendstoUcp P (fun m ↦ leftSum Z X (g m) (n m)) atTop (I (Function.uncurry Z)) := by
  have e : leftProcess Z = Function.uncurry Z := funext fun z ↦
    (continuousWithinAt_Iio_iff_Iic.1 (hc z.2 z.1)).leftLim_eq
  rw [← e]
  exact hI.tendstoUcp_leftSum_of_isPrelocallyBounded hZ (fun ω t ↦ ⟨_, hc ω t⟩)
    (hb.isPrelocallyBounded (hZ 0)) hg

/-! ### Continuous semimartingales -/

/-- **Left-point Riemann sums converge to `∫ H dX`** uniformly on `[0, T]` in probability, for a
continuous semimartingale `X` and `H` adapted, left-continuous and locally bounded (the last is part
of `Y` being the integral of `H`). The value `H(0)` may be unbounded. The grid is `tᵢ = i 2⁻ᵏ`,
`i < k 2ᵏ`. This is the continuous case of
`IsIntegralOperator.tendstoUcp_leftSum_of_leftContinuous`. -/
theorem IsSemimartingaleIntegral.tendsto_measure_leftPointSum [IsProbabilityMeasure P]
    [𝓕.IsComplete P] {M F : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    {h : ℝ≥0 → Ω → ℝ} (had : StronglyAdapted 𝓕 h)
    (hlc : ∀ ω a, ContinuousWithinAt (fun t ↦ h t ω) (Iio a) a)
    (hY : IsSemimartingaleIntegral 𝓕 P X (Function.uncurry h) Y) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ P {ω | ∃ u ≤ T, ε ≤ |∑ i ∈ Finset.range (k * 2 ^ k),
      h (i / 2 ^ k) ω * (X (min ((i + 1 : ℕ) / 2 ^ k) u) ω - X (min (i / 2 ^ k) u) ω)
        - Y u ω|}) atTop (𝓝 0) := by
  obtain ⟨I, hI, hI'⟩ := hX.exists_isIntegralOperator
  have hm : StronglyMeasurable[𝓕.predictable] (Function.uncurry h) :=
    had.isStronglyPredictable_of_leftContinuous hlc
  have h1 := hI.tendstoUcp_leftSum_of_leftContinuous had hlc hY.locallyBounded isGridSequence_dyadic
  exact tendstoUcp_iff_forall_exists_le.1 (h1.congr (fun _ ↦ .of_forall fun _ _ ↦ rfl)
    ((hI' _ hm hY.locallyBounded).ae_eq hY)) T ε hε

end MathFinLib
