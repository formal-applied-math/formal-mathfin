/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.ContinuousMartingaleIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.QuadraticCovariation

/-!
# The covariation of an integral

Let `X` and `Y` be adapted càdlàg processes with integral operators and `H` locally bounded and
predictable, for a complete filtration. Then `[∫ H dX, Y] = ∫ H d[X, Y]`: an integral operator for
`[X, Y]` gives one for the covariation of the integrals `∫ H dX` and `∫ K dY`.

The proof is a monotone class argument. For a simple `H` the difference between `H X₋` and the left
limits of `∫ H dX` is a step process, and the integral of a step process is computed by hand. In
the limit one needs the integrals of the left limits of processes which converge uniformly on
bounded intervals in probability, where no dominating process is at hand.

## Main definitions

* `afterTime a η`: the process `η 1_{(a, ∞)}`, for a random variable `η` known at the time `a`.

## Main results

* `IsIntegralOperator.tendstoUcp_leftProcess`: if càdlàg processes `Nₙ` converge to `N` uniformly
  on bounded intervals in probability, then so do `∫ Nₙ₋ dY` to `∫ N₋ dY`.
* `IsIntegralOperator.afterTime_ae_eq`: the integral of `η 1_{(a, ∞)}` for `η` known at time `a`.
* `covariation_integral_left_ae_eq`: `[∫ H dX, Y] = ∫ H d[X, Y]`.
* `covariation_integral_ae_eq`: `[∫ H dX, ∫ K dY] = ∫ H K d[X, Y]`.
* `covariation_add_smul_of_continuous_ae_eq`: a continuous process of finite variation does not
  change a covariation, `[F + a X, Y] = a [X, Y]`.
* `covariation_ae_eq_of_sub_zero`: the covariation depends only on the increments.
* `covariation_stoppedProcess_ae_eq`: the covariation of stopped processes is the stopped
  covariation.
* `covariation_ae_eq_neg_integral`: `[L, Y] = -∫ H d[X, Y]` for `L = L₀ - ∫ H dX`.
* `isIntegrator_drift_brownian`, `isIntegralOperator_drift_brownian`: `Y_t = b t + σ W_t` is an
  integrator, with `[Y, Y]_t = σ² t`.
* `exists_isIntegralOperator_itoProcess`: an Itô process `X₀ + ∫ b ds + ∫ σ dW` with predictable
  locally bounded coefficients as an integrator, and its quadratic variation `∫ σ² ds`.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

quadratic covariation, stochastic integral, monotone class, Brownian motion with drift,
MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X Y N : ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 × Ω → ℝ} {I J L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
  {a : ℝ≥0} {η : Ω → ℝ}

/-! ### Convergence of the integrals of left limits -/

/-- For a complete filtration: if adapted càdlàg processes tend to `0` uniformly on bounded
intervals in probability, so do the integrals of their left limits. -/
theorem IsIntegralOperator.tendstoUcp_leftProcess_zero [𝓕.IsComplete P]
    (hJ : IsIntegralOperator 𝓕 P Y J) {Nn : ℕ → ℝ≥0 → Ω → ℝ} (ha : ∀ n, StronglyAdapted 𝓕 (Nn n))
    (hc : ∀ n ω, IsCadlag (Nn n · ω)) (h : TendstoUcp P Nn atTop 0) :
    TendstoUcp P (fun n ↦ J (leftProcess (Nn n))) atTop 0 := by
  intro T ε hε
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, hφ, hae⟩ := (h.comp hns).exists_subseq
  refine ⟨φ, ?_⟩
  -- along the subsequence the left limits tend to `0` off an evanescent set
  set M : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ Nn (ns (φ k))
  have hMs k : StronglyMeasurable[𝓕.predictable] (leftProcess (M k)) :=
    stronglyMeasurable_leftProcess (ha _) (hc _)
  have hMb k : IsLocallyBounded 𝓕 P (leftProcess (M k)) :=
    isLocallyBounded_leftProcess (ha _) (hc _)
  set B : Set (ℝ≥0 × Ω) := {z | Tendsto (fun k ↦ leftProcess (M k) z) atTop (𝓝 0)}
  have hB : MeasurableSet[𝓕.predictable] B := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact measurableSet_tendsto _ fun k ↦ (hMs k).measurable
  set G : ℕ → ℝ≥0 × Ω → ℝ := fun k ↦ B.indicator fun z ↦ clampM 1 (leftProcess (M k) z)
  have hGs k : StronglyMeasurable[𝓕.predictable] (G k) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact ((continuous_clampM 1).comp_stronglyMeasurable (hMs k)).indicator hB
  have hG1 k z : |G k z| ≤ 1 :=
    (norm_indicator_le_norm_self (s := B) (fun z ↦ clampM 1 (leftProcess (M k) z)) z).trans
      (clampM_abs_le zero_le_one _)
  have hG0 z : Tendsto (fun k ↦ G k z) atTop (𝓝 0) := by
    by_cases hz : z ∈ B
    · simp only [G, indicator_of_mem hz]
      have := ((continuous_clampM 1).tendsto 0).comp (show Tendsto _ _ _ from hz)
      rwa [clampM_eq_self (by simp)] at this
    · simpa only [G, indicator_of_notMem hz] using tendsto_const_nhds
  have hG : TendstoUcp P (fun k ↦ J (G k)) atTop (0 : ℝ≥0 → Ω → ℝ) :=
    (hJ.tendsto G 0 (fun _ ↦ 1) hGs stronglyMeasurable_zero
      (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp) hG1 hG0).congr
      (fun _ ↦ .of_forall fun _ _ ↦ rfl) hJ.zero_integrand_ae_eq
  have hBae : ∀ᵐ ω ∂P, ∀ t, (t, ω) ∈ B := by
    filter_upwards [hae] with ω hω t
    have := tendsto_leftLim_of_supUpTo (fun k ↦ hc (ns (φ k)) ω)
      (show IsCadlag ((0 : ℝ≥0 → Ω → ℝ) · ω) from IsCadlag.const) le_rfl (hω t)
    rwa [show leftLim ((0 : ℝ≥0 → Ω → ℝ) · ω) t = 0 from
      ((IsCadlag.const (X := ℝ≥0) (c := (0 : ℝ))).tendsto_nhdsLT_leftLim t |> fun h ↦ by
        rcases eq_or_neBot (𝓝[<] t) with h0 | h0
        · exact leftLim_eq_of_eq_bot _ h0
        · exact leftLim_eq_of_tendsto tendsto_const_nhds)] at this
  -- up to the time at which `|M k|` reaches `1` nothing is cut off
  have hle k : P {ω | ε ≤ supUpTo T (J (leftProcess (M k)) - 0) ω}
      ≤ P {ω | 1 ≤ supUpTo T (M k - 0) ω} + P {ω | ε ≤ supUpTo T (J (G k) - 0) ω} := by
    have h1 := hJ.ae_eq_of_ae_eqOn
      (isStoppingTime_supReachTime (ha (ns (φ k))) (fun ω ↦ (hc _ ω).isRightContinuous) 1)
      (hMs k) (hMb k) (hGs k) (isLocallyBounded_of_bounded (hG1 k)) (by
        filter_upwards [hBae] with ω hω t h0 ht
        have := neBot_nhdsLT_of_pos h0
        have h2 : |leftProcess (M k) (t, ω)| ≤ 1 := by
          refine le_of_tendsto (tendsto_leftProcess ((hc _ ω).tendsto_nhdsLT t)).abs ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hr := (hc (ns (φ k)) ω).isRightContinuous
          have h3 := mt (supReachTime_le_iff (t := s) (r := 1) hr).2
            (not_le.2 ((WithTop.coe_lt_coe.2 (mem_Iio.1 hs)).trans_le ht))
          have h4 := (enorm_le_supUpTo (M k) le_rfl ω).trans_lt (not_le.1 h3)
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one] at h4
          exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 h4).le
        simp only [G, indicator_of_mem (hω t), clampM_eq_self h2])
    have h2 := measure_supUpTo_le_add h1 T ε
    simp only [sub_zero]
    refine h2.trans (add_le_add (measure_mono fun ω hω ↦ ?_) le_rfl)
    exact (supReachTime_le_iff (hc _ ω).isRightContinuous).1 hω
  have hlim : Tendsto (fun k ↦ P {ω | 1 ≤ supUpTo T (M k - 0) ω}
      + P {ω | ε ≤ supUpTo T (J (G k) - 0) ω}) atTop (𝓝 0) := by
    have h1 := ((h.comp hns).comp hφ.tendsto_atTop) T 1 zero_lt_one
    simpa using h1.add (hG T ε hε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle

/-- **Convergence of the integrals of left limits.** Let the filtration be complete. If adapted
càdlàg processes `Nₙ` converge to `N` uniformly on bounded intervals in probability, then `∫ Nₙ₋ dY`
converge to `∫ N₋ dY` in the same sense. No dominating process is asked for. -/
theorem IsIntegralOperator.tendstoUcp_leftProcess [𝓕.IsComplete P]
    (hJ : IsIntegralOperator 𝓕 P Y J) {Nn : ℕ → ℝ≥0 → Ω → ℝ} (ha : ∀ n, StronglyAdapted 𝓕 (Nn n))
    (hc : ∀ n ω, IsCadlag (Nn n · ω)) (hN : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω))
    (h : TendstoUcp P Nn atTop N) :
    TendstoUcp P (fun n ↦ J (leftProcess (Nn n))) atTop (J (leftProcess N)) := by
  have h1 := hJ.tendstoUcp_leftProcess_zero (Nn := fun n ↦ Nn n + (-1 : ℝ) • N)
    (fun n t ↦ (ha n t).add ((hN t).const_smul (-1 : ℝ)))
    (fun n ω ↦ (hc n ω).add ((hNc ω).const_smul (-1 : ℝ)))
    fun T ε hε ↦ by simpa [sub_eq_add_neg] using h T ε hε
  refine (h1.add (tendstoUcp_const (J (leftProcess N)))).congr (fun n ↦ ?_)
    (.of_forall fun ω t ↦ by simp)
  have e : leftProcess (Nn n + (-1 : ℝ) • N) = leftProcess (Nn n) + (-1 : ℝ) • leftProcess N :=
    funext fun z ↦ leftLim_add_mul (hc n z.2) (hNc z.2) (-1) z.1
  filter_upwards [hJ.add_smul (-1) _ _ (stronglyMeasurable_leftProcess (ha n) (hc n))
    (isLocallyBounded_leftProcess (ha n) (hc n)) (stronglyMeasurable_leftProcess hN hNc)
    (isLocallyBounded_leftProcess hN hNc)] with ω hω t
  rw [Pi.add_apply, Pi.add_apply, e, hω]
  ring

/-! ### The integral of a step -/

/-- The process `η 1_{(a, ∞)}`. -/
noncomputable def afterTime (a : ℝ≥0) (η : Ω → ℝ) (z : ℝ≥0 × Ω) : ℝ :=
  (Ioi a).indicator (fun _ ↦ η z.2) z.1

/-- `η 1_{(a, ∞)}` is locally bounded if `η` is known at the time `a`. -/
theorem isLocallyBounded_afterTime (hη : Measurable[𝓕 a] η) :
    IsLocallyBounded 𝓕 P (afterTime a η) := by
  classical
  have hS (n : ℕ) : MeasurableSet[𝓕 a] {ω | |η ω| ≤ n} :=
    (continuous_abs.measurable.comp hη) measurableSet_Iic
  refine ⟨fun n ω ↦ if |η ω| ≤ n then ⊤ else (a : WithTop ℝ≥0), fun n ↦ n,
    { isStoppingTime := fun n t ↦ ?_
      tendsto_top := .of_forall fun ω ↦ ?_
      mono := .of_forall fun ω n m hnm ↦ ?_ }, fun n ω t _ ht ↦ ?_⟩
  · have e : {ω | (if |η ω| ≤ n then ⊤ else (a : WithTop ℝ≥0)) ≤ t}
        = {ω | |η ω| ≤ n}ᶜ ∩ {_ω | a ≤ t} := by
      ext ω
      by_cases hω : |η ω| ≤ n
      · simpa only [mem_ofPred_eq, hω, ite_true, mem_inter_iff, mem_compl_iff, not_true_eq_false,
          false_and, iff_false] using (WithTop.coe_lt_top t).not_ge
      · simpa only [mem_ofPred_eq, hω, ite_false, mem_inter_iff, mem_compl_iff, not_false_eq_true,
          true_and] using WithTop.coe_le_coe
    rw [e]
    by_cases hat : a ≤ t
    · simpa [hat] using (𝓕.mono hat _ (hS n)).compl
    · simp [hat]
  · obtain ⟨m, hm⟩ := exists_nat_ge |η ω|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn ↦ ?_)
    beta_reduce
    rw [ite_eq_left (hm.trans (Nat.cast_le.2 hn))]
  · beta_reduce
    by_cases hn : |η ω| ≤ n
    · rw [ite_eq_left hn, ite_eq_left (hn.trans (Nat.cast_le.2 hnm))]
    · rw [ite_eq_right hn]
      split_ifs
      exacts [le_top, le_rfl]
  · beta_reduce at ht
    split_ifs at ht with hn
    · exact (show |afterTime a η (t, ω)| ≤ |η ω| from
        norm_indicator_le_norm_self (fun _ ↦ η ω) t).trans hn
    · rw [afterTime, indicator_of_notMem (notMem_Ioi.2 (WithTop.coe_le_coe.1 ht)), abs_zero]
      exact n.cast_nonneg

/-- **The integral of a step**: `∫ η 1_{(a, ∞)} dY = η (Y - Y^a)` for `η` known at the time `a`. -/
theorem IsIntegralOperator.afterTime_ae_eq (hJ : IsIntegralOperator 𝓕 P Y J)
    (hη : Measurable[𝓕 a] η) : StronglyMeasurable[𝓕.predictable] (afterTime a η) ∧
      ∀ᵐ ω ∂P, ∀ t, J (afterTime a η) t ω = η ω * (Y t ω - Y (min a t) ω) := by
  have h (n : ℕ) := exists_stepProcess (𝓕 := 𝓕) (fun i ↦ if i = 0 then a else max a n)
    (monotone_nat_of_le_succ fun i ↦ by by_cases h : i = 0 <;> simp [h])
    (fun _ ω ↦ clampM n (η ω)) (fun i ↦ by
      refine (measurable_clampM n).comp (hη.mono (𝓕.mono ?_) le_rfl)
      split_ifs
      exacts [le_rfl, le_max_left _ _])
    (fun _ ↦ ⟨n, fun ω ↦ clampM_abs_le n.cast_nonneg _⟩) 1
  choose V hV hVi using h
  have hlim z : Tendsto (fun n ↦ uncurry (V n) z) atTop (𝓝 (afterTime a η z)) := by
    simp only [uncurry, hV, Finset.sum_range_one, ite_true, afterTime, Nat.zero_add, one_ne_zero,
      ite_false]
    by_cases hz : a < z.1
    · rw [indicator_of_mem (mem_Ioi.2 hz)]
      refine (tendsto_clampM (η z.2)).congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge z.1
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [indicator_of_mem (show z.1 ∈ Ioc a (max a n) from
        ⟨hz, le_max_of_le_right (hm.trans (Nat.cast_le.2 hn))⟩)]
    · rw [indicator_of_notMem (notMem_Ioi.2 (not_lt.1 hz))]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [indicator_of_notMem (show z.1 ∉ Ioc a (max a (n : ℝ≥0)) from fun h ↦ hz h.1)]
  have hs : StronglyMeasurable[𝓕.predictable] (afterTime a η) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact stronglyMeasurable_of_tendsto atTop (fun n ↦ (V n).isStronglyPredictable)
      (tendsto_pi_nhds.2 hlim)
  refine ⟨hs, ?_⟩
  have h1 := hJ.tendsto (fun n ↦ uncurry (V n)) (afterTime a η) (fun z ↦ |afterTime a η z|)
    (fun n ↦ (V n).isStronglyPredictable) hs
    ((isLocallyBounded_afterTime hη).of_abs_le fun z ↦ (abs_abs _).le) (fun n z ↦ ?_) hlim
  · refine h1.ae_eq_of_tendsto ?_
    filter_upwards [ae_all_iff.2 fun n ↦ hJ.simple (V n)] with ω hω t
    refine ((tendsto_clampM (η ω)).mul_const _).congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop m] with n hn
    have e : min (max a (n : ℝ≥0)) t = t :=
      min_eq_right (le_max_of_le_right (hm.trans (Nat.cast_le.2 hn)))
    rw [hω, simpleInt, hVi]
    simp [e]
  · simp only [uncurry, hV, Finset.sum_range_one, ite_true, afterTime, Nat.zero_add, one_ne_zero,
      ite_false]
    by_cases hz : z.1 ∈ Ioc a (max a (n : ℝ≥0))
    · rw [indicator_of_mem hz, indicator_of_mem (mem_Ioi.2 hz.1)]
      exact abs_clampM_le_abs n.cast_nonneg _
    · rw [indicator_of_notMem hz, abs_zero]
      exact abs_nonneg _

/-! ### The covariation -/

/-- The left limits of an elementary integral `∫ V dX` are `V X₋` plus a sum of steps. -/
theorem leftProcess_simpleInt (V : SimpleProcess ℝ 𝓕) {ω : Ω} (hX : IsCadlag (X · ω)) {t : ℝ≥0}
    (ht : 0 < t) : leftProcess (simpleInt V X) (t, ω) = V t ω * leftProcess X (t, ω)
      + (∑ p ∈ V.value.support, afterTime p.2 (fun ω ↦ V.value p ω * X p.2 ω) (t, ω)
        - ∑ p ∈ V.value.support, afterTime p.1 (fun ω ↦ V.value p ω * X p.1 ω) (t, ω)) := by
  have h1 := simpleInt_sub_leftLim V hX t
  have h2 : simpleInt V X t ω - V t ω * X t ω
      = ∑ p ∈ V.value.support, afterTime p.2 (fun ω ↦ V.value p ω * X p.2 ω) (t, ω)
        - ∑ p ∈ V.value.support, afterTime p.1 (fun ω ↦ V.value p ω * X p.1 ω) (t, ω) := by
    rw [simpleInt, simpleIntegral_apply, SimpleProcess.apply_eq,
      indicator_of_notMem (by simpa using ht.ne'), zero_add, Finsupp.sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hle := V.le_of_mem_support_value p hp
    simp only [afterTime]
    by_cases ha : t ≤ p.1
    · rw [indicator_of_notMem (show t ∉ Ioc p.1 p.2 from fun h ↦ ha.not_gt h.1),
        indicator_of_notMem (notMem_Ioi.2 (ha.trans hle)), indicator_of_notMem (notMem_Ioi.2 ha),
        min_eq_right ha, min_eq_right (ha.trans hle)]
      ring
    · by_cases hb : t ≤ p.2
      · rw [indicator_of_mem (show t ∈ Ioc p.1 p.2 from ⟨not_le.1 ha, hb⟩),
          indicator_of_notMem (notMem_Ioi.2 hb), indicator_of_mem (mem_Ioi.2 (not_le.1 ha)),
          min_eq_left (not_le.1 ha).le, min_eq_right hb]
        ring
      · rw [indicator_of_notMem (show t ∉ Ioc p.1 p.2 from fun h ↦ hb h.2),
          indicator_of_mem (mem_Ioi.2 (not_le.1 hb)), indicator_of_mem (mem_Ioi.2 (not_le.1 ha)),
          min_eq_left (not_le.1 ha).le, min_eq_left (not_le.1 hb).le]
        ring
  rw [← h2]
  simp only [leftProcess] at h1 ⊢
  linear_combination -h1

section Covariation

variable [𝓕.IsComplete P]

/-- `[∫ V dX, Y] = ∫ V d[X, Y]` for a simple `V`. -/
theorem covariation_simpleInt_left_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) (V : SimpleProcess ℝ 𝓕) :
    ∀ᵐ ω ∂P, ∀ t, covariation (fun K ↦ I (K * uncurry ⇑V)) J (I (uncurry ⇑V)) Y t ω
      = simpleInt V (covariation I J X Y) t ω := by
  have hVs : StronglyMeasurable[𝓕.predictable] (uncurry ⇑V) := V.isStronglyPredictable
  have hVb : IsLocallyBounded 𝓕 P (uncurry ⇑V) := isLocallyBounded_simpleProcess V
  have hXs := stronglyMeasurable_leftProcess hX hXc
  have hXb := isLocallyBounded_leftProcess (P := P) hX hXc
  -- the steps
  have hmeas (p : ℝ≥0 × ℝ≥0) (hp : p ∈ V.value.support) (b : ℝ≥0) (hb : p.1 ≤ b) :
      Measurable[𝓕 b] fun ω ↦ V.value p ω * X b ω :=
    ((V.measurable_value p).mono (𝓕.mono hb) le_rfl).mul (hX b).measurable
  have hA p (hp : p ∈ V.value.support) :=
    hJ.afterTime_ae_eq (hmeas p hp p.2 (V.le_of_mem_support_value p hp))
  have hB p (hp : p ∈ V.value.support) := hJ.afterTime_ae_eq (hmeas p hp p.1 le_rfl)
  have hAb p (hp : p ∈ V.value.support) :=
    isLocallyBounded_afterTime (P := P) (hmeas p hp p.2 (V.le_of_mem_support_value p hp))
  have hBb p (hp : p ∈ V.value.support) :=
    isLocallyBounded_afterTime (P := P) (hmeas p hp p.1 le_rfl)
  obtain ⟨hA1, hA2, hA3⟩ := hJ.sum_ae_eq V.value.support (fun p hp ↦ (hA p hp).1) hAb
  obtain ⟨hB1, hB2, hB3⟩ := hJ.sum_ae_eq V.value.support (fun p hp ↦ (hB p hp).1) hBb
  have hA4 := (Finset.eventually_all V.value.support).2 fun p hp ↦ (hA p hp).2
  have hB4 := (Finset.eventually_all V.value.support).2 fun p hp ↦ (hB p hp).2
  set A := ∑ p ∈ V.value.support, afterTime p.2 fun ω ↦ V.value p ω * X p.2 ω with hAdef
  set B := ∑ p ∈ V.value.support, afterTime p.1 fun ω ↦ V.value p ω * X p.1 ω with hBdef
  have hAB1 : StronglyMeasurable[𝓕.predictable] (A + (-1 : ℝ) • B) := hA1.add (hB1.const_smul _)
  have hAB2 : IsLocallyBounded 𝓕 P (A + (-1 : ℝ) • B) := hA2.add (hB2.const_mul _)
  have hJV := hJ.ae_eq_of_ae_eqOn ((isLocalizingSequence_const_top 𝓕 P).isStoppingTime 0)
    (stronglyMeasurable_leftProcess (hI.adapted _ hVs hVb) (hI.cadlag _ hVs hVb))
    (isLocallyBounded_leftProcess (hI.adapted _ hVs hVb) (hI.cadlag _ hVs hVb))
    ((hVs.mul hXs).add (hAB1.const_smul (1 : ℝ))) ((hVb.mul hXb).add (hAB2.const_mul 1)) (by
      filter_upwards [hI.simple V] with ω hω t h0 _
      rw [leftProcess_congr hω, leftProcess_simpleInt V (hXc ω) h0]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hAdef, hBdef,
        Finset.sum_apply, uncurry]
      ring)
  filter_upwards [hI.simple V, hJV, hJ.add_smul 1 _ _ (hVs.mul hXs) (hVb.mul hXb) hAB1 hAB2,
    hJ.add_smul (-1) _ _ hA1 hA2 hB1 hB2, hA3, hB3, hA4, hB4,
    hJ.simpleInt_ae_eq V hXs hXb,
    hI.simpleInt_ae_eq V (stronglyMeasurable_leftProcess hY hYc)
      (isLocallyBounded_leftProcess hY hYc)] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 t
  have e : simpleInt V X 0 ω = 0 := by
    rw [simpleInt, simpleIntegral_apply]
    simp
  rw [covariation, h2 t le_top, h3, h4, h5, h6, ← h9, mul_comm (leftProcess Y), ← h10, h1, h1, e,
    Finset.sum_congr rfl fun p hp ↦ h7 p hp t, Finset.sum_congr rfl fun p hp ↦ h8 p hp t]
  simp only [simpleInt, simpleIntegral_apply]
  rw [zero_mul, sub_zero, Finset.sum_mul, ← Finset.sum_sub_distrib, one_mul, neg_one_mul,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← sub_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hle := V.le_of_mem_support_value p hp
  simp only [covariation]
  rcases le_total p.1 t with h1 | h1 <;> rcases le_total p.2 t with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    ring
  · rw [min_eq_left h1, min_eq_right h2]
    ring
  · rw [min_eq_right h1, min_eq_left h2, le_antisymm (hle.trans h2) h1]
    ring
  · rw [min_eq_right h1, min_eq_right h2]
    ring

/-- **The covariation of an integral**: `[∫ H dX, Y] = ∫ H d[X, Y]`. Let the filtration be complete,
`X` and `Y` adapted and càdlàg with integral operators, and `H` predictable and locally bounded.
Here `K ↦ ∫ K H dX` is the integral operator of `∫ H dX`, and `L` is any integral operator of
`[X, Y]`. -/
theorem covariation_integral_left_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hL : IsIntegralOperator 𝓕 P (covariation I J X Y) L)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, covariation (fun K ↦ I (K * H)) J (I H) Y t ω = L H t ω := by
  have hYs := stronglyMeasurable_leftProcess hY hYc
  have hYb := isLocallyBounded_leftProcess (P := P) hY hYc
  refine predictable_induction
    (C := fun H ↦ ∀ᵐ ω ∂P, ∀ t, covariation (fun K ↦ I (K * H)) J (I H) Y t ω = L H t ω)
    (fun V ↦ ?_) (fun a H G hH hHb hG hGb h1 h2 ↦ ?_) (fun Hn H K hHn hH hK hle hlim h ↦ ?_) hH hb
  · filter_upwards [covariation_simpleInt_left_ae_eq hI hJ hX hXc hY hYc V, hL.simple V]
      with ω h1 h2 t
    rw [h1, h2]
  · have hHG := hI.add_smul a H G hH hHb hG hGb
    have hsH := hI.adapted H hH hHb
    have hcH := hI.cadlag H hH hHb
    have hsG := hI.adapted G hG hGb
    have hcG := hI.cadlag G hG hGb
    have hs : StronglyMeasurable[𝓕.predictable] (H + a • G) := hH.add (hG.const_smul a)
    have hsb : IsLocallyBounded 𝓕 P (H + a • G) := hHb.add (hGb.const_mul a)
    have hJ1 := hJ.ae_eq_of_ae_eqOn ((isLocalizingSequence_const_top 𝓕 P).isStoppingTime 0)
      (stronglyMeasurable_leftProcess (hI.adapted _ hs hsb) (hI.cadlag _ hs hsb))
      (isLocallyBounded_leftProcess (hI.adapted _ hs hsb) (hI.cadlag _ hs hsb))
      ((stronglyMeasurable_leftProcess hsH hcH).add
        ((stronglyMeasurable_leftProcess hsG hcG).const_smul a))
      ((isLocallyBounded_leftProcess hsH hcH).add
        ((isLocallyBounded_leftProcess hsG hcG).const_mul a)) (by
        filter_upwards [hHG] with ω hω t _ _
        rw [leftProcess, show (I (H + a • G) · ω) = fun t ↦ I H t ω + a * I G t ω from funext hω]
        exact leftLim_add_mul (hcH ω) (hcG ω) a t)
    filter_upwards [h1, h2, hHG, hJ1, hL.add_smul a H G hH hHb hG hGb,
      hI.add_smul a (leftProcess Y * H) (leftProcess Y * G) (hYs.mul hH) (hYb.mul hHb)
        (hYs.mul hG) (hYb.mul hGb),
      hJ.add_smul a _ _ (stronglyMeasurable_leftProcess hsH hcH)
        (isLocallyBounded_leftProcess hsH hcH) (stronglyMeasurable_leftProcess hsG hcG)
        (isLocallyBounded_leftProcess hsG hcG)] with ω h1 h2 h3 h4 h5 h6 h7 t
    rw [h5, ← h1, ← h2]
    simp only [covariation]
    rw [mul_add, mul_smul_comm, h6, h4 t le_top, h7, h3, h3]
    ring
  · have hbn n : IsLocallyBounded 𝓕 P (Hn n) := hK.of_abs_le fun z ↦ (hle n z).trans (le_abs_self _)
    have hbH : IsLocallyBounded 𝓕 P H := hK.of_tendsto hle hlim
    obtain ⟨φ, hφ, hae⟩ := (hI.tendsto Hn H K hHn hH hK hle hlim).exists_subseq_ae_tendsto
    have h1 := hI.tendsto (fun n ↦ leftProcess Y * Hn n) (leftProcess Y * H)
      (fun z ↦ |leftProcess Y z| * K z) (fun n ↦ hYs.mul (hHn n)) (hYs.mul hH)
      ((hYb.mul hK).of_abs_le fun z ↦ by rw [Pi.mul_apply, abs_mul, abs_mul, abs_abs])
      (fun n z ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul_of_nonneg_left (hle n z) (abs_nonneg _))
      fun z ↦ (hlim z).const_mul _
    have h2 := hJ.tendstoUcp_leftProcess (fun n ↦ hI.adapted _ (hHn n) (hbn n))
      (fun n ↦ hI.cadlag _ (hHn n) (hbn n)) (hI.adapted _ hH hbH) (hI.cadlag _ hH hbH)
      (hI.tendsto Hn H K hHn hH hK hle hlim)
    have h3 := hL.tendsto Hn H K hHn hH hK hle hlim
    have h4 := ((h1.add h2).add h3).comp hφ
    have h5 := h4.ae_eq_of_tendsto (Z := fun t ω ↦ I H t ω * Y t ω - I H 0 ω * Y 0 ω) (by
      filter_upwards [ae_all_iff.2 h, hae] with ω h5 h6 t
      refine (((h6 t).mul_const _).sub ((h6 0).mul_const _)).congr fun k ↦ ?_
      have := h5 (φ k) t
      simp only [covariation] at this
      simp only [Pi.add_apply]
      linear_combination this)
    filter_upwards [h5] with ω h5 t
    have := h5 t
    simp only [Pi.add_apply] at this
    simp only [covariation]
    linear_combination -this

/-- An integral operator for the covariation of two integrals: if `L` is one for `[X, Y]`, then
`G ↦ ∫ G H d[X, Y]` is one for `[∫ H dX, Y]`. The hypotheses are those of
`covariation_integral_left_ae_eq`. -/
theorem isIntegralOperator_covariation_integral_left (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hL : IsIntegralOperator 𝓕 P (covariation I J X Y) L)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    IsIntegralOperator 𝓕 P (covariation (fun K ↦ I (K * H)) J (I H) Y) fun G ↦ L (G * H) :=
  (hL.assoc hH hb).iff_of_sub_zero.2 <| by
    filter_upwards [covariation_integral_left_ae_eq hI hJ hL hX hXc hY hYc hH hb] with ω h t
    rw [h, h]

/-- **The covariation of two integrals**: `[∫ H dX, ∫ K dY] = ∫ H K d[X, Y]`. Let the filtration be
complete, `X` and `Y` adapted and càdlàg with integral operators, and `H` and `K` predictable and
locally bounded. Here `L` is any integral operator of `[X, Y]`. -/
theorem covariation_integral_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hL : IsIntegralOperator 𝓕 P (covariation I J X Y) L)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hHb : IsLocallyBounded 𝓕 P H) (hK : StronglyMeasurable[𝓕.predictable] K)
    (hKb : IsLocallyBounded 𝓕 P K) :
    ∀ᵐ ω ∂P, ∀ t, covariation (fun G ↦ I (G * H)) (fun G ↦ J (G * K)) (I H) (J K) t ω
      = L (H * K) t ω := by
  have h1 := isIntegralOperator_covariation_integral_left hJ hI
    (covariation_comm I J X Y ▸ hL) hY hYc hX hXc hK hKb
  rw [covariation_comm] at h1
  exact covariation_integral_left_ae_eq hI (hJ.assoc hK hKb) h1 hX hXc (hJ.adapted K hK hKb)
    (hJ.cadlag K hK hKb) hH hHb

/-! ### Adding a continuous process of finite variation -/

omit [𝓕.IsComplete P] in
/-- **A continuous process `F` of finite variation does not change a covariation**:
`[F + a X, Y] = a [X, Y]`. Let the measure be finite, and let `F`, `X` and `Y` be adapted and càdlàg
with integral operators. The process `F` may start anywhere, and its paths need to be continuous and
of locally bounded variation only almost surely. -/
theorem covariation_add_smul_of_continuous_ae_eq [IsFiniteMeasure P] {F : ℝ≥0 → Ω → ℝ}
    {G K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {a : ℝ} (hK : IsIntegralOperator 𝓕 P (F + a • X) K)
    (hG : IsIntegralOperator 𝓕 P F G) (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hF : StronglyAdapted 𝓕 F) (hFc : ∀ ω, IsCadlag (F · ω))
    (hF' : ∀ᵐ ω ∂P, Continuous (F · ω) ∧ LocallyBoundedVariationOn (F · ω) univ)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ t, covariation K J (F + a • X) Y t ω = a * covariation I J X Y t ω := by
  filter_upwards [covariation_add_smul_ae_eq hK hG hI hJ hF hFc hX hXc hY hYc,
    covariation_ae_eq_zero hG hJ hF hFc (hF'.mono fun _ h ↦ h.2) hY hYc
      (hF'.mono fun _ h _ ↦ .inl h.1.continuousAt)] with ω h1 h2 t
  rw [h1, h2, zero_add]

omit [𝓕.IsComplete P] in
/-- **The covariation depends only on the increments** of the two processes. Let the measure be
finite, and let all processes be adapted and càdlàg with integral operators. In particular the
choice of the operators does not matter. -/
theorem covariation_ae_eq_of_sub_zero [IsFiniteMeasure P] {X' Y' : ℝ≥0 → Ω → ℝ}
    {I' J' : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hI : IsIntegralOperator 𝓕 P X I)
    (hI' : IsIntegralOperator 𝓕 P X' I') (hJ : IsIntegralOperator 𝓕 P Y J)
    (hJ' : IsIntegralOperator 𝓕 P Y' J') (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hX' : StronglyAdapted 𝓕 X') (hXc' : ∀ ω, IsCadlag (X' · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) (hY' : StronglyAdapted 𝓕 Y') (hYc' : ∀ ω, IsCadlag (Y' · ω))
    (hXX : ∀ᵐ ω ∂P, ∀ t, X t ω - X 0 ω = X' t ω - X' 0 ω)
    (hYY : ∀ᵐ ω ∂P, ∀ t, Y t ω - Y 0 ω = Y' t ω - Y' 0 ω) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J X Y t ω = covariation I' J' X' Y' t ω := by
  -- one process at a time: the difference of the two is constant in time
  have key {X X' Y : ℝ≥0 → Ω → ℝ} {I I' J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
      (hI : IsIntegralOperator 𝓕 P X I) (hI' : IsIntegralOperator 𝓕 P X' I')
      (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
      (hX' : StronglyAdapted 𝓕 X') (hXc' : ∀ ω, IsCadlag (X' · ω)) (hY : StronglyAdapted 𝓕 Y)
      (hYc : ∀ ω, IsCadlag (Y · ω)) (h : ∀ᵐ ω ∂P, ∀ t, X t ω - X 0 ω = X' t ω - X' 0 ω) :
      ∀ᵐ ω ∂P, ∀ t, covariation I J X Y t ω = covariation I' J X' Y t ω := by
    have hF : StronglyAdapted 𝓕 fun (_ : ℝ≥0) ω ↦ X 0 ω - X' 0 ω := fun t ↦
      ((hX 0).sub (hX' 0)).mono (𝓕.mono zero_le)
    have hG : IsIntegralOperator 𝓕 P (fun (_ : ℝ≥0) ω ↦ X 0 ω - X' 0 ω)
        fun H ↦ (0 : ℝ) • I H :=
      (hI.const_smul 0).iff_of_sub_zero.2 (.of_forall fun ω t ↦ by simp)
    have hK := hG.add (hI'.const_smul 1)
    filter_upwards [covariation_ae_eq hI hK hJ hJ hX hXc
        (by simpa only [one_smul] using hF.add hX')
        (fun ω ↦ by rw [one_smul]; exact IsCadlag.const.add (hXc' ω)) hY hYc hY hYc
        (h.mono fun ω h t ↦ by
          have := h t
          simp only [Pi.add_apply, one_smul]
          linear_combination this) (.of_forall fun _ _ ↦ rfl),
      covariation_add_smul_of_continuous_ae_eq hK hG hI' hJ hF (fun _ ↦ IsCadlag.const)
        (.of_forall fun ω ↦ ⟨continuous_const,
          (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩)
        hX' hXc' hY hYc] with ω h1 h2 t
    rw [h1, h2, one_mul]
  filter_upwards [key hI hI' hJ hX hXc hX' hXc' hY hYc hXX,
    key hJ hJ' hI' hY hYc hY' hYc' hX' hXc' hYY] with ω h1 h2 t
  rw [h1, covariation_comm I' J, h2, covariation_comm J']

omit [𝓕.IsComplete P] in
/-- **The covariation of stopped processes is the stopped covariation**, for a stopping time. -/
theorem covariation_stoppedProcess_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) :
    ∀ᵐ ω ∂P, ∀ t, covariation (fun H ↦ stoppedProcess (I H) σ) (fun H ↦ stoppedProcess (J H) σ)
      (stoppedProcess X σ) (stoppedProcess Y σ) t ω
        = stoppedProcess (covariation I J X Y) σ t ω := by
  have h {U V : ℝ≥0 → Ω → ℝ} {G : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hG : IsIntegralOperator 𝓕 P U G)
      (hV : StronglyAdapted 𝓕 V) (hVc : ∀ ω, IsCadlag (V · ω)) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) ≤ σ ω → G (leftProcess (stoppedProcess V σ)) t ω
          = G (leftProcess V) t ω := by
    have hVa := stronglyAdapted_stoppedProcess hV (fun ω ↦ (hVc ω).isRightContinuous) hσ
    have hVc' (ω : Ω) : IsCadlag (stoppedProcess V σ · ω) := (hVc ω).stoppedProcess σ
    exact hG.ae_eq_of_eqOn hσ (stronglyMeasurable_leftProcess hVa hVc')
      (isLocallyBounded_leftProcess hVa hVc') (stronglyMeasurable_leftProcess hV hVc)
      (isLocallyBounded_leftProcess hV hVc) fun ω t h0 ht ↦ leftProcess_stoppedProcess hVc h0 ht
  filter_upwards [h hI hY hYc, h hJ hX hXc] with ω h1 h2 t
  have h3 := (coe_untopA_min t (σ ω)).trans_le (min_le_right _ _)
  have h0 (Z : ℝ≥0 → Ω → ℝ) : stoppedProcess Z σ 0 ω = Z 0 ω :=
    stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω from bot_le)
  simp only [covariation, h0]
  simp only [stoppedProcess, covariation]
  rw [← h1 _ h3, ← h2 _ h3]

/-- **The covariation with a short position**: if `Z = Z₀ - ∫ H dX` with a locally bounded
predictable `H`, then `[Z, Y] = -∫ H d[X, Y]`. -/
theorem covariation_ae_eq_neg_integral [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    {K D : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J)
    (hK : IsIntegralOperator 𝓕 P Z K) (hD : IsIntegralOperator 𝓕 P (covariation I J X Y) D)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsCadlag (Z · ω))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H)
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω - I H t ω) :
    ∀ᵐ ω ∂P, ∀ t, covariation K J Z Y t ω = -D H t ω := by
  have hH' : StronglyMeasurable[𝓕.predictable] ((-1 : ℝ) • H) := hH.const_smul (-1)
  have hb' : IsLocallyBounded 𝓕 P ((-1 : ℝ) • H) := hb.const_mul (-1)
  have h1 := covariation_ae_eq_of_sub_zero hK (hI.assoc hH' hb') hJ hJ hZ hZc
    (hI.adapted _ hH' hb') (hI.cadlag _ hH' hb') hY hYc hY hYc (by
      filter_upwards [h, hI.neg_ae_eq hH hb, hI.zero_ae_eq hH hb] with ω h3 h4 h5 t
      rw [h3 t, h4 t, h4 0, h5]
      ring) (.of_forall fun _ _ ↦ rfl)
  filter_upwards [h1, covariation_integral_left_ae_eq hI hJ hD hX hXc hY hYc hH' hb',
    hD.neg_ae_eq hH hb] with ω h1 h2 h3 t
  rw [h1 t, h2 t, h3 t]

end Covariation

/-! ### Brownian motion with drift -/

variable {W M : ℝ≥0 → Ω → ℝ}

/-- Brownian motion minus its starting value: a continuous martingale from `0` with bracket `t`. -/
private lemma isLocalBracket_brownian_sub_zero [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hM : M = fun t ω ↦ W t ω - W 0 ω) :
    StronglyAdapted 𝓕 M ∧ (∀ ω, Continuous (M · ω)) ∧ (∀ ω, M 0 ω = 0) ∧ IsLocalMartingale M 𝓕 P ∧
      IsLocalBracket 𝓕 P M fun t _ ↦ (t : ℝ) := by
  have had : StronglyAdapted 𝓕 M := fun t ↦ hM ▸
    (hW.stronglyAdapted t).sub ((hW.stronglyAdapted 0).mono (𝓕.mono zero_le))
  have hc (ω : Ω) : Continuous (M · ω) := hM ▸ (hWc ω).sub continuous_const
  have hB : IsFilteredPreBrownian M 𝓕 P := hW.congr had fun t ↦ by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h
    simp [hM, h]
  exact ⟨had, hc, fun ω ↦ by simp [hM], Locally.of_prop
    ⟨IsPreBrownianReal.isMartingale M 𝓕 P, fun ω ↦ (hc ω).isCadlag⟩,
    (isBracket_brownian hB).isLocalBracket hc⟩

/-- A Brownian motion of a filtration with continuous paths is a local martingale. -/
theorem isLocalMartingale_brownian [IsProbabilityMeasure P] (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) : IsLocalMartingale W 𝓕 P :=
  .of_prop ⟨hW.isMarkovMartingale.martingale, fun ω ↦ (hWc ω).isCadlag⟩

/-- A Brownian motion of a filtration with continuous paths is an integrator. -/
theorem isIntegrator_brownian [IsProbabilityMeasure P] (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) : IsIntegrator 𝓕 P W :=
  isIntegrator_of_isLocalMartingale (isLocalMartingale_brownian hW hWc) hW.stronglyAdapted
    fun ω ↦ (hWc ω).isCadlag

/-- Brownian motion with drift is an integrator, for every filtration: `b t + σ W_t` for a Brownian
motion `W` of the filtration with continuous paths and a probability measure. -/
theorem isIntegrator_drift_brownian [IsProbabilityMeasure P] (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) (b σ : ℝ) :
    IsIntegrator 𝓕 P fun t ω ↦ b * t + σ * W t ω :=
  (isIntegrator_time.const_smul b).add ((isIntegrator_brownian hW hWc).const_smul σ)

/-- **Brownian motion with drift as an integrator.** Let `P` be a probability measure, `𝓕` complete,
and `W` a Brownian motion of `𝓕` with continuous paths. Then `Y_t = b t + σ W_t` has an integral
operator, and `[Y, Y]_t = σ² t` for each of its integral operators. -/
theorem isIntegralOperator_drift_brownian [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω)) {b σ : ℝ}
    (hY : Y = fun t ω ↦ b * t + σ * W t ω) :
    (∃ J, IsIntegralOperator 𝓕 P Y J) ∧ ∀ J, IsIntegralOperator 𝓕 P Y J →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, covariation J J Y Y t ω = σ ^ 2 * t := by
  obtain ⟨had, hc, h0, hM, hA⟩ := isLocalBracket_brownian_sub_zero hW hWc rfl
  set M : ℝ≥0 → Ω → ℝ := fun t ω ↦ W t ω - W 0 ω with hMdef
  have hF := isFiniteVariationProcess_const_mul_time (𝓕 := 𝓕) b
  set F : ℝ≥0 → Ω → ℝ := fun t _ ↦ b * t with hFdef
  have hFc (ω : Ω) : IsCadlag (F · ω) := (hF.continuous ω).isCadlag
  have hMc (ω : Ω) : IsCadlag (M · ω) := (hc ω).isCadlag
  obtain ⟨G, hG, -⟩ := IsSemimartingaleDecomposition.exists_isIntegralOperator
    (P := P) (𝓕 := 𝓕) (X := M) (M := M) (F := fun t _ ↦ 0 * (t : ℝ))
    ⟨hM, had, hc, h0, isFiniteVariationProcess_const_mul_time 0, fun t ω ↦ by
      rw [show M 0 ω = 0 from h0 ω]
      ring⟩
  have hR := hF.toIsCadlagFiniteVariation.isIntegralOperator (P := P)
  set R := hF.toIsCadlagFiniteVariation.stieltjesOperator
  have hinc (t : ℝ≥0) (ω : Ω) : Y t ω - Y 0 ω = (F + σ • M) t ω - (F + σ • M) 0 ω := by
    simp only [hY, hMdef, hFdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨_, (hR.add (hG.const_smul σ)).iff_of_sub_zero.2 <|
    .of_forall fun ω t ↦ (hinc t ω).symm⟩, fun J hJ ↦ ?_⟩
  have hYa : StronglyAdapted 𝓕 Y := fun t ↦ hY ▸
    stronglyMeasurable_const.add ((hW.stronglyAdapted t).const_mul σ)
  have hYc (ω : Ω) : IsCadlag (Y · ω) := by
    have : Continuous (Y · ω) := by
      have := hWc ω
      rw [hY]
      fun_prop
    exact this.isCadlag
  have hJ' := hJ.iff_of_sub_zero.2 (.of_forall fun ω t ↦ hinc t ω)
  have hT : StronglyAdapted 𝓕 (F + σ • M) := fun t ↦ (hF.adapted t).add ((had t).const_smul σ)
  have hTc (ω : Ω) : IsCadlag ((F + σ • M) · ω) := (hFc ω).add ((hMc ω).const_smul σ)
  have hF' : ∀ᵐ ω ∂P, Continuous (F · ω) ∧ LocallyBoundedVariationOn (F · ω) univ :=
    .of_forall fun ω ↦ ⟨hF.continuous ω, hF.boundedVariation ω⟩
  filter_upwards [hA.covariation_ae_eq hM had hc h0 hG,
    covariation_ae_eq_of_sub_zero hJ hJ' hJ hJ' hYa hYc hT hTc hYa hYc hT hTc
      (.of_forall fun ω t ↦ hinc t ω) (.of_forall fun ω t ↦ hinc t ω),
    covariation_add_smul_of_continuous_ae_eq hJ' hR hG hJ' hF.adapted hFc hF' had hMc hT hTc,
    covariation_add_smul_of_continuous_ae_eq hJ' hR hG hG hF.adapted hFc hF' had hMc had hMc]
    with ω h1 h2 h3 h4 t
  rw [h2 t, h3 t, covariation_comm, h4 t, h1 t]
  ring

open ItoIntegralL2 (timeMeasure) in
/-- **An Itô process as an integrator.** Let `P` be a probability measure, `𝓕` complete, `W` a
Brownian motion of `𝓕` with continuous paths, and `J` an integral operator of `W`. Let `b` and `σ`
be predictable and locally bounded, and let `X₀` be known at time `0`. There is an adapted process
`Y` with continuous paths and `Y_t = X₀ + ∫₀ᵗ b ds + ∫₀ᵗ σ dW` for all `t`, almost surely. The
integral against `Y` is `∫ H dY = ∫ H b ds + ∫ H σ dW`, and the integral against `[Y, Y]` is
`∫ H σ² ds`. -/
theorem exists_isIntegralOperator_itoProcess [IsProbabilityMeasure P] [𝓕.IsComplete P]
    {b σ : ℝ≥0 × Ω → ℝ} (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hJ : IsIntegralOperator 𝓕 P W J) (hb : StronglyMeasurable[𝓕.predictable] b)
    (hbb : IsLocallyBounded 𝓕 P b) (hσ : StronglyMeasurable[𝓕.predictable] σ)
    (hσb : IsLocallyBounded 𝓕 P σ) {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[𝓕 0] X₀) :
    ∃ (Y : ℝ≥0 → Ω → ℝ) (I L : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ), StronglyAdapted 𝓕 Y ∧
      (∀ ω, Continuous (Y · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = X₀ ω + ∫ s in Ioc 0 t, b (s, ω) ∂timeMeasure + J σ t ω) ∧
      IsIntegralOperator 𝓕 P Y I ∧ IsIntegralOperator 𝓕 P (covariation I I Y Y) L ∧
      ∀ H : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] H → IsLocallyBounded 𝓕 P H →
        ∀ᵐ ω ∂P, ∀ t,
          I H t ω = ∫ s in Ioc 0 t, H (s, ω) * b (s, ω) ∂timeMeasure + J (H * σ) t ω ∧
            L H t ω = ∫ s in Ioc 0 t, H (s, ω) * σ (s, ω) ^ 2 ∂timeMeasure := by
  -- the integral against the time
  have hT := isFiniteVariationProcess_const_mul_time (𝓕 := 𝓕) 1
  set R := hT.toIsCadlagFiniteVariation.stieltjesOperator
  have hR : IsIntegralOperator 𝓕 P (fun (t : ℝ≥0) (_ : Ω) ↦ 1 * (t : ℝ)) R :=
    hT.toIsCadlagFiniteVariation.isIntegralOperator
  have hRt {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H)
      (hHb : IsLocallyBounded 𝓕 P H) :
      ∀ᵐ ω ∂P, ∀ t, R H t ω = ∫ s in Ioc 0 t, H (s, ω) ∂timeMeasure :=
    hR.time_ae_eq (.of_forall fun _ _ ↦ one_mul _) hH hHb
  have hF : IsFiniteVariationProcess 𝓕 (R b) := hT.isFiniteVariationProcess_stieltjesOperator hb hbb
  have hFc (ω : Ω) : IsCadlag (R b · ω) := (hF.continuous ω).isCadlag
  have hF' : ∀ᵐ ω ∂P, Continuous (R b · ω) ∧ LocallyBoundedVariationOn (R b · ω) univ :=
    .of_forall fun ω ↦ ⟨hF.continuous ω, hF.boundedVariation ω⟩
  -- the martingale part
  have hMa : StronglyAdapted 𝓕 (J σ) := hJ.adapted σ hσ hσb
  have hMc : ∀ ω, IsCadlag (J σ · ω) := hJ.cadlag σ hσ hσb
  have hMc' : ∀ᵐ ω ∂P, Continuous (J σ · ω) := hJ.ae_continuous (.of_forall hWc) hσ hσb
  have hG := hR.assoc hb hbb
  have hI := hJ.assoc hσ hσb
  have hS : IsIntegralOperator 𝓕 P (R b + (1 : ℝ) • J σ) fun H ↦ R (H * b) + J (H * σ) := by
    simpa only [one_smul] using hG.add hI
  have hMa' : StronglyAdapted 𝓕 ((1 : ℝ) • J σ) := fun t ↦ (hMa t).const_smul (1 : ℝ)
  have hTa : StronglyAdapted 𝓕 (R b + (1 : ℝ) • J σ) := hF.adapted.add hMa'
  obtain ⟨Y, hY, hYc, hYe⟩ := exists_stronglyAdapted_forall_of_ae (P := P) (𝓕 := 𝓕)
    (A := fun t ω ↦ X₀ ω + (R b + (1 : ℝ) • J σ) t ω) (p := Continuous) (c := fun _ ↦ 0)
    (fun t ↦ (hX₀.mono (𝓕.mono zero_le)).add (hTa t))
    continuous_const (hMc'.mono fun ω h ↦
      continuous_const.add ((hF.continuous ω).add (h.const_smul (1 : ℝ))))
  have hYS : ∀ᵐ ω ∂P, ∀ t, (R b + (1 : ℝ) • J σ) t ω - (R b + (1 : ℝ) • J σ) 0 ω
      = Y t ω - Y 0 ω := hYe.mono fun ω h t ↦ by rw [← h, ← h, add_sub_add_left_eq_sub]
  have hIY := hS.iff_of_sub_zero.2 hYS
  -- the quadratic variation
  have hWW : IsIntegralOperator 𝓕 P (covariation J J W W) R := by
    have h1 := (isIntegralOperator_drift_brownian hW hWc (b := 0) (σ := 1) (Y := W)
      (by simp only [zero_mul, one_mul, zero_add])).2 J hJ
    refine hR.iff_of_sub_zero.2 (h1.mono fun ω h t ↦ ?_)
    rw [h, h]
    simp
  have hσ2 : StronglyMeasurable[𝓕.predictable] (σ * σ) := hσ.mul hσ
  have hσ2b : IsLocallyBounded 𝓕 P (σ * σ) := hσb.mul hσb
  have hYY : ∀ᵐ ω ∂P, ∀ t, covariation (fun H ↦ R (H * b) + J (H * σ))
      (fun H ↦ R (H * b) + J (H * σ)) Y Y t ω = R (σ * σ) t ω := by
    have hTc (ω : Ω) : IsCadlag ((R b + (1 : ℝ) • J σ) · ω) :=
      (hFc ω).add ((hMc ω).const_smul (1 : ℝ))
    have hYc' (ω : Ω) : IsCadlag (Y · ω) := (hYc ω).isCadlag
    have hYS' := hYS.mono fun ω h t ↦ (h t).symm
    filter_upwards [covariation_ae_eq_of_sub_zero hIY hS hIY hS hY hYc' hTa hTc hY hYc' hTa hTc
        hYS' hYS',
      covariation_add_smul_of_continuous_ae_eq hS hG hI hS hF.adapted hFc hF' hMa hMc hTa hTc,
      covariation_add_smul_of_continuous_ae_eq hS hG hI hI hF.adapted hFc hF' hMa hMc hMa hMc,
      covariation_integral_ae_eq hJ hJ hWW hW.stronglyAdapted (fun ω ↦ (hWc ω).isCadlag)
        hW.stronglyAdapted (fun ω ↦ (hWc ω).isCadlag) hσ hσb hσ hσb] with ω h1 h2 h3 h4 t
    rw [h1 t, h2 t, covariation_comm, h3 t, h4 t, one_mul, one_mul]
  have hR0 : ∀ᵐ ω ∂P, R (σ * σ) 0 ω = 0 := (hRt hσ2 hσ2b).mono fun ω h ↦ by simp [h]
  refine ⟨Y, fun H ↦ R (H * b) + J (H * σ), fun H ↦ R (H * (σ * σ)), hY, hYc, ?_, hIY,
    (hR.assoc hσ2 hσ2b).iff_of_sub_zero.2 ?_, fun H hH hHb ↦ ?_⟩
  · filter_upwards [hYe, hRt hb hbb] with ω h1 h2 t
    rw [← h1 t, Pi.add_apply, Pi.add_apply, h2 t, Pi.smul_apply, Pi.smul_apply, one_smul, add_assoc]
  · filter_upwards [hYY] with ω h t
    rw [h, h]
  · filter_upwards [hRt (hH.mul hb) (hHb.mul hbb), hRt (hH.mul hσ2) (hHb.mul hσ2b)] with ω h1 h2 t
    refine ⟨?_, ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, h1 t]
      rfl
    · rw [h2 t]
      simp only [Pi.mul_apply, pow_two]

end MathFinLib
