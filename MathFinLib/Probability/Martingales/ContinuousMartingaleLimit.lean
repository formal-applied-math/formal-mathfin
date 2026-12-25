/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Dependence.IndepLimit
public import MathFinLib.Probability.Martingales.DoobLp
public import MathFinLib.Probability.Martingales.LocalisationInMeasure
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# Limits of continuous martingales

Let `Xₙ` be martingales with continuous paths, constant after a time `T`, whose terminal values
are Cauchy in mean square. If the filtration contains the measurable `P`-null sets there is a
martingale `N` with continuous paths to which `Xₙ` converges uniformly in time in mean square, and
along a subsequence uniformly almost surely. The quadratic variation and the stochastic integral of
a continuous martingale are both built as such limits. The measure need not be complete: the proof
changes `Xₙ` on one measurable null set.

One construction gives both results. If the terminal values converge in mean to the value at `T`
of some martingale, that martingale has a continuous version, to which a subsequence converges
uniformly by the maximal inequality. In mean square the martingale is `E[Z | 𝓕 t]` for the limit
`Z` of the terminal values, and Doob's inequality gives the convergence in mean square.

## Main results

* `exists_continuous_martingale_of_tendsto_eLpNorm`: a martingale whose value at `T` is a limit in
  mean of values of continuous martingales has a continuous version.
* `exists_martingale_limit`: the limit martingale in mean square.

## References

* [I. Karatzas and S. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], §1.5

## Tags

continuous martingale, Doob inequality, completeness, null sets, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℕ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- The limit in mean, with what the mean-square case also needs: the version is constant after
`T`, vanishes at time `0` where every `Xₙ` does, and a subsequence converges to it uniformly on
`[0, T]`. -/
private lemma exists_continuous_limit [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (h0 : ItoLocalMartingale.nullsAlg mΩ P ≤ 𝓕 0) (hX : ∀ n, Martingale (X n) 𝓕 P)
    (hc : ∀ n ω, Continuous fun t ↦ X n t ω) (hM : Martingale M 𝓕 P)
    (hlim : Tendsto (fun n ↦ eLpNorm (X n T - M T) 1 P) atTop (𝓝 0)) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ t ≤ T, N t =ᵐ[P] M t) ∧ (∀ t ω, N (min t T) ω = N t ω) ∧
      (∀ ω, (∀ n, X n 0 ω = 0) → N 0 ω = 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
        TendstoUniformlyOn (fun n t ↦ X (φ n) t ω) (fun t ↦ N t ω) atTop (Set.Icc 0 T) := by
  have hXm (n : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (X n t) P := ((hX n).integrable t).1
  -- a subsequence with fast convergence at `T`
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_eventually
    (P := fun k n ↦ eLpNorm (X n T - M T) 1 P ≤ 2⁻¹ ^ (2 * k + 1))
    fun k ↦ hlim.eventually_le_const (ENNReal.pow_pos (by simp) _)
  let D (k : ℕ) : ℝ≥0 → Ω → ℝ := X (φ (k + 1)) - X (φ k)
  have hD (k : ℕ) : Martingale (D k) 𝓕 P := (hX _).sub (hX _)
  -- Doob's inequality for the gaps
  have hS (k : ℕ) : P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ ⨆ i : Set.Iic T, ‖D k i ω‖ₑ} ≤ 2⁻¹ ^ k := by
    have h1 : eLpNorm (D k T) 1 P ≤ 2⁻¹ ^ (2 * k) := by
      calc eLpNorm (D k T) 1 P
          = eLpNorm ((X (φ (k + 1)) T - M T) - (X (φ k) T - M T)) 1 P := by
            rw [sub_sub_sub_cancel_right]; rfl
        _ ≤ 2⁻¹ ^ (2 * (k + 1) + 1) + 2⁻¹ ^ (2 * k + 1) :=
            (eLpNorm_sub_le le_rfl).trans (add_le_add (hφ' _) (hφ' _))
        _ ≤ 2⁻¹ ^ (2 * k + 1) + 2⁻¹ ^ (2 * k + 1) :=
            add_le_add (pow_le_pow_right_of_le_one' (by simp) (by omega)) le_rfl
        _ = 2⁻¹ ^ (2 * k) := by rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    have h2 := maximal_ineq_ennreal (hD k).submartingale_norm (fun _ _ ↦ norm_nonneg _)
      ((2⁻¹ : ℝ≥0) ^ k) T fun ω ↦ ((hc _ ω).sub (hc _ ω)).norm.isRightContinuous
    have hr : (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) = 2⁻¹ ^ k := by
      rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    simp only [ofReal_norm, hr] at h2
    have h3 : (2⁻¹ : ℝ≥0∞) ^ k * P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ ⨆ i : Set.Iic T, ‖D k i ω‖ₑ}
        ≤ 2⁻¹ ^ k * 2⁻¹ ^ k := by
      calc (2⁻¹ : ℝ≥0∞) ^ k * P {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ ⨆ i : Set.Iic T, ‖D k i ω‖ₑ}
          = ENNReal.ofReal (((2⁻¹ : ℝ≥0) ^ k : ℝ≥0)
              * P.real {ω | (2⁻¹ : ℝ≥0∞) ^ k ≤ ⨆ i : Set.Iic T, ‖D k i ω‖ₑ}) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, hr,
              ofReal_measureReal]
        _ ≤ ENNReal.ofReal (∫ ω, ‖D k T ω‖ ∂P) := ENNReal.ofReal_le_ofReal
            (h2.trans (setIntegral_le_integral ((hD k).integrable T).norm
              (.of_forall fun _ ↦ norm_nonneg _)))
        _ = eLpNorm (D k T) 1 P := by
            rw [ofReal_integral_norm_eq_lintegral_eNorm ((hD k).integrable T),
              eLpNorm_one_eq_lintegral_eNorm ((hD k).integrable T).1]
        _ ≤ 2⁻¹ ^ k * 2⁻¹ ^ k := by rwa [← pow_add, ← two_mul]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.pow_pos (by simp) _).ne' (by finiteness)).1 h3
  -- almost every path converges uniformly on `[0, T]`
  let Y (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop fun k ↦ X (φ k) t ω
  have hunif : ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun k t ↦ X (φ k) t ω) (fun t ↦ Y t ω) atTop (Set.Icc 0 T) := by
    filter_upwards [ae_eventually_lt_two_inv_pow hS] with ω hω
    have h1 : TendstoUniformlyOn (fun n t ↦ ∑ k ∈ Finset.range n, D k t ω)
        (fun t ↦ ∑' k, D k t ω) atTop (Set.Icc 0 T) :=
      tendstoUniformlyOn_tsum_nat_eventually (u := fun k ↦ (2⁻¹ : ℝ) ^ k)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)) <| by
          filter_upwards [hω] with k hk t ht
          have h3 := (le_iSup (fun i : Set.Iic T ↦ ‖D k i ω‖ₑ) ⟨t, ht.2⟩).trans hk.le
          simpa [toReal_eNorm] using ENNReal.toReal_mono (by finiteness) h3
    have h2 : TendstoUniformlyOn (fun k t ↦ X (φ k) t ω)
        (fun t ↦ X (φ 0) t ω + ∑' k, D k t ω) atTop (Set.Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
      refine fun ε hε ↦ (h1 ε hε).mono fun n hn t ht ↦ ?_
      have h3 : ∑ k ∈ Finset.range n, D k t ω = X (φ n) t ω - X (φ 0) t ω :=
        Finset.sum_range_sub (fun k ↦ X (φ k) t ω) n
      replace hn := hn t ht
      rw [h3, dist_eq_norm] at hn
      rw [dist_eq_norm]
      convert hn using 2
      ring
    exact h2.congr_right fun t ht ↦ (h2.tendsto_at ht).limUnder_eq.symm
  -- the limit is set to `0` on a null set
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hunif)
  have hgood {ω : Ω} (hω : ω ∉ A) := not_not.1 fun h ↦ hω (hA h)
  let N (t : ℝ≥0) : Ω → ℝ := Aᶜ.indicator (Y (min t T))
  have hNa : StronglyAdapted 𝓕 N := fun t ↦ by
    have h1 : StronglyMeasurable[𝓕 (min t T)] (Y (min t T)) :=
      letI : MeasurableSpace Ω := 𝓕 (min t T)
      StronglyMeasurable.limUnder fun k ↦ (hX (φ k)).stronglyAdapted (min t T)
    exact (h1.mono (𝓕.mono (min_le_left _ _))).indicator
      (ItoLocalMartingale.measurableSet_of_nullsAlg_le h0 zero_le hAm.compl (by rwa [compl_compl]))
  have hNc (ω : Ω) : Continuous fun t ↦ N t ω := by
    by_cases hω : ω ∈ A
    · simpa only [N, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω)] using continuous_const
    · simp only [N, Set.indicator_of_mem (Set.mem_compl hω)]
      exact ((hgood hω).continuousOn (.of_forall fun k ↦ (hc _ ω).continuousOn)).comp_continuous
        (continuous_id.min continuous_const) fun t ↦ ⟨zero_le, min_le_right _ _⟩
  have hNM (t : ℝ≥0) (ht : t ≤ T) : N t =ᵐ[P] M t := by
    have h1 : Tendsto (fun k ↦ eLpNorm (X (φ k) t - M t) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hlim.comp hφ.tendsto_atTop) (fun _ ↦ zero_le) fun k ↦
          (eLpNorm_congr_ae (((hX (φ k)).sub hM).condExp_ae_eq ht)).symm.trans_le
            (eLpNorm_condExp_le_eLpNorm _ le_rfl)
    refine tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_ae (fun k : ℕ ↦ hXm (φ k) t) ?_)
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω h2
    simp only [N, min_eq_left ht, Set.indicator_of_mem (Set.mem_compl h2)]
    exact (hgood h2).tendsto_at ⟨zero_le, ht⟩
  refine ⟨N, (martingale_condExp (M T) 𝓕 P).congr hNa fun t ↦ ?_, hNc, hNM, fun t ω ↦ ?_,
    fun ω h ↦ ?_, φ, hφ, ?_⟩
  rotate_left
  · simp only [N, Set.indicator_apply, min_assoc, min_self]
  · have hY : Y 0 ω = 0 := by
      simp only [Y, h]
      exact tendsto_const_nhds.limUnder_eq
    simp only [N, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)]
    exact Set.indicator_apply_eq_zero.2 fun _ ↦ hY
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω h2
    exact (hgood h2).congr_right fun t ht ↦ by
      simp only [N, min_eq_left ht.2, Set.indicator_of_mem (Set.mem_compl h2)]
  rcases le_total t T with ht | ht
  · exact (hM.condExp_ae_eq ht).trans (hNM t ht).symm
  · rw [condExp_of_stronglyMeasurable (𝓕.le t) ((hM.stronglyAdapted T).mono (𝓕.mono ht))
      (hM.integrable T), show N t = N T by simp only [N, min_eq_right ht, min_self]]
    exact (hNM T le_rfl).symm

/-- **Limits of continuous martingales in mean.** If the values `Xₙ_T` of martingales with
continuous paths converge in `L¹` to the value `M_T` of a martingale, then `M` has a version on
`[0, T]` that is a martingale with continuous paths. The filtration contains the null sets, and
nothing is asked of the paths of `M`. -/
theorem exists_continuous_martingale_of_tendsto_eLpNorm [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (h0 : ItoLocalMartingale.nullsAlg mΩ P ≤ 𝓕 0) (hX : ∀ n, Martingale (X n) 𝓕 P)
    (hc : ∀ n ω, Continuous fun t ↦ X n t ω) (hM : Martingale M 𝓕 P)
    (hlim : Tendsto (fun n ↦ eLpNorm (X n T - M T) 1 P) atTop (𝓝 0)) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      ∀ t ≤ T, N t =ᵐ[P] M t := by
  obtain ⟨N, hN, hNc, hNM, -⟩ := exists_continuous_limit h0 hX hc hM hlim
  exact ⟨N, hN, hNc, hNM⟩

/-- **Square-integrable continuous martingales are complete.** Let the filtration contain the
measurable `P`-null sets. Martingales with continuous paths, constant after `T`, whose terminal
values are Cauchy in mean square with modulus `β`, converge to a continuous martingale, uniformly in
time in mean square and, along a subsequence, uniformly almost surely. -/
theorem exists_martingale_limit [IsProbabilityMeasure P]
    (h0 : ItoLocalMartingale.nullsAlg mΩ P ≤ 𝓕 0)
    (hX : ∀ n, Martingale (X n) 𝓕 P) (hc : ∀ n ω, Continuous fun t ↦ X n t ω)
    (hT : ∀ n t ω, X n (min t T) ω = X n t ω) (hL2 : ∀ n, MemLp (X n T) 2 P)
    {β : ℕ → ℝ} (hβ0 : Tendsto β atTop (𝓝 0))
    (hβ : ∀ n m, n ≤ m → ∫ ω, (X n T ω - X m T ω) ^ 2 ∂P ≤ β n) :
    ∃ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P ∧ (∀ ω, Continuous fun t ↦ N t ω) ∧
      (∀ t ω, N (min t T) ω = N t ω) ∧ (∀ t, MemLp (N t) 2 P) ∧
      (∀ ω, (∀ n, X n 0 ω = 0) → N 0 ω = 0) ∧
      Tendsto (fun n ↦ ∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ X (φ n) t ω) (fun t ↦ N t ω) atTop := by
  -- the terminal values converge in `L²`
  let f : ℕ → Lp ℝ 2 P := fun n ↦ (hL2 n).toLp (X n T)
  have hdist (n m : ℕ) (hnm : n ≤ m) : dist (f n) (f m) ≤ √(β n) := by
    have h2 : MemLp (X n T - X m T) 2 P := (hL2 n).sub (hL2 m)
    change dist ((hL2 n).toLp (X n T)) ((hL2 m).toLp (X m T)) ≤ √(β n)
    rw [dist_eq_norm, ← MemLp.toLp_sub (hL2 n) (hL2 m), Lp.norm_toLp,
      h2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
    refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (by norm_num)
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
    exact hβ n m hnm
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' (fun n ↦ √(β n)) hdist (by simpa using hβ0.sqrt))
  -- the limit martingale is the continuous version of `E[Z | 𝓕 t]`
  let M : ℝ≥0 → Ω → ℝ := fun t ↦ P[(Z : Ω → ℝ) | 𝓕 t]
  have hM : Martingale M 𝓕 P := martingale_condExp (Z : Ω → ℝ) 𝓕 P
  have hZ2 : Tendsto (fun n ↦ eLpNorm (X n T - M T) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f Z).1 hZ) (fun _ ↦ zero_le) fun n ↦ ?_
    have h1 : P[(f n : Ω → ℝ) | 𝓕 T] =ᵐ[P] X n T :=
      (condExp_congr_ae (hL2 n).coeFn_toLp).trans (.of_eq (condExp_of_stronglyMeasurable (𝓕.le T)
        ((hX n).stronglyAdapted T) ((hX n).integrable T)))
    have h2 : X n T - M T =ᵐ[P] P[(f n : Ω → ℝ) - (Z : Ω → ℝ) | 𝓕 T] := by
      filter_upwards [condExp_sub ((Lp.memLp (f n)).integrable one_le_two)
        ((Lp.memLp Z).integrable one_le_two) (𝓕 T), h1] with ω h3 h4
      simp only [M, Pi.sub_apply, h3, h4]
    exact (eLpNorm_congr_ae h2).trans_le (eLpNorm_condExp_le_eLpNorm _ one_le_two)
  obtain ⟨N, hN, hNc, hNM, hNT, hN0, φ, hφ, hunif⟩ := exists_continuous_limit h0 hX hc hM
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ2 (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  -- Doob's inequality for the distance to the limit
  have hle (n : ℕ) : ∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P
      ≤ ENNReal.ofReal 4 * eLpNorm (X n T - M T) 2 P ^ 2 := by
    have hm : AEStronglyMeasurable (X n T - M T) P :=
      (((hX n).integrable T).sub (hM.integrable T)).1
    have hsq : eLpNorm (X n T - M T) 2 P ^ 2 = ∫⁻ ω, ‖(X n T - M T) ω‖ₑ ^ 2 ∂P := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hm
    have hNT2 : ∫⁻ ω, ‖X n T ω - N T ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖(X n T - M T) ω‖ₑ ^ 2 ∂P :=
      lintegral_congr_ae ((hNM T le_rfl).mono fun ω h ↦ by simp only [Pi.sub_apply, h])
    have hsup (ω : Ω) : ⨆ t, ‖X n t ω - N t ω‖ₑ = ⨆ t ≤ T, ‖X n t ω - N t ω‖ₑ := by
      refine le_antisymm (iSup_le fun t ↦ ?_)
        (iSup₂_le fun t _ ↦ le_iSup (fun t ↦ ‖X n t ω - N t ω‖ₑ) t)
      rw [← hT n t, ← hNT t]
      exact le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖X n t ω - N t ω‖ₑ) (min t T)
        (min_le_right _ _)
    have h := ((hX n).sub hN).lintegral_iSup_le_enorm_rpow_le T (fun ω _ ↦
      ((hc n ω).sub (hNc ω)).continuousWithinAt) one_lt_two
    have h4 : (2 / (2 - 1) : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    simp only [hsup]
    simp only [Pi.sub_apply, ENNReal.rpow_two, h4] at h
    rw [hsq, ← hNT2]
    exact h
  have hsup : Tendsto (fun n ↦ ∫⁻ ω, (⨆ t, ‖X n t ω - N t ω‖ₑ) ^ 2 ∂P) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ENNReal.ofReal 4 * eLpNorm (X n T - M T) 2 P ^ 2) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 4)
        (ENNReal.Tendsto.pow (n := 2) hZ2) (.inr ENNReal.ofReal_ne_top)
      rwa [zero_pow two_ne_zero, mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) hle
  have hN2 (t : ℝ≥0) : MemLp (N t) 2 P := by
    have hMt : MemLp (M (min t T)) 2 P := (Lp.memLp Z).condExp one_le_two
    have h : MemLp (N (min t T)) 2 P := hMt.ae_eq (hNM _ (min_le_right t T)).symm
    exact h.ae_eq (.of_forall fun ω ↦ hNT t ω)
  refine ⟨N, hN, hNc, hNT, hN2, hN0, hsup, φ, hφ, hunif.mono fun ω hω ↦ ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hω ε hε] with n hn t
  have h : dist (N (min t T) ω) (X (φ n) (min t T) ω) < ε := hn _ ⟨zero_le, min_le_right _ _⟩
  rwa [hNT, hT] at h

end MathFinLib
