/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.IntegralMoments

/-!
# Hedging errors against a continuous semimartingale

A claim `c` is hedged with capital `m` against a continuous semimartingale `X = X₀ + M + A`, with
holdings bounded by `k`; the hedging error is the least mean shortfall at the horizon `T`. If
`E ([M]_T^{1/2} + |A|_T)` is finite, predictable strategies do no better than simple ones: a
predictable strategy is approximated by simple ones for the measure
`P(dω) (d[M] + |dA|) / (1 + [M]_T + |A|_T)`, and the gains then converge in mean.

## Main definitions

* `MathFinLib.simpleShortfall`: the least mean shortfall over simple strategies.
* `MathFinLib.semimartingaleHedgingError`: the least mean shortfall over predictable strategies.

## Main results

* `MathFinLib.semimartingaleHedgingError_eq_simpleShortfall`: simple strategies suffice.

## References

* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020]: used for Theorem 1.5;
  not in the source.
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], IV.2 and IV.4.

## Tags

hedging, semimartingale, simple strategy, density, Burkholder-Davis-Gundy, MSC 91G20, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X M A B Y N : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} {c : Ω → ℝ} {m : ℝ} {k T : ℝ≥0}

/-- The least mean shortfall `E (c - m - (V · X)_T)⁺` of a hedge of the claim `c` with capital `m`,
over the simple strategies `V` with `|V| ≤ k`. -/
noncomputable def simpleShortfall (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (c : Ω → ℝ) (m : ℝ) (k T : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (V : SimpleProcess ℝ 𝓕) (_ : ∀ t ω, |V t ω| ≤ k),
    ∫⁻ ω, ENNReal.ofReal (c ω - m - simpleInt V X T ω) ∂P

/-- The least mean shortfall `E (c - m - ∫_0^T H dX)⁺` of a hedge of the claim `c` with capital
`m`, over the predictable strategies `H` with `|H| ≤ k`. It is `⊤` if the price `X` has no
semimartingale decomposition, since then there is no gain `Y`. -/
noncomputable def semimartingaleHedgingError (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] [𝓕.IsComplete P] (X : ℝ≥0 → Ω → ℝ) (c : Ω → ℝ) (m : ℝ)
    (k T : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (H : ℝ≥0 × Ω → ℝ) (_ : StronglyMeasurable[𝓕.predictable] H) (_ : ∀ z, |H z| ≤ k)
    (Y : ℝ≥0 → Ω → ℝ) (_ : IsSemimartingaleIntegral 𝓕 P X H Y),
    ∫⁻ ω, ENNReal.ofReal (c ω - m - Y T ω) ∂P

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **Simple strategies suffice**: if `E ([M]_T^{1/2} + |A|_T)` is finite, predictable strategies
give the same hedging error as simple ones. -/
theorem semimartingaleHedgingError_eq_simpleShortfall
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hB : IsLocalBracket 𝓕 P M B)
    (hm : ∫⁻ ω, ENNReal.ofReal (B T ω) ^ (1 / 2 : ℝ) + eVariationOn (A · ω) (Iic T) ∂P ≠ ∞)
    (c : Ω → ℝ) (m : ℝ) (k : ℝ≥0) :
    semimartingaleHedgingError 𝓕 P X c m k T = simpleShortfall 𝓕 P X c m k T := by
  have hVar := hX.finiteVariation.variation
  have hBi := hB.toIsIncreasingProcess
  have hW := hBi.add hVar
  set μ : Ω → Measure ℝ≥0 := fun ω ↦ hB.pathMeasure T ω with hμ
  set ρ : Ω → Measure ℝ≥0 := fun ω ↦ hVar.pathMeasure T ω with hρ
  have hμρ (ω : Ω) : hW.pathMeasure T ω = μ ω + ρ ω := hBi.pathMeasure_add hVar.1 T ω
  have hVT (ω : Ω) : ENNReal.ofReal (variationProcess A 0 T ω) = eVariationOn (A · ω) (Iic T) := by
    have h : Icc 0 T = Iic T := by
      ext
      simp
    rw [variationProcess_eq_toReal_eVariationOn_Icc A zero_le, h, ENNReal.ofReal_toReal]
    have := hX.finiteVariation.boundedVariation ω 0 T (mem_univ _) (mem_univ _)
    rwa [univ_inter, h] at this
  have hBm : Measurable fun ω ↦ ENNReal.ofReal (B T ω) ^ (1 / 2 : ℝ) :=
    (((hB.adapted T).mono (𝓕.le T)).measurable.ennreal_ofReal).pow_const _
  have hVm : Measurable fun ω ↦ ENNReal.ofReal (variationProcess A 0 T ω) :=
    ((hVar.adapted T).mono (𝓕.le T)).measurable.ennreal_ofReal
  rw [lintegral_add_left hBm, ENNReal.add_ne_top] at hm
  simp only [← hVT] at hm
  refine le_antisymm (le_iInf₂ fun V hV ↦ ?_) (le_iInf₂ fun H hH ↦ le_iInf₂ fun hk Y ↦
    le_iInf fun hY ↦ ?_)
  · obtain ⟨C, hC⟩ := V.coe_bounded
    exact iInf₂_le_of_le _ V.isStronglyPredictable <| iInf₂_le_of_le (fun z ↦ hV z.1 z.2) _ <|
      iInf_le_of_le (IsSemimartingaleIntegral.of_simple hX V) le_rfl
  -- approximate `H` for the measure `P(dω) (d[M] + |dA|) / (1 + [M]_T + |A|_T)`
  let ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable :=
    hW.doleans T (P.withDensity fun ω ↦ (IsCadlagIncreasing.mass (B + variationProcess A 0) T ω)⁻¹)
  have hmass : Measurable fun ω ↦ (IsCadlagIncreasing.mass (B + variationProcess A 0) T ω)⁻¹ :=
    (hW.toIsCadlagIncreasing.measurable_mass T).inv
  have hν (f : ℝ≥0 × Ω → ℝ≥0∞) (hf : Measurable[𝓕.predictable] f) : ∫⁻ z, f z ∂ν
      = ∫⁻ ω, (IsCadlagIncreasing.mass (B + variationProcess A 0) T ω)⁻¹
          * ∫⁻ s, f (s, ω) ∂hW.pathMeasure T ω ∂P := by
    rw [hW.toIsCadlagIncreasing.lintegral_doleans T hf,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmass
        (.of_forall fun ω ↦ (ENNReal.inv_ne_top.2
          (IsCadlagIncreasing.mass_ne_zero T ω)).lt_top)]
    rfl
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have h := hν 1 (@measurable_const _ _ _ 𝓕.predictable 1)
    simp only [Pi.one_apply, lintegral_const, one_mul] at h
    rw [h]
    refine (lintegral_mono (g := fun _ ↦ 1) fun ω ↦ ?_).trans_lt (by simp)
    rw [IsCadlagIncreasing.pathMeasure_univ, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  choose V hVk hV using fun n : ℕ ↦ exists_simpleProcess_lintegral_sub_le ν hH hk
    (ε := 2⁻¹ ^ n) (ENNReal.pow_pos (by simp) n)
  set K : ℕ → ℝ≥0 × Ω → ℝ := fun n ↦ H + (-1 : ℝ) • Function.uncurry ⇑(V n) with hK
  have hKe (n : ℕ) (z : ℝ≥0 × Ω) : ‖K n z‖ₑ = ‖V n z.1 z.2 - H z‖ₑ := by
    rw [← eNorm_neg (V n z.1 z.2 - H z)]
    simp [hK, Function.uncurry, sub_eq_add_neg, add_comm]
  have hKk (n : ℕ) (z : ℝ≥0 × Ω) : ‖K n z‖ₑ ≤ 2 * k := by
    rw [hKe]
    refine eNorm_sub_le.trans ?_
    rw [two_mul]
    have h (x : ℝ) (hx : |x| ≤ k) : ‖x‖ₑ ≤ k := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hx
    exact add_le_add (h _ (hVk n _ _)) (h _ (hk z))
  have hKm (n : ℕ) : Measurable[𝓕.predictable] fun z ↦ ‖K n z‖ₑ := by
    simp only [hKe]
    exact measurable_enorm_simpleProcess_sub (V n) hH
  have hKm' (n : ℕ) : Measurable fun z ↦ ‖K n z‖ₑ :=
    (hKm n).mono 𝓕.predictable_le_prod le_rfl
  -- along almost every path the errors are summable
  set g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∫⁻ s, ‖K n (s, ω)‖ₑ ∂hW.pathMeasure T ω with hg
  have hgm (n : ℕ) : Measurable (g n) :=
    hW.toIsCadlagIncreasing.measurable_lintegral_pathMeasure T (hKm' n)
  have hg0 : ∀ᵐ ω ∂P, Tendsto (fun n ↦ g n ω) atTop (𝓝 0) := by
    set h : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      (IsCadlagIncreasing.mass (B + variationProcess A 0) T ω)⁻¹ * g n ω with hh
    have hhm (n : ℕ) : Measurable (h n) := hmass.mul (hgm n)
    have hsum : ∫⁻ ω, ∑' n, h n ω ∂P ≠ ∞ := by
      rw [lintegral_tsum fun n ↦ (hhm n).aemeasurable]
      refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) ?_
        (tsum_le_tsum fun n ↦ ?_)
      · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.ofNat_ne_top
      · rw [← hν _ (hKm n)]
        simpa only [hKe] using hV n
    filter_upwards [ae_lt_top (Measurable.tsum hhm) hsum] with ω hω
    have h1 := ENNReal.Tendsto.const_mul
      (a := IsCadlagIncreasing.mass (B + variationProcess A 0) T ω)
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
      (.inr (IsCadlagIncreasing.mass_ne_top T ω))
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [hh, ← mul_assoc, ENNReal.mul_inv_cancel (IsCadlagIncreasing.mass_ne_zero T ω)
      (IsCadlagIncreasing.mass_ne_top T ω), one_mul]
  have hgμ (n : ℕ) (ω : Ω) : ∫⁻ s, ‖K n (s, ω)‖ₑ ∂μ ω ≤ g n ω := by
    simp only [hg, hμρ, lintegral_add_measure]
    exact le_self_add
  have hgρ (n : ℕ) (ω : Ω) : ∫⁻ s, ‖K n (s, ω)‖ₑ ∂ρ ω ≤ g n ω := by
    simp only [hg, hμρ, lintegral_add_measure]
    exact le_add_self
  have h2k : (2 * k : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top
  -- the martingale part
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ (∫⁻ s, ‖K n (s, ω)‖ₑ ^ 2 ∂μ ω) ^ (1 / 2 : ℝ) with hF
  have hF0 : Tendsto (fun n ↦ ∫⁻ ω, F n ω ∂P) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := P)]
    refine tendsto_lintegral_of_dominated_convergence
      (fun ω ↦ 2 * k * ENNReal.ofReal (B T ω) ^ (1 / 2 : ℝ))
      (fun n ↦ (hBi.toIsCadlagIncreasing.measurable_lintegral_pathMeasure T
        ((hKm' n).pow_const 2)).pow_const _) (fun n ↦ .of_forall fun ω ↦ ?_) ?_ ?_
    · have h : ∫⁻ s, ‖K n (s, ω)‖ₑ ^ 2 ∂μ ω ≤ (2 * k) ^ 2 * ENNReal.ofReal (B T ω) := by
        refine (lintegral_mono fun s ↦ pow_le_pow_left' (hKk n (s, ω)) 2).trans_eq ?_
        rw [lintegral_const, hμ, IsCadlagIncreasing.pathMeasure_univ]
      refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num
    · rw [lintegral_const_mul _ hBm]
      exact ENNReal.mul_ne_top h2k hm.1
    · filter_upwards [hg0] with ω hω
      have h : Tendsto (fun n ↦ ∫⁻ s, ‖K n (s, ω)‖ₑ ^ 2 ∂μ ω) atTop (𝓝 0) := by
        have h1 := ENNReal.Tendsto.const_mul (a := 2 * k) hω (.inr h2k)
        rw [mul_zero] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
          fun n ↦ ?_
        calc ∫⁻ s, ‖K n (s, ω)‖ₑ ^ 2 ∂μ ω ≤ ∫⁻ s, 2 * k * ‖K n (s, ω)‖ₑ ∂μ ω :=
              lintegral_mono fun s ↦ by
                rw [sq]
                exact mul_le_mul_left (hKk n (s, ω)) _
          _ = 2 * k * ∫⁻ s, ‖K n (s, ω)‖ₑ ∂μ ω := lintegral_const_mul' _ _ h2k
          _ ≤ 2 * k * g n ω := mul_le_mul_right (hgμ n ω) _
      have h1 := h.ennrpow_const (1 / 2 : ℝ)
      rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
  -- the finite-variation part
  have hG0 : Tendsto (fun n ↦ ∫⁻ ω, ∫⁻ s, ‖K n (s, ω)‖ₑ ∂ρ ω ∂P) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := P)]
    refine tendsto_lintegral_of_dominated_convergence
      (fun ω ↦ 2 * k * ENNReal.ofReal (variationProcess A 0 T ω))
      (fun n ↦ hVar.toIsCadlagIncreasing.measurable_lintegral_pathMeasure T (hKm' n))
      (fun n ↦ .of_forall fun ω ↦ ?_) ?_ ?_
    · refine (lintegral_mono fun s ↦ hKk n (s, ω)).trans_eq ?_
      rw [lintegral_const, hρ, IsCadlagIncreasing.pathMeasure_univ]
    · rw [lintegral_const_mul _ hVm]
      exact ENNReal.mul_ne_top h2k hm.2
    · filter_upwards [hg0] with ω hω
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ ↦ zero_le)
        fun n ↦ hgρ n ω
  have hlim := ((ENNReal.Tendsto.const_mul (a := bdgConst 1) hF0 (.inr ENNReal.coe_ne_top)).add
    hG0).const_add (∫⁻ ω, ENNReal.ofReal (c ω - m - Y T ω) ∂P)
  simp only [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n ↦ iInf₂_le_of_le (V n) (hVk n) ?_
  have hZ := hY.add_smul (a := -1) (IsSemimartingaleIntegral.of_simple hX (V n))
  have hZm : Measurable fun ω ↦ ‖(Y + (-1 : ℝ) • simpleInt (V n) X) T ω‖ₑ :=
    ((hZ.adapted T).mono (𝓕.le T)).eNorm
  refine le_trans ?_ (add_le_add le_rfl (hZ.lintegral_enorm_le hX hB T))
  rw [← lintegral_add_right _ hZm]
  refine lintegral_mono fun ω ↦ ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le.trans
    (add_le_add le_rfl (ofReal_norm _).le))
  have h := le_abs_self (Y T ω - simpleInt (V n) X T ω)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg,
    Real.norm_eq_abs]
  linarith

end MathFinLib
