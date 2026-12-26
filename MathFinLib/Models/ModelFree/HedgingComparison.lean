/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.ModelFree.SemimartingaleHedging
public import MathFinLib.Probability.Martingales.Immersion
public import MathFinLib.Probability.Martingales.CondExpCallJensen

/-!
# Stability of hedging errors under joint immersions

Two semimartingale models are put on one filtered space by immersions `p` and `q`. A simple
strategy of the second model is transferred to the first by conditioning its holdings on `p`, and
the loss is controlled by the distance of the initial values, of the martingale parts (through the
bracket of their difference) and of the finite variation parts.

## Main results

* `simpleShortfall_le_of_immersion`: the shortfall of the first model is at most that of the
  second, plus `16 (L + k)` times the cost of the coupling.

## References

* [J. Backhoff-Veraguas, D. Bartl, M. Beiglböck and M. Eder, *Adapted Wasserstein distances and
  stability in mathematical finance*][BackhoffBartlBeiglbockEder2020], Lemma 3.7 (transfer of a
  strategy by conditioning), Lemma 3.9 (estimate of the integrals) and Theorem 1.5.

## Tags

hedging, stability, adapted Wasserstein distance, immersion, MSC 91G20, MSC 60G44, MSC 49Q22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

/-- The holdings `w i` on the intervals of a grid of `[0, T]`, as a simple process. -/
private theorem exists_simpleProcess_grid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {t : ℕ → ℝ≥0} {T k : ℝ≥0} (ht : Monotone t) (htT : ∀ i, t i ≤ T)
    {N : ℕ} (w : ℕ → Ω → ℝ) (hw : ∀ i, StronglyMeasurable[𝓕 (t i)] (w i))
    (hwb : ∀ i ω, |w i ω| ≤ k) :
    ∃ U : SimpleProcess ℝ 𝓕, (∀ s ω, |U s ω| ≤ k) ∧ ∀ (Z : ℝ≥0 → Ω → ℝ) ω,
      simpleInt U Z T ω = ∑ i ∈ Finset.range N, w i ω * (Z (t (i + 1)) ω - Z (t i) ω) := by
  obtain ⟨U, hU, hUi⟩ := exists_stepProcess (𝓕 := 𝓕) t ht w
    (fun i ↦ (hw i).measurable) (fun i ↦ ⟨k, fun ω ↦ (Real.norm_eq_abs _).trans_le (hwb i ω)⟩) N
  refine ⟨U, fun s ω ↦ ?_, fun Z ω ↦ ?_⟩
  · rw [hU]
    by_cases hs : ∃ i ∈ Finset.range N, s ∈ Ioc (t i) (t (i + 1))
    · obtain ⟨i, hi, his⟩ := hs
      have hd (j : ℕ) (hji : j ≠ i) : s ∉ Ioc (t j) (t (j + 1)) := fun hjs ↦
        Set.disjoint_left.1 (ht.pairwise_disjoint_on_Ioc_succ hji)
          (by simpa only [Nat.succ_eq_succ, Order.succ_eq_add_one] using hjs)
          (by simpa only [Order.succ_eq_add_one] using his)
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ indicator_of_notMem (hd j hji) _,
        indicator_of_mem his]
      exact hwb i ω
    · rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (fun his ↦ hs ⟨i, hi, his⟩) _,
        abs_zero]
      exact k.coe_nonneg
  · rw [simpleInt, hUi]
    simp only [min_eq_left (htT _)]

variable {Ω₁ Ω₂ Ω : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω₁} {Q : Measure Ω₂} {π : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m₁} {𝓖 : Filtration ℝ≥0 m₂} {𝓗 : Filtration ℝ≥0 mΩ}
  {p : Ω → Ω₁} {q : Ω → Ω₂} {X M A C : ℝ≥0 → Ω₁ → ℝ} {Y N B : ℝ≥0 → Ω₂ → ℝ}
  {D : ℝ≥0 → Ω → ℝ} {c : Ω₁ → ℝ} {c' : Ω₂ → ℝ}

/-- **Hedging errors are stable under joint immersions.** If `p` and `q` immerse two
semimartingale models into one space and `c ∘ p - c' ∘ q ≤ L sup |X ∘ p - Y ∘ q|`, then the
shortfall of hedging `c` against `X` exceeds that of `c'` against `Y` by at most `16 (L + k)`
times the mean of `|X₀ - Y₀| + [M - N]_T^{1/2} + Var (A - B)`. -/
theorem simpleShortfall_le_of_immersion [IsProbabilityMeasure π] [𝓗.IsComplete π]
    (hp : IsImmersion p 𝓗 π 𝓕 P) (hq : IsImmersion q 𝓗 π 𝓖 Q)
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hC : IsLocalBracket 𝓕 P M C) (T : ℝ≥0)
    (hmom : ∫⁻ ω, ENNReal.ofReal (C T ω) ^ (1 / 2 : ℝ) + eVariationOn (A · ω) (Iic T) ∂P ≠ ∞)
    (hY : IsSemimartingaleDecomposition 𝓖 Q Y N B)
    (hD : IsLocalBracket 𝓗 π (fun t ω ↦ M t (p ω) - N t (q ω)) D)
    (hc : AEMeasurable c P) (hc' : AEMeasurable c' Q) (L : ℝ≥0)
    (hcc : ∀ᵐ ω ∂π, ENNReal.ofReal (c (p ω) - c' (q ω))
      ≤ L * runningSup (fun t ↦ X t (p ω) - Y t (q ω)) T)
    (m : ℝ) (k : ℝ≥0) :
    simpleShortfall 𝓕 P X c m k T ≤ simpleShortfall 𝓖 Q Y c' m k T
      + bdgConst 1 * (L + k) * ∫⁻ ω, (‖X 0 (p ω) - Y 0 (q ω)‖ₑ
          + ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ)
          + eVariationOn (fun t ↦ A t (p ω) - B t (q ω)) (Iic T)) ∂π := by
  have : IsProbabilityMeasure P := hp.measurePreserving.map_eq ▸
    (Measure.isProbabilityMeasure_map_iff hp.measurePreserving.measurable.aemeasurable).2
      inferInstance
  have : IsFiniteMeasure Q := hq.measurePreserving.map_eq ▸ inferInstance
  unfold simpleShortfall
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun V hV ↦ ?_
  obtain ⟨t, n, hg⟩ := exists_isGrid (endpoints V) T
  have htn : t n = T := hg.eq_of_le n le_rfl
  -- the holdings of `V` on the grid, and their projections on the first model
  set h : ℕ → Ω₂ → ℝ := fun i ↦ V (t (i + 1))
  have hh (i : ℕ) : StronglyMeasurable[𝓖 (t i)] (h i) :=
    stronglyMeasurable_simple_of_forall_endpoints V fun u hu ↦ hg.le_or_le u hu i
  have hhb (i : ℕ) (ω : Ω₂) : |h i ω| ≤ k := hV _ _
  have hhq (i : ℕ) : StronglyMeasurable[𝓗 (t i)] fun ω ↦ h i (q ω) :=
    (hh i).comp_measurable (hq.measurable _)
  choose g hgm hgb hge using fun i ↦
    hp.exists_condExp_comap_eq (t i) (hhq i) k.coe_nonneg fun ω ↦ hhb i (q ω)
  obtain ⟨G, hGk, hG⟩ := exists_simpleProcess_grid hg.mono hg.le (N := n) g hgm hgb
  refine iInf₂_le_of_le G hGk ?_
  have hVi (Z : ℝ≥0 → Ω₂ → ℝ) (ω : Ω₂) : simpleInt V Z T ω
      = ∑ i ∈ Finset.range n, h i ω * (Z (t (i + 1)) ω - Z (t i) ω) := by
    rw [← htn]
    exact hg.simpleInt_eq subset_rfl Z n ω
  -- the increments of `X` up to `T` are integrable
  have hMm (s : ℝ≥0) : Measurable (M s) := ((hX.adapted s).mono (𝓕.le s)).measurable
  have hAm (s : ℝ≥0) : Measurable (A s) :=
    ((hX.finiteVariation.adapted s).mono (𝓕.le s)).measurable
  have hsupm : Measurable fun ω ↦ runningSup (fun s ↦ M s ω) T :=
    measurable_runningSup (fun s ↦ (hMm s).stronglyMeasurable) hX.continuous
      (measurable_const (a := T)) measurable_id
  have hCm : Measurable fun ω ↦ ENNReal.ofReal (C T ω) ^ (1 / 2 : ℝ) :=
    (((hC.adapted T).mono (𝓕.le T)).measurable.ennreal_ofReal).pow_const _
  have hsup : ∫⁻ ω, runningSup (fun s ↦ M s ω) T ∂P ≠ ∞ := by
    have h1 := hC.lintegral_runningSup_rpow_le hX.localMartingale hX.adapted hX.continuous
      hX.zero one_pos T
    simp only [ENNReal.rpow_one] at h1
    rw [lintegral_add_left hCm, ENNReal.add_ne_top] at hmom
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hmom.1) h1
  have hsupi : Integrable (fun ω ↦ (runningSup (fun s ↦ M s ω) T).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hsupm.aemeasurable hsup
  have hMi (s : ℝ≥0) (hs : s ≤ T) : Integrable (M s) P := by
    refine hsupi.mono' (hMm s).aestronglyMeasurable
      ((ae_lt_top hsupm hsup).mono fun ω h ↦ ?_)
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono h.ne (enorm_le_runningSup (fun s ↦ M s ω) hs)
  have hAv (Z : ℝ≥0 → ℝ) (h0 : Z 0 = 0) (s : ℝ≥0) (hs : s ≤ T) :
      ‖Z s‖ₑ ≤ eVariationOn Z (Iic T) := by
    have := eVariationOn.edist_le Z (show s ∈ Iic T from hs) (mem_Iic.2 (zero_le : (0 : ℝ≥0) ≤ T))
    rwa [h0, edist_zero_right] at this
  have hVA : Measurable fun ω ↦ eVariationOn (A · ω) (Iic T) := by
    have e : (fun ω ↦ eVariationOn (A · ω) (Iic T))
        = fun ω ↦ ENNReal.ofReal (variationProcess A 0 T ω) := by
      funext ω
      have h : Icc 0 T = Iic T := by
        ext
        simp
      rw [variationProcess_eq_toReal_eVariationOn_Icc A zero_le, h, ENNReal.ofReal_toReal]
      have := hX.finiteVariation.boundedVariation ω 0 T (mem_univ _) (mem_univ _)
      rwa [univ_inter, h] at this
    rw [e]
    exact ((hX.finiteVariation.variation.adapted T).mono (𝓕.le T)).measurable.ennreal_ofReal
  have hVAfin : ∫⁻ ω, eVariationOn (A · ω) (Iic T) ∂P ≠ ∞ := by
    rw [lintegral_add_left hCm, ENNReal.add_ne_top] at hmom
    exact hmom.2
  have hAi (s : ℝ≥0) (hs : s ≤ T) : Integrable (A s) P := by
    refine (integrable_toReal_of_lintegral_ne_top hVA.aemeasurable hVAfin).mono'
      (hAm s).aestronglyMeasurable ((ae_lt_top hVA hVAfin).mono fun ω h ↦ ?_)
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono h.ne
      (hAv (A · ω) (hX.finiteVariation.zero ω) s hs)
  set ΔX : ℕ → Ω₁ → ℝ := fun i ω ↦ X (t (i + 1)) ω - X (t i) ω
  have hΔe (i : ℕ) : ΔX i = fun ω ↦ (M (t (i + 1)) ω - M (t i) ω)
      + (A (t (i + 1)) ω - A (t i) ω) := by
    funext ω
    simp only [ΔX, hX.eq_add (t (i + 1)), hX.eq_add (t i)]
    ring
  have hΔm (i : ℕ) : Measurable (ΔX i) :=
    hΔe i ▸ ((hMm _).sub (hMm _)).add ((hAm _).sub (hAm _))
  have hΔi (i : ℕ) : Integrable (ΔX i) P :=
    hΔe i ▸ ((hMi _ (hg.le _)).sub (hMi _ (hg.le _))).add
      ((hAi _ (hg.le _)).sub (hAi _ (hg.le _)))
  -- the gain of `G` is the conditional gain of `V`
  set H : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, h i (q ω) * ΔX i (p ω) with hH
  have hm : m₁.comap p ≤ mΩ := hp.measurePreserving.measurable.comap_le
  have hhm (i : ℕ) : AEStronglyMeasurable (fun ω ↦ h i (q ω)) π :=
    ((hhq i).mono (𝓗.le _)).aestronglyMeasurable
  have hhi (i : ℕ) : Integrable (fun ω ↦ h i (q ω)) π :=
    .of_bound (hhm i) k (ae_of_all π fun ω ↦ (Real.norm_eq_abs _).trans_le (hhb i (q ω)))
  have hterm (i : ℕ) : Integrable (fun ω ↦ h i (q ω) * ΔX i (p ω)) π :=
    (hp.measurePreserving.integrable_comp_of_integrable (hΔi i)).bdd_mul (hhm i)
      (c := (k : ℝ))
      (ae_of_all π fun ω ↦ (Real.norm_eq_abs _).trans_le (hhb i (q ω)))
  have hHi : Integrable H π := integrable_finsetSum _ fun i _ ↦ hterm i
  have hGH : (fun ω ↦ simpleInt G X T (p ω)) =ᵐ[π] π[H | m₁.comap p] := by
    have h1 : H = ∑ i ∈ Finset.range n, fun ω ↦ h i (q ω) * ΔX i (p ω) := by
      funext ω
      rw [Finset.sum_apply]
    have h2 (i : ℕ) : π[fun ω ↦ h i (q ω) * ΔX i (p ω) | m₁.comap p]
        =ᵐ[π] fun ω ↦ g i (p ω) * ΔX i (p ω) := by
      refine (condExp_mul_of_stronglyMeasurable_right
        (((hΔm i).comp (comap_measurable p)).stronglyMeasurable) (hterm i) (hhi i)).trans ?_
      filter_upwards [hge i] with ω h
      rw [Pi.mul_apply, h]
      rfl
    rw [h1]
    filter_upwards [condExp_finsetSum (μ := π) (s := Finset.range n) (fun i _ ↦ hterm i)
      (m₁.comap p), ae_all_iff.2 h2] with ω h3 h4
    rw [h3, Finset.sum_apply, hG]
    exact Finset.sum_congr rfl fun i _ ↦ (h4 i).symm
  -- the difference of the two models
  set Z : ℝ≥0 → Ω → ℝ := fun s ω ↦ X s (p ω) - Y s (q ω)
  set MZ : ℝ≥0 → Ω → ℝ := fun s ω ↦ M s (p ω) - N s (q ω)
  set AZ : ℝ≥0 → Ω → ℝ := fun s ω ↦ A s (p ω) - B s (q ω)
  have hXp := hp.isSemimartingaleDecomposition hX
  have hYq := hq.isSemimartingaleDecomposition hY
  have hAZ : IsFiniteVariationProcess 𝓗 AZ :=
    { adapted := hXp.finiteVariation.adapted.sub hYq.finiteVariation.adapted
      continuous := fun ω ↦ (hXp.finiteVariation.continuous ω).sub
        (hYq.finiteVariation.continuous ω)
      zero := fun ω ↦ by simp [AZ, hX.finiteVariation.zero, hY.finiteVariation.zero]
      boundedVariation := fun ω ↦ locallyBoundedVariationOn_sub
        (hXp.finiteVariation.boundedVariation ω) (hYq.finiteVariation.boundedVariation ω) }
  have hZ : IsSemimartingaleDecomposition 𝓗 π Z MZ AZ :=
    ⟨isLocalMartingale_sub hXp.localMartingale hYq.localMartingale,
      hXp.adapted.sub hYq.adapted, fun ω ↦ (hXp.continuous ω).sub (hYq.continuous ω),
      fun ω ↦ by simp [MZ, hX.zero, hY.zero], hAZ, fun s ω ↦ by
        simp only [Z, MZ, AZ, hX.eq_add s, hY.eq_add s]
        ring⟩
  obtain ⟨W, hWk, hW⟩ := exists_simpleProcess_grid hg.mono hg.le (N := n) (fun i ω ↦ h i (q ω)) hhq
    fun i ω ↦ hhb i (q ω)
  have hint := IsSemimartingaleIntegral.of_simple hZ W
  have hHW (ω : Ω) : H ω = simpleInt V Y T (q ω) + simpleInt W Z T ω := by
    rw [hVi, hW, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [ΔX, Z]
      ring
  set I : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ) ∂π with hI
  set J : ℝ≥0∞ := ∫⁻ ω, eVariationOn (AZ · ω) (Iic T) ∂π with hJ
  set K : ℝ≥0∞ := ∫⁻ ω, ‖Z 0 ω‖ₑ ∂π
  have hDm : Measurable fun ω ↦ ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ) :=
    (((hD.adapted T).mono (𝓗.le T)).measurable.ennreal_ofReal).pow_const _
  have hvar (ω : Ω) : ENNReal.ofReal (variationProcess AZ 0 T ω)
      = eVariationOn (AZ · ω) (Iic T) := by
    have h : Icc 0 T = Iic T := by
      ext
      simp
    rw [variationProcess_eq_toReal_eVariationOn_Icc AZ zero_le, h, ENNReal.ofReal_toReal]
    have := hAZ.boundedVariation ω 0 T (mem_univ _) (mem_univ _)
    rwa [univ_inter, h] at this
  have hVm : Measurable fun ω ↦ eVariationOn (AZ · ω) (Iic T) := by
    simp only [← hvar]
    exact ((hAZ.variation.adapted T).mono (𝓗.le T)).measurable.ennreal_ofReal
  -- the gain against the difference
  have hgain : ∫⁻ ω, ‖simpleInt W Z T ω‖ₑ ∂π ≤ bdgConst 1 * k * I + k * J := by
    have hk (s : ℝ≥0) (ω : Ω) : ‖W s ω‖ₑ ≤ k := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hWk s ω)
    refine (hint.lintegral_enorm_le hZ hD T).trans (add_le_add ?_ ?_)
    · rw [mul_assoc, hI, ← lintegral_const_mul _ hDm]
      refine mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _
      have h1 : ∫⁻ s, ‖W s ω‖ₑ ^ 2 ∂hD.pathMeasure T ω
          ≤ (k : ℝ≥0∞) ^ 2 * ENNReal.ofReal (D T ω) := by
        refine (lintegral_mono fun s ↦ pow_le_pow_left' (hk s ω) 2).trans_eq ?_
        rw [lintegral_const, IsCadlagIncreasing.pathMeasure_univ]
      refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num
    · rw [hJ, ← lintegral_const_mul _ hVm]
      refine lintegral_mono fun ω ↦ (lintegral_mono fun s ↦ hk s ω).trans_eq ?_
      rw [lintegral_const, IsCadlagIncreasing.pathMeasure_univ, hvar]
  -- the difference of the claims
  have hclaim : ∫⁻ ω, ENNReal.ofReal (c (p ω) - c' (q ω)) ∂π
      ≤ L * (K + bdgConst 1 * I + J) := by
    have hMZm (s : ℝ≥0) : Measurable (MZ s) := ((hZ.adapted s).mono (𝓗.le s)).measurable
    have hSm : Measurable fun ω ↦ runningSup (fun s ↦ MZ s ω) T :=
      measurable_runningSup (fun s ↦ (hMZm s).stronglyMeasurable) hZ.continuous
      (measurable_const (a := T)) measurable_id
    have h1 := hD.lintegral_runningSup_rpow_le hZ.localMartingale hZ.adapted hZ.continuous
      hZ.zero one_pos T
    simp only [ENNReal.rpow_one] at h1
    have h2 (ω : Ω) : runningSup (fun s ↦ Z s ω) T
        ≤ ‖Z 0 ω‖ₑ + runningSup (fun s ↦ MZ s ω) T + eVariationOn (AZ · ω) (Iic T) := by
      refine runningSup_le fun s hs ↦ ?_
      rw [hZ.eq_add s ω]
      exact (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
        (add_le_add le_rfl (enorm_le_runningSup (fun s ↦ MZ s ω) hs)))
        (hAv (AZ · ω) (hAZ.zero ω) s hs))
    calc ∫⁻ ω, ENNReal.ofReal (c (p ω) - c' (q ω)) ∂π
        ≤ ∫⁻ ω, L * (‖Z 0 ω‖ₑ + runningSup (fun s ↦ MZ s ω) T
            + eVariationOn (AZ · ω) (Iic T)) ∂π :=
          lintegral_mono_ae (hcc.mono fun ω h ↦ h.trans (mul_le_mul_right (h2 ω) _))
      _ = L * (K + ∫⁻ ω, runningSup (fun s ↦ MZ s ω) T ∂π + J) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _ hVm,
            lintegral_add_right _ hSm]
      _ ≤ L * (K + bdgConst 1 * I + J) :=
          mul_le_mul_right (add_le_add (add_le_add le_rfl h1) le_rfl) _
  -- assembly
  set c₀ := hc.mk c
  have hcp : ∀ᵐ ω ∂π, c (p ω) = c₀ (p ω) :=
    hp.measurePreserving.quasiMeasurePreserving.ae hc.ae_eq_mk
  have hfirst : ∫⁻ ω, ENNReal.ofReal (c ω - m - simpleInt G X T ω) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (c₀ (p ω) - m - H ω) ∂π := by
    have hGm : Measurable (simpleInt G X T) := by
      rw [funext (hG X)]
      exact Finset.measurable_fun_sum _ fun i _ ↦
        ((hgm i).mono (𝓕.le _)).measurable.mul (hΔm i)
    have hf : AEMeasurable (fun ω ↦ ENNReal.ofReal (c ω - m - simpleInt G X T ω)) P :=
      ((hc.sub_const m).sub hGm.aemeasurable).ennreal_ofReal
    conv_lhs => rw [← hp.measurePreserving.map_eq]
    rw [lintegral_map' (hp.measurePreserving.map_eq.symm ▸ hf)
      hp.measurePreserving.measurable.aemeasurable]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (lintegral_ofReal_sub_condExp_le hm (a := fun ω ↦ c₀ (p ω) - m)
        ((hc.measurable_mk.comp (comap_measurable p)).sub_const m) hHi)
    filter_upwards [hcp, hGH] with ω h1 h2
    rw [h1, h2]
  have hsecond : ∫⁻ ω, ENNReal.ofReal (c₀ (p ω) - m - H ω) ∂π
      ≤ ∫⁻ ω, ENNReal.ofReal (c' ω - m - simpleInt V Y T ω) ∂Q
        + ∫⁻ ω, ENNReal.ofReal (c (p ω) - c' (q ω)) ∂π
        + ∫⁻ ω, ‖simpleInt W Z T ω‖ₑ ∂π := by
    have hVm' : Measurable (simpleInt V Y T) := by
      have hΔY (i : ℕ) : Measurable fun ω ↦ Y (t (i + 1)) ω - Y (t i) ω := by
        have e : (fun ω ↦ Y (t (i + 1)) ω - Y (t i) ω) = fun ω ↦
            (N (t (i + 1)) ω - N (t i) ω) + (B (t (i + 1)) ω - B (t i) ω) := by
          funext ω
          rw [hY.eq_add (t (i + 1)), hY.eq_add (t i)]
          ring
        have hN (s : ℝ≥0) : Measurable (N s) := ((hY.adapted s).mono (𝓖.le s)).measurable
        have hB (s : ℝ≥0) : Measurable (B s) :=
          ((hY.finiteVariation.adapted s).mono (𝓖.le s)).measurable
        rw [e]
        exact ((hN _).sub (hN _)).add ((hB _).sub (hB _))
      rw [funext (hVi Y)]
      exact Finset.measurable_fun_sum _ fun i _ ↦
        ((hh i).mono (𝓖.le _)).measurable.mul (hΔY i)
    have hf : AEMeasurable (fun ω ↦ ENNReal.ofReal (c' ω - m - simpleInt V Y T ω)) Q :=
      ((hc'.sub_const m).sub hVm'.aemeasurable).ennreal_ofReal
    have hWm : Measurable fun ω ↦ ‖simpleInt W Z T ω‖ₑ :=
      ((hint.adapted T).mono (𝓗.le T)).eNorm
    have e : ∫⁻ ω, ENNReal.ofReal (c' ω - m - simpleInt V Y T ω) ∂Q
        = ∫⁻ ω, ENNReal.ofReal (c' (q ω) - m - simpleInt V Y T (q ω)) ∂π := by
      conv_lhs => rw [← hq.measurePreserving.map_eq]
      exact lintegral_map' (hq.measurePreserving.map_eq.symm ▸ hf)
        hq.measurePreserving.measurable.aemeasurable
    have hcm : AEMeasurable (fun ω ↦ ENNReal.ofReal (c (p ω) - c' (q ω))) π :=
      ((hc.comp_quasiMeasurePreserving hp.measurePreserving.quasiMeasurePreserving).sub
        (hc'.comp_quasiMeasurePreserving hq.measurePreserving.quasiMeasurePreserving)
        ).ennreal_ofReal
    rw [e, ← lintegral_add_right' _ hcm, ← lintegral_add_right _ hWm]
    refine lintegral_mono_ae (hcp.mono fun ω h1 ↦ ?_)
    have h2 : c₀ (p ω) - m - H ω = (c' (q ω) - m - simpleInt V Y T (q ω))
        + (c (p ω) - c' (q ω)) + -simpleInt W Z T ω := by
      rw [← h1, hHW]
      ring
    rw [h2, ← eNorm_neg (simpleInt W Z T ω), ← ofReal_norm]
    exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le
      (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  refine hfirst.trans (hsecond.trans ?_)
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add hclaim hgain).trans ?_)
  have hKIJ : ∫⁻ ω, (‖X 0 (p ω) - Y 0 (q ω)‖ₑ + ENNReal.ofReal (D T ω) ^ (1 / 2 : ℝ)
      + eVariationOn (fun s ↦ A s (p ω) - B s (q ω)) (Iic T)) ∂π ≥ K + I + J := by
    rw [lintegral_add_right _ hVm, lintegral_add_right _ hDm]
  refine le_trans ?_ (mul_le_mul_right hKIJ _)
  have h16 : (1 : ℝ≥0∞) ≤ bdgConst 1 := by
    rw [bdgConst_one]
    norm_num
  have hb (x : ℝ≥0∞) : x ≤ bdgConst 1 * x := by
    simpa using mul_le_mul_left h16 x
  calc (L : ℝ≥0∞) * (K + bdgConst 1 * I + J) + (bdgConst 1 * k * I + k * J)
      ≤ L * (bdgConst 1 * K + bdgConst 1 * I + bdgConst 1 * J)
        + (bdgConst 1 * k * (K + I) + k * (bdgConst 1 * J)) :=
        add_le_add (mul_le_mul_right (add_le_add (add_le_add (hb K) le_rfl) (hb J)) _)
          (add_le_add (mul_le_mul_right le_add_self _) (mul_le_mul_right (hb J) _))
    _ = bdgConst 1 * (L + k) * (K + I + J) := by ring

end MathFinLib
