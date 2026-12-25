/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.Claims
public import MathFinLib.Pricing.FTAP.Continuous.DelbaenSchachermayer
public import MathFinLib.Probability.Martingales.Semimartingale.EmeryContinuous
public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralClosed
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralRules

/-!
# The second fundamental theorem with stochastic integrals

A market with continuous deflated prices is complete when every bounded claim is replicated. The
second fundamental theorem of `Pricing/FTAP/Continuous/Claims` says so with limits of elementary
gains as replicating processes. Here these limits are stochastic integrals `∫ H dS` of one
predictable vector `H` against the vector of the prices, and `H` need not be locally bounded.

The limit is taken uniformly in time and in probability. Under a local pricing law the elementary
gains are continuous local martingales, and for these such convergence is already convergence in
the semimartingale topology of Émery. That topology does not change under an equivalent law, and
the space of the integrals against a fixed vector is closed in it.

The theorems ask for finitely many assets, deflated prices continuous on `[0, T]`, a probability as
the law of the market, and a filtration which is complete for it. The integral is the vector
integral `IsVectorIntegral`: its components `∫ Hⁱ dSⁱ` need not exist one by one.

## Main definitions

* `ProbabilityTheory.IsGainLimit`: a continuous adapted process from `0` which processes of a given
  space approximate uniformly in time in probability.
* `MathFinLib.Market.freeze`: a process on `[0, T]`, frozen at `T`.

## Main results

* `ProbabilityTheory.exists_isGainLimit_of_cauchy`: Cauchy sequences of gains have gain limits.
* `MathFinLib.Market.exists_isVectorIntegral_of_isGainLimit`: a limit of elementary gains is an
  integral against the prices.
* `MathFinLib.Market.covered_iff_exists_mem_admissibleGains`: a claim is covered exactly when an
  admissible gain dominates it.
* `MathFinLib.Market.boundedReplication_iff_exists_isVectorIntegral`: bounded replication is
  replication by a bounded integral.
* `MathFinLib.Market.existsUnique_trim_localPricingLaws_iff_exists_isVectorIntegral`: there are
  local pricing laws and they agree on an information set if and only if there is no free lunch with
  vanishing risk, in the sense of localized gains, and every bounded claim of that set is a constant
  plus a bounded integral.
* `MathFinLib.Market.existsUnique_pricingLaw_iff_exists_isVectorIntegral`: the same for pricing
  measures and the claims known at `T`.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. M. Harrison and S. R. Pliska, *A stochastic calculus model of continuous trading: Complete
  markets*][HarrisonPliska1983]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer],
  Chapter 9
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]

## Tags

second fundamental theorem of asset pricing, market completeness, replication, vector stochastic
integral, Émery topology, JEL G13, MSC 60G44, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Limits of gains -/

section
variable {Ω I : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
  [TopologicalSpace I] {𝓕 : Filtration I m} {P : Measure Ω} {G : Submodule ℝ (I → Ω → ℝ)}
  {X : I → Ω → ℝ} {Z : ℕ → I → Ω → ℝ}

/-- `X` is a **limit of the gains** in `G`: a continuous adapted process from `0` which processes of
`G` approximate uniformly in time in probability. -/
structure IsGainLimit (𝓕 : Filtration I m) (P : Measure Ω) (G : Submodule ℝ (I → Ω → ℝ))
    (X : I → Ω → ℝ) : Prop where
  /-- The limit is adapted. -/
  adapted : StronglyAdapted 𝓕 X
  /-- Every path is continuous. -/
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  /-- Every path starts at `0`. -/
  start : ∀ ω, X ⊥ ω = 0
  /-- Some process of `G` is within `ε` at all times, up to a probability of at most `ε`. -/
  approx : ∀ ε : ℝ, 0 < ε → ∃ Z ∈ G, P {ω | ∃ t, ε ≤ ‖Z t ω - X t ω‖} ≤ ENNReal.ofReal ε

private theorem exists_adapted_limit_of_ae_tendstoUniformly [𝓕.IsComplete P]
    (hg : IsStableProcessSpace 𝓕 G) (hz : ∀ n, Z n ∈ G)
    (h : ∀ᵐ ω ∂P, ∃ y, TendstoUniformly (fun n t ↦ Z n t ω) y atTop) :
    ∃ X, StronglyAdapted 𝓕 X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ (∀ ω, X ⊥ ω = 0) ∧
      ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ Z n t ω) (X · ω) atTop := by
  classical
  obtain ⟨Y, hYa, hY0, hY⟩ := hg.exists_adapted_limit hz
  set S : Set Ω := {ω | ∃ y, TendstoUniformly (fun n t ↦ Z n t ω) y atTop} with hS
  have hSm (t : I) : MeasurableSet[𝓕 t] S :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 h) t).of_compl
  have hYS (ω : Ω) (hω : ω ∈ S) : TendstoUniformly (fun n t ↦ Z n t ω) (Y · ω) atTop := by
    obtain ⟨y, hy⟩ := hω
    rwa [hY ω y hy]
  refine ⟨fun t ↦ S.piecewise (Y t) 0, fun t ↦ (hYa t).piecewise (hSm t) stronglyMeasurable_const,
    fun ω ↦ ?_, fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ S
    · simp only [piecewise_eq_of_mem S _ _ hω]
      exact (hYS ω hω).continuous (.of_forall fun n ↦ hg.continuous _ (hz n) ω)
    · simp only [piecewise_eq_of_notMem S _ _ hω]
      exact continuous_const
  · by_cases hω : ω ∈ S
    · simp only [piecewise_eq_of_mem S _ _ hω, hY0, Pi.zero_apply]
    · simp only [piecewise_eq_of_notMem S _ _ hω, Pi.zero_apply]
  · filter_upwards [h] with ω hω
    simpa only [piecewise_eq_of_mem S _ _ (show ω ∈ S from hω)] using hYS ω hω

omit [TopologicalSpace I] [ConditionallyCompleteLinearOrderBot I] in
/-- **A uniform limit along a subsequence is the limit in probability**: if a sequence is Cauchy
uniformly in the index in probability and a subsequence converges uniformly to `X` almost surely,
the whole sequence converges to `X` uniformly in probability. -/
theorem CauchyUniformInProbability.eventually_measure_le (h : CauchyUniformInProbability P Z)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hX : ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ Z (φ n) t ω) (X · ω) atTop) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, P {ω | ∃ t, ε ≤ ‖Z n t ω - X t ω‖} ≤ ENNReal.ofReal δ := by
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε) δ hδ
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hφ.eventually_ge_atTop N)
  filter_upwards [eventually_ge_atTop N] with n hn
  set E : ℕ → Set Ω := fun j ↦ ⋂ k ≥ j, {ω | ∃ t, ε / 2 ≤ ‖Z n t ω - Z (φ k) t ω‖} with hE
  have hEm : Monotone E := fun i j hij ↦
    fun ω hω ↦ mem_iInter₂.2 fun k hk ↦ mem_iInter₂.1 hω k (hij.trans hk)
  have hEb (j : ℕ) : P (E j) ≤ ENNReal.ofReal δ :=
    (measure_mono (iInter₂_subset (max j K) (le_max_left j K))).trans
      (hN n hn _ (hK _ (le_max_right j K))).le
  refine (measure_mono_ae (t := ⋃ j, E j) ?_).trans ?_
  · filter_upwards [hX] with ω hω ⟨t, ht⟩
    obtain ⟨j, hj⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hω (ε / 2) (half_pos hε))
    refine mem_iUnion.2 ⟨j, mem_iInter₂.2 fun k hk ↦ ⟨t, ?_⟩⟩
    have h1 := hj k hk t
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub (Z n t ω) (Z (φ k) t ω) (X t ω)
    rw [norm_sub_rev (Z (φ k) t ω)] at h2
    linarith
  · rw [hEm.measure_iUnion]
    exact iSup_le hEb

/-- **Cauchy sequences of gains have gain limits.** Let `G` be a stable space of gains and the
filtration complete. A sequence in `G` which is Cauchy uniformly in time in probability has a gain
limit, and a subsequence converges to it uniformly in time almost surely. -/
theorem exists_isGainLimit_of_cauchy [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hg : IsStableProcessSpace 𝓕 G) (hz : ∀ n, Z n ∈ G) (h : CauchyUniformInProbability P Z) :
    ∃ X, IsGainLimit 𝓕 P G X ∧ (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      P {ω | ∃ t, ε ≤ ‖Z n t ω - X t ω‖} ≤ ENNReal.ofReal δ) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ Z (φ n) t ω) (X · ω) atTop := by
  obtain ⟨φ, hφ, h1⟩ := h.subsequence
  obtain ⟨X, ha, hc, h0, hX⟩ := exists_adapted_limit_of_ae_tendstoUniformly hg (fun n ↦ hz (φ n)) h1
  have h2 (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :=
    h.eventually_measure_le hφ.tendsto_atTop hX hε hδ
  exact ⟨X, ⟨ha, hc, h0, fun ε hε ↦
    have ⟨n, hn⟩ := (h2 ε hε ε hε).exists
    ⟨Z n, hz n, hn⟩⟩, h2, φ, hφ, hX⟩

end

end ProbabilityTheory

namespace MathFinLib

namespace Market

variable {ι Ω : Type*} [Fintype ι] {m' m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0}
  {Q : Measure Ω}

/-- A process on `[0, T]`, frozen at `T`. -/
noncomputable def freeze (T : ℝ≥0) (X : Icc 0 T → Ω → ℝ) (t : ℝ≥0) : Ω → ℝ :=
  X ⟨min t T, zero_le, min_le_right t T⟩

/-- Freezing at `T` changes nothing on `[0, T]`. -/
theorem freeze_coe (X : Icc 0 T → Ω → ℝ) (t : Icc 0 T) : freeze T X t = X t :=
  congrArg X (Subtype.ext (min_eq_left t.2.2))

/-- A frozen process is constant after `T`. -/
theorem freeze_min (X : Icc 0 T → Ω → ℝ) (t : ℝ≥0) : freeze T X (min t T) = freeze T X t := by
  simp only [freeze, min_assoc, min_self]

/-- Freezing keeps continuous paths. -/
theorem continuous_freeze {X : Icc 0 T → Ω → ℝ} {ω : Ω} (hX : Continuous (X · ω)) :
    Continuous (freeze T X · ω) :=
  hX.comp (by fun_prop : Continuous fun t : ℝ≥0 ↦ (⟨min t T, zero_le, min_le_right t T⟩ : Icc 0 T))

omit [Fintype ι] in
/-- Freezing keeps a process adapted. -/
theorem stronglyAdapted_freeze {X : Icc 0 T → Ω → ℝ}
    (hX : StronglyAdapted (M.intervalFiltration T) X) : StronglyAdapted M.𝓕 (freeze T X) :=
  fun t ↦ (hX ⟨min t T, zero_le, min_le_right t T⟩).mono (M.𝓕.mono (min_le_left t T))

omit [Fintype ι] in
/-- A stopping time of the clock `[0, T]` is one of the clock `[0, ∞)`. -/
theorem isStoppingTime_map {σ : Ω → WithTop (Icc 0 T)}
    (hσ : IsStoppingTime (M.intervalFiltration T) σ) :
    IsStoppingTime M.𝓕 fun ω ↦ (σ ω).map Subtype.val := fun t ↦ by
  have e : {ω | (σ ω).map Subtype.val ≤ (t : WithTop ℝ≥0)} =
      {ω | σ ω ≤ ((⟨min t T, zero_le, min_le_right t T⟩ : Icc 0 T) : WithTop (Icc 0 T))} := by
    ext ω
    change (σ ω).map Subtype.val ≤ _ ↔ σ ω ≤ _
    induction σ ω using WithTop.recTopCoe with
    | top => simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top]
    | coe x =>
      rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe, ← Subtype.coe_le_coe]
      exact ⟨fun h ↦ le_min h x.2.2, fun h ↦ h.trans (min_le_left _ _)⟩
  rw [e]
  exact M.𝓕.mono (min_le_left t T) _ (hσ ⟨min t T, zero_le, min_le_right t T⟩)

private theorem coe_untopA_min_freeze (t : ℝ≥0) (c : WithTop (Icc 0 T)) :
    (((min ((⟨min t T, zero_le, min_le_right t T⟩ : Icc 0 T) : WithTop (Icc 0 T)) c).untopA :
      Icc 0 T) : ℝ≥0) = min (min (t : WithTop ℝ≥0) (c.map Subtype.val)).untopA T := by
  induction c using WithTop.recTopCoe with
  | top =>
    rw [WithTop.map_top, min_top_right, min_top_right]
    rfl
  | coe x =>
    rw [WithTop.map_coe, ← WithTop.coe_min, ← WithTop.coe_min, coe_untopA, min_right_comm]
    change ((min (⟨min t T, zero_le, min_le_right t T⟩ : Icc 0 T) x : Icc 0 T) : ℝ≥0) = _
    rcases le_total (⟨min t T, zero_le, min_le_right t T⟩ : Icc 0 T) x with h | h
    · rw [min_eq_left h, min_eq_left (show min t T ≤ x from h)]
    · rw [min_eq_right h, min_eq_right (show (x : ℝ≥0) ≤ min t T from h)]

/-- Freezing commutes with stopping. -/
theorem freeze_stoppedProcess (X : Icc 0 T → Ω → ℝ) (σ : Ω → WithTop (Icc 0 T)) :
    freeze T (stoppedProcess X σ) = stoppedProcess (freeze T X) fun ω ↦ (σ ω).map Subtype.val :=
  funext₂ fun t ω ↦ congrArg (X · ω) (Subtype.ext (coe_untopA_min_freeze t (σ ω)))

variable [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]
  (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))

omit [Fintype ι] [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P] in
/-- The elementary integral of one bounded position on `(a, b]`. -/
private theorem exists_simpleInt_eq (a b : ℝ≥0) (hab : a ≤ b) {W : Ω → ℝ} (hW : Measurable[M.𝓕 a] W)
    (hWb : ∃ C, ∀ ω, ‖W ω‖ ≤ C) : ∃ V : SimpleProcess ℝ M.𝓕, ∀ (Z : ℝ≥0 → Ω → ℝ) u ω,
      simpleInt V Z u ω = W ω * (Z (min b u) ω - Z (min a u) ω) := by
  have h1 (n : ℕ) : Measurable[M.𝓕 (if n = 0 then a else b)] (if n = 0 then W else 0) := by
    rcases eq_or_ne n 0 with rfl | h
    · simpa using hW
    · simp only [h, ite_false]
      exact measurable_const
  have h2 (n : ℕ) : ∃ C, ∀ ω, ‖(if n = 0 then W else 0) ω‖ ≤ C := by
    split_ifs
    exacts [hWb, ⟨0, by simp⟩]
  obtain ⟨V, -, hV⟩ := exists_stepProcess (𝓕 := M.𝓕) (fun n ↦ if n = 0 then a else b)
    (monotone_nat_of_le_succ fun n ↦ by split_ifs <;> simp_all) _ h1 h2 1
  exact ⟨V, fun Z u ω ↦ (hV Z u ω).trans (by simp)⟩

include hc in
/-- **Elementary gains are integrals** against the vector of prices. -/
theorem exists_isVectorIntegral_of_mem_continuousGains (hQ : (M.localPricingLaws T).Nonempty)
    {X : Icc 0 T → Ω → ℝ} (hX : X ∈ M.continuousGains T) :
    ∃ H, IsVectorIntegral M.𝓕 M.P (M.priceGain T) H (freeze T X) := by
  classical
  have hS := isIntegrator_priceGain_of_continuousOn hc hQ
  have hG : IsStableProcessSpace (M.intervalFiltration T) (M.continuousGains T) :=
    isStableProcessSpace_localizedGains (M.stronglyAdapted_interval T)
      fun i ω ↦ continuousOn_iff_continuous_domRestrict.1 (hc i ω)
  change SimpleGain _ _ X at hX
  induction hX with
  | zero => exact (isAdmissibleIntegral_zero hS T).exists_integrand
  | coord k =>
    obtain ⟨i, n⟩ := k
    set σ : Ω → WithTop (Icc 0 T) :=
      hittingAfter (fun (t : Icc 0 T) ω ↦ M.deflated i t ω) {x | (n : ℝ) ≤ ‖x‖} ⊥ with hσ
    have hσs : IsStoppingTime (M.intervalFiltration T) σ :=
      (M.stronglyAdapted_interval T i).isStoppingTime_hittingAfter_norm
        (fun ω ↦ continuousOn_iff_continuous_domRestrict.1 (hc i ω)) n ⊥
    have h1 := isVectorIntegral_single hS i
    simp only [M.priceGain_zero, sub_zero] at h1
    have h := h1.stoppedProcess (isStoppingTime_map hσs)
    have e : freeze T (exitFamily (fun i (t : Icc 0 T) ↦ M.deflated i t) (i, n) - fun _ ↦
        exitFamily (fun i (t : Icc 0 T) ↦ M.deflated i t) (i, n) ⊥) =
          stoppedProcess (M.priceGain T i) fun ω ↦ (σ ω).map Subtype.val := by
      funext t ω
      have h1 := coe_untopA_min_freeze t (σ ω)
      change {ω | ⊥ < σ ω}.indicator (M.deflated i ((min ((⟨min t T, zero_le, min_le_right t T⟩ :
          Icc 0 T) : WithTop (Icc 0 T)) (σ ω)).untopA : Icc 0 T)) ω -
        {ω | ⊥ < σ ω}.indicator (M.deflated i ((min ((⊥ : Icc 0 T) : WithTop (Icc 0 T))
          (σ ω)).untopA : Icc 0 T)) ω = M.deflated i (min (min (t : WithTop ℝ≥0)
            ((σ ω).map Subtype.val)).untopA T) ω - M.deflated i 0 ω
      rw [← h1]
      by_cases hω : ⊥ < σ ω
      · rw [indicator_of_mem (show ω ∈ {ω | ⊥ < σ ω} from hω),
          indicator_of_mem (show ω ∈ {ω | ⊥ < σ ω} from hω),
          min_eq_left (show ((⊥ : Icc 0 T) : WithTop (Icc 0 T)) ≤ σ ω from hω.le)]
        rfl
      · rw [indicator_of_notMem (show ω ∉ {ω | ⊥ < σ ω} from hω),
          indicator_of_notMem (show ω ∉ {ω | ⊥ < σ ω} from hω), not_bot_lt_iff.1 hω,
          min_eq_right bot_le]
        simp only [sub_zero]
        exact (sub_self _).symm
    exact ⟨_, (congrArg (IsVectorIntegral M.𝓕 M.P (M.priceGain T) _) e).mpr h⟩
  | add _ _ hx hy =>
    obtain ⟨H, hH⟩ := hx
    obtain ⟨K, hK⟩ := hy
    have h := hH.add_smul hK 1
    rw [one_smul, one_smul] at h
    exact ⟨_, h⟩
  | smul r _ hx =>
    obtain ⟨H, hH⟩ := hx
    exact hH.exists_smul r
  | @stop σ X _ hσ hx =>
    obtain ⟨H, hH⟩ := hx
    have e : freeze T (stoppedProcess X σ) = _ := freeze_stoppedProcess X σ
    exact ⟨_, (congrArg (IsVectorIntegral M.𝓕 M.P (M.priceGain T) _) e).mpr
      (hH.stoppedProcess (isStoppingTime_map hσ))⟩
  | @after s h X hX hm hb hx =>
    have hA : incrementsAfter X s h ∈ M.continuousGains T := .after hX hm hb
    obtain ⟨H, hH⟩ := hx
    obtain ⟨V, hV⟩ := exists_simpleInt_eq (M := M) (s : ℝ≥0) T s.2.2 hm hb
    have hF := hH.isIntegrator
    have e : freeze T (incrementsAfter X s h) = simpleInt V (freeze T X) := by
      funext t ω
      rw [hV, min_comm T t, freeze_min]
      refine congrArg (fun x : ℝ ↦ h ω * (freeze T X t ω - x)) (congrArg (X · ω) (Subtype.ext ?_))
      rcases le_total (⟨min t T, zero_le, min_le_right t T⟩ : Icc 0 T) s with h1 | h1
      · rw [min_eq_left h1]
        change min t T = min (min (s : ℝ≥0) t) T
        rw [min_assoc, min_eq_right (show min t T ≤ s from h1)]
      · rw [min_eq_right h1]
        change (s : ℝ≥0) = min (min (s : ℝ≥0) t) T
        rw [min_assoc, min_eq_left (show (s : ℝ≥0) ≤ min t T from h1)]
    refine ⟨_, (hH.mul_left V.isStronglyPredictable (isLocallyBounded_simpleProcess V)).congr_ae
      (stronglyAdapted_freeze (hG.adapted _ hA))
      (fun ω ↦ (continuous_freeze (hG.continuous _ hA ω)).isCadlag) ?_⟩
    · filter_upwards [hF.isIntegralOperator_stochInt.simple V] with ω h1 t
      exact (h1 t).trans (congrFun₂ e t ω).symm

omit [Fintype ι] [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P] in
include hc in
/-- An elementary gain, frozen at `T`, is a local martingale under every local pricing law. -/
theorem isLocalMartingale_freeze (hQ : Q ∈ M.localPricingLaws T) {X : Icc 0 T → Ω → ℝ}
    (hX : X ∈ M.continuousGains T) : IsLocalMartingale (freeze T X) M.𝓕 Q := by
  have := hQ.1.isProb
  have hG : IsStableProcessSpace (M.intervalFiltration T) (M.continuousGains T) :=
    isStableProcessSpace_localizedGains (M.stronglyAdapted_interval T)
      fun i ω ↦ continuousOn_iff_continuous_domRestrict.1 (hc i ω)
  have hc' (i : ι) (ω : Ω) := continuousOn_iff_continuous_domRestrict.1 (hc i ω)
  have h1 := (isLocalMartingale_iff_martingale_exitFamily (M.stronglyAdapted_interval T) hc').1 hQ.2
  have h2 : Martingale X (M.intervalFiltration T) Q := SimpleGain.martingale h1
    (exitFamily_properties (M.stronglyAdapted_interval T) hc').2.1 hX
  rw [← (funext (freeze_coe X) : (fun t : Icc 0 T ↦ freeze T X t) = X)] at h2
  have h3 := martingale_interval_iff.1 h2
  simp only [freeze_min] at h3
  exact Martingale.IsLocalMartingale h3 fun ω ↦ (continuous_freeze (hG.continuous _ hX ω)).isCadlag

include hc in
/-- **The limits of the elementary gains are stochastic integrals** against the vector of prices:
if there is a local pricing law, a limit of elementary gains on `[0, T]`, frozen at `T`, is
`∫ H dS` for some predictable `H`. -/
theorem exists_isVectorIntegral_of_isGainLimit
    (hQ : Q ∈ M.localPricingLaws T) {X : Icc 0 T → Ω → ℝ}
    (hX : IsGainLimit (M.intervalFiltration T) M.P (M.continuousGains T) X) :
    ∃ H, IsVectorIntegral M.𝓕 M.P (M.priceGain T) H (freeze T X) := by
  have := hQ.1.isProb
  have := isComplete_of_mem_localPricingLaws hQ
  have hG : IsStableProcessSpace (M.intervalFiltration T) (M.continuousGains T) :=
    isStableProcessSpace_localizedGains (M.stronglyAdapted_interval T)
      fun i ω ↦ continuousOn_iff_continuous_domRestrict.1 (hc i ω)
  choose Z hZ hZX using fun n : ℕ ↦ hX.approx (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have h1 : TendstoUcp M.P (fun n ↦ freeze T (Z n)) atTop (freeze T X) := by
    refine tendstoUcp_iff_forall_exists_le.2 fun S ε hε ↦ ?_
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hε)] with n hn
    refine (measure_mono fun ω hω ↦ ?_).trans (hZX n)
    obtain ⟨t, -, ht⟩ := hω
    exact ⟨_, hn.trans ht⟩
  have h2 := (tendstoEmery_of_tendstoUcp_of_continuous
    (fun n ↦ isLocalMartingale_freeze hc hQ (hZ n))
    (fun n ↦ stronglyAdapted_freeze (hG.adapted _ (hZ n)))
    (fun n ω ↦ continuous_freeze (hG.continuous _ (hZ n) ω))
    (h1.of_absolutelyContinuous hQ.1.ac)).of_absolutelyContinuous hQ.1.ac'
  exact exists_isVectorIntegral_of_tendstoEmery
    (fun n ↦ exists_isVectorIntegral_of_mem_continuousGains hc ⟨Q, hQ⟩ (hZ n)) h2
    (stronglyAdapted_freeze hX.adapted) fun ω ↦ (continuous_freeze (hX.continuous ω)).isCadlag

/-- **An integral against continuous prices is a local martingale** under every local pricing law.
The integral is taken under the law of the market, and no bound from below is asked. -/
theorem isLocalMartingale_of_isVectorIntegral
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : Q ∈ M.localPricingLaws T) {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y) : IsLocalMartingale Y M.𝓕 Q := by
  have := hQ.1.isProb
  have := isComplete_of_mem_localPricingLaws hQ
  have hc' (i : ι) (ω : Ω) := continuous_deflated_min hc i ω
  exact ((isVectorIntegral_iff_of_absolutelyContinuous hQ.1.ac hQ.1.ac').2
    hY).isLocalMartingale_of_ae_continuous
    (fun i ↦ isSigmaMartingale_of_isLocalMartingale
      (isLocalMartingale_gain_of_mem_localPricingLaws hQ i fun ω ↦ (hc' i ω).isCadlag)
      (M.stronglyAdapted_priceGain T i) fun ω ↦ (continuous_priceGain (hc' i ω)).isCadlag)
    fun i ↦ .of_forall fun ω ↦ continuous_priceGain (hc' i ω)

/-- **A bounded integral against the prices is a martingale** from `0` under every local pricing
law. -/
theorem martingale_of_isVectorIntegral_of_bounded
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : Q ∈ M.localPricingLaws T) {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y) {c : ℝ}
    (hb : ∀ᵐ ω ∂M.P, ∀ t, |Y t ω| ≤ c) : Martingale Y M.𝓕 Q ∧ Y 0 =ᵐ[Q] 0 := by
  have := hQ.1.isProb
  refine ⟨Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1)
    (isLocalMartingale_of_isVectorIntegral hc hQ hY)) hY.adapted fun _ ↦
      ⟨fun _ ↦ c, integrable_const _, ?_⟩,
    hQ.1.ac.ae_le hY.zero_ae_eq⟩
  filter_upwards [hQ.1.ac.ae_le hb] with ω h t _ using h t

/-- **Bounded replication is replication by a bounded integral**: if there is a local pricing law,
`f` is the final value of a limit of uniformly bounded elementary gains exactly when it is the value
at `T` of an integral `∫ H dS` which is bounded uniformly in time. -/
theorem boundedReplication_iff_exists_isVectorIntegral
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : (M.localPricingLaws T).Nonempty) {f : Ω → ℝ} :
    BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T) f ↔
      ∃ H Y, IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧
        (∃ c, ∀ᵐ ω ∂M.P, ∀ t, |Y t ω| ≤ c) ∧ Y T =ᵐ[M.P] f := by
  have hc' (i : ι) (ω : Ω) := continuousOn_iff_continuous_domRestrict.1 (hc i ω)
  have ha := M.stronglyAdapted_interval T
  constructor
  · rintro ⟨Z, a, hz, hb, hu, -, hl⟩
    have : (M.intervalFiltration T).IsComplete M.P :=
      ⟨fun _ hs t ↦ Filtration.IsComplete.measurableSet_of_null (𝓕 := M.𝓕) hs t⟩
    obtain ⟨X, hX, -, φ, hφ, hφX⟩ :=
      exists_isGainLimit_of_cauchy (isStableProcessSpace_localizedGains ha hc') hz hu
    obtain ⟨Q, hQ⟩ := hQ
    obtain ⟨H, hY⟩ := exists_isVectorIntegral_of_isGainLimit hc hQ hX
    refine ⟨H, _, hY, ⟨a, ?_⟩, ?_⟩
    · filter_upwards [hφX] with ω h1 t
      exact le_of_tendsto (h1.tendsto_at ⟨min t T, zero_le, min_le_right t T⟩).norm
        (.of_forall fun n ↦ hb _ _ ω)
    · filter_upwards [hφX, hl] with ω h1 h2
      obtain ⟨y, h2, h3⟩ := h2
      rw [← h3]
      exact (congrFun (freeze_coe X ⊤) ω).trans (tendsto_nhds_unique (h1.tendsto_at ⊤)
        ((h2.tendsto_at ⊤).comp hφ.tendsto_atTop))
  · rintro ⟨H, Y, hY, ⟨c, hb⟩, he⟩
    have hf : MemLp f ∞ M.P :=
      (memLp_top_of_bound ((hY.adapted T).mono (M.𝓕.le T)).aestronglyMeasurable c
      (hb.mono fun _ h ↦ h T)).ae_eq he
    have h := (boundedReplication_iff_forall_local_martingales ha hc'
      ((localPricingLaws_nonempty_iff hc).1 hQ) hf 0).2 fun Q hQ ↦ by
        have := hQ.1.isProb
        obtain ⟨h1, h2⟩ := martingale_of_isVectorIntegral_of_bounded hc hQ hY hb
        have h3 := h1.setIntegral_eq (zero_le : 0 ≤ T) MeasurableSet.univ
        rw [setIntegral_univ, setIntegral_univ, integral_congr_ae h2] at h3
        rw [← integral_congr_ae (hQ.1.ac.ae_eq he), ← h3]
        simp
    exact h.congr (.of_forall fun _ ↦ sub_zero _)

/-- **A claim is covered exactly when an admissible gain dominates it.** Let the deflated prices of
finitely many assets be continuous on `[0, T]`, with a local pricing law. A claim `f` is covered by
the limits of elementary gains (`Covered`) if and only if `f ≤ g` almost surely for a final gain `g`
of an admissible strategy, a vector integral against the prices which is bounded below. -/
theorem covered_iff_exists_mem_admissibleGains
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : (M.localPricingLaws T).Nonempty) {f : Ω → ℝ} :
    Covered (M.intervalFiltration T) M.P (M.continuousGains T) f ↔
      ∃ g ∈ M.admissibleGains T, f ≤ᵐ[M.P] g := by
  have hc' (i : ι) (ω : Ω) := continuousOn_iff_continuous_domRestrict.1 (hc i ω)
  have ha := M.stronglyAdapted_interval T
  have hG := isStableProcessSpace_localizedGains ha hc'
  have hn := (localPricingLaws_nonempty_iff hc).1 hQ
  constructor
  · rintro ⟨Z, b, hz, hb, hu, -, hl⟩
    have : (M.intervalFiltration T).IsComplete M.P :=
      ⟨fun _ hs t ↦ Filtration.IsComplete.measurableSet_of_null (𝓕 := M.𝓕) hs t⟩
    obtain ⟨X, hX, -, φ, hφ, hφX⟩ := exists_isGainLimit_of_cauchy hG hz hu
    obtain ⟨Q, hQ⟩ := hQ
    obtain ⟨H, hY⟩ := exists_isVectorIntegral_of_isGainLimit hc hQ hX
    refine ⟨freeze T X T,
      IsAdmissibleIntegral.mem_admissibleGains (a := -b) ⟨⟨H, hY⟩, ?_⟩, ?_⟩
    · filter_upwards [hφX, ae_all_iff.2 fun n ↦ hb n] with ω h1 h2 t _
      rw [neg_neg]
      exact ge_of_tendsto' (h1.tendsto_at ⟨min t T, zero_le, min_le_right t T⟩) fun n ↦ h2 _ _
    · filter_upwards [hφX, hl] with ω h1 h2
      have h3 : freeze T X T ω = X ⊤ ω := congrFun (freeze_coe X ⊤) ω
      rw [h3]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact sub_le_iff_le_add.1
        (ge_of_tendsto (h1.tendsto_at ⊤) (hφ.tendsto_atTop.eventually (h2 ε hε)))
  · rintro ⟨g, ⟨a, Y, hY, rfl⟩, hle⟩
    refine Covered.mono ?_ hle
    have hg : Y T ∈ M.admissibleGains T := hY.mem_admissibleGains
    obtain ⟨H, hH⟩ := hY.exists_integrand
    have hsep : Payoff.separatingLaws M.P (M.admissibleGains T) = M.localPricingLaws T :=
      separatingLaws_admissibleGains (fun i ω ↦ (continuous_deflated_min hc i ω).isCadlag)
        (fun i ↦ hH.integrator i) fun i ↦ isLocallyBounded_of_continuous
          (M.stronglyAdapted_priceGain T i) fun ω ↦
            continuous_priceGain (continuous_deflated_min hc i ω)
    have hYm : Measurable (Y T) := ((hH.adapted T).mono (M.𝓕.le T)).measurable
    have hlow : ∀ᵐ ω ∂M.P, -a ≤ Y T ω := hY.le.mono fun ω h ↦ h T le_rfl
    -- the gain capped at `n` has a mean of at most `0` under every local pricing law
    have hcov (n : ℕ) : Covered (M.intervalFiltration T) M.P (M.continuousGains T)
        fun ω ↦ min (Y T ω) n := by
      have hbd : ∀ᵐ ω ∂M.P, ‖min (Y T ω) n‖ ≤ |a| + n := by
        filter_upwards [hlow] with ω h
        have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨le_min ?_ ?_, (min_le_right _ _).trans (le_add_of_nonneg_left (abs_nonneg a))⟩
        · linarith [le_abs_self a]
        · linarith [abs_nonneg a]
      have hm : AEStronglyMeasurable (fun ω ↦ min (Y T ω) n) M.P :=
        (hYm.min measurable_const).aestronglyMeasurable
      have h := (covered_sub_const_iff_forall_local_martingales ha hc' hn
        (memLp_top_of_bound hm _ hbd) 0).2 fun Q hQ' ↦ by
          have hQs : Q ∈ Payoff.separatingLaws M.P (M.admissibleGains T) := by
            rw [hsep]
            exact hQ'
          obtain ⟨hQi, hQ0⟩ := hQs.2 (Y T) hg
          have := hQs.1.isProb
          have hi : Integrable (fun ω ↦ min (Y T ω) n) Q :=
            Integrable.of_bound (hYm.min measurable_const).aestronglyMeasurable _
              (hQs.1.ac.ae_le hbd)
          exact (integral_mono hi hQi fun ω ↦ min_le_left _ _).trans hQ0
      exact h.mono (.of_forall fun ω ↦ (sub_zero _).ge)
    -- coverage passes to the limit, with a common lower bound
    refine hG.covered_of_tendsto (hn.noSmallLoss hG) hn.noCoveredEvent
      (u := fun (n : ℕ) ω ↦ min (Y T ω) n) (f := Y T) (b := min (-a) 0)
      (fun n ↦ hYm.min measurable_const) hYm hcov
      (fun n ↦ hlow.mono fun ω h ↦ le_min ((min_le_left _ _).trans h)
        ((min_le_right _ _).trans (Nat.cast_nonneg n)))
      (.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Y T ω)] with n hn'
    exact (min_eq_left hn').symm

private theorem boundedReplication_sub_iff
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : (M.localPricingLaws T).Nonempty) (f : Ω → ℝ) (a : ℝ) :
    BoundedReplication (M.intervalFiltration T) M.P (M.continuousGains T) (fun ω ↦ f ω - a) ↔
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧
        (∃ c, ∀ᵐ ω ∂M.P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[M.P] fun ω ↦ a + Y T ω := by
  refine (boundedReplication_iff_exists_isVectorIntegral hc hQ).trans (exists₂_congr fun H Y ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ eventually_congr (.of_forall fun ω ↦ ?_))
  exact eq_sub_iff_add_eq'.trans eq_comm

/-- **The second fundamental theorem with stochastic integrals**, on an information set `m'`. Let
the deflated prices be continuous on `[0, T]`. All local pricing laws have the same restriction to
`m'`, and there is one, if and only if there is no free lunch with vanishing risk and every bounded
claim known in `m'` is a constant plus `∫ H dS` at `T`, for an integral bounded uniformly in time.

The absence of free lunches is meant in the sense of `ProbabilityTheory.NoFreeLunchVanishingRisk`,
with localized gains; for prices which are integrators this is the condition for admissible
integrals (`existsUnique_trim_localPricingLaws_iff_admissibleGains`, in `CompletenessJumps`, a case
of the theorem for prices which may jump). The integral of a replicated
claim is a martingale from `0` under every local pricing law
(`martingale_of_isVectorIntegral_of_bounded`). -/
theorem existsUnique_trim_localPricingLaws_iff_exists_isVectorIntegral
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T)) (hm : m' ≤ m) :
    (∃! ν, ∃ Q ∈ M.localPricingLaws T, Q.trim hm = ν) ↔
      NoFreeLunchVanishingRisk (M.intervalFiltration T) M.P (M.continuousGains T) ∧
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ M.P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧
          (∃ c, ∀ᵐ ω ∂M.P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[M.P] fun ω ↦ a + Y T ω := by
  have h := existsUnique_trim_localMartingaleLaw_iff_boundedReplication (P := M.P)
    (M.stronglyAdapted_interval T)
    (fun i ω ↦ continuousOn_iff_continuous_domRestrict.1 (hc i ω)) hm
  refine h.trans (and_congr_right fun hn ↦ forall₃_congr fun f _ _ ↦ exists_congr fun a ↦ ?_)
  exact boundedReplication_sub_iff hc ((localPricingLaws_nonempty_iff hc).2 hn) f a

/-- **The second fundamental theorem with stochastic integrals for pricing measures.** Let the
deflated prices be continuous on `[0, T]`. The pricing measures give the same probabilities to the
events known at `T`, and there is one, if and only if there is a pricing measure and every bounded
claim known at `T` is a constant plus `∫ H dS` at `T`, for an integral bounded uniformly in
time. -/
theorem existsUnique_pricingLaw_iff_exists_isVectorIntegral
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T)) :
    (∃! ν, ∃ Q, M.IsPricingMeasure T Q ∧ Q.trim (M.𝓕.le T) = ν) ↔
      (∃ Q, M.IsPricingMeasure T Q) ∧
      ∀ f : Ω → ℝ, Measurable[M.𝓕 T] f → MemLp f ∞ M.P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧
          (∃ c, ∀ᵐ ω ∂M.P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[M.P] fun ω ↦ a + Y T ω := by
  refine (existsUnique_pricingLaw_iff_replication hc).trans (and_congr_right fun hn ↦
    forall₃_congr fun f _ _ ↦ exists_congr fun a ↦ ?_)
  obtain ⟨Q, hQ⟩ := hn
  exact boundedReplication_sub_iff hc
    ((localPricingLaws_nonempty_iff hc).2 (hQ.noFreeLunchVanishingRisk hc)) f a

end Market

end MathFinLib
