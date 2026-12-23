/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.Market
public import MathFinLib.Probability.Martingales.StochasticIntegral
public import MathFinLib.Probability.Martingales.LowerBoundedLimit

/-!
# Trading gains as stochastic integrals

Let `Q` be a local pricing law of a market up to `T`, so that the deflated prices are local
martingales on `[0, T]`, and let the market filtration be complete for `Q`. For deflated prices
with continuous paths, the gains of a predictable
locally bounded holding `H` in asset `i` are the stochastic integral of `H` against the deflated
price of `i`, stopped at `T`. The total gains over finitely many assets are a continuous local
martingale under `Q`; if they are bounded below they are a supermartingale, so their mean is
nonpositive, and a gain which is nonnegative at `T` vanishes there. On simple holdings the gains
are the elementary sums.

The class of strategies here is: locally bounded predictable holdings whose gains are bounded
below. This gives the direction of the fundamental theorem of asset pricing from a local pricing
law to no arbitrage for continuous prices; it does not construct a pricing law from the absence
of arbitrage, and it does not treat integrands which are not locally bounded. The integrals are
taken under the law `Q`. That two local pricing laws, or the market's own law, give the same gains
is not proved here.

## Main definitions

* `MathFinLib.Market.priceGain`: the deflated gain of one unit of an asset, stopped at `T`.

## Main results

* `MathFinLib.Market.isLocalMartingale_of_interval`: a continuous local martingale on `[0, T]`,
  frozen at `T`, is a local martingale on the half-line.
* `MathFinLib.Market.isLocalMartingale_gain_of_mem_localPricingLaws`: a deflated price gain is a
  local martingale of the market filtration.
* `MathFinLib.Market.exists_integralGains`: the gains exist under a local pricing law.
* `MathFinLib.Market.integralGains_simple`: agreement with the elementary sums.
* `MathFinLib.Market.supermartingale_integralGains`,
  `MathFinLib.Market.integral_integralGains_nonpos`,
  `MathFinLib.Market.no_arbitrage_integralGains`.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

trading gains, stochastic integral, supermartingale, no arbitrage, JEL G13, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MathFinLib.Market

variable {ι Ω : Type*} {m : MeasurableSpace Ω} {M : Market ι Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- The gain of holding one unit of asset `i`, in units of the numéraire, stopped at `T`. -/
noncomputable def priceGain (M : Market ι Ω) (T : ℝ≥0) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M.deflated i (min t T) ω - M.deflated i 0 ω

theorem priceGain_zero (M : Market ι Ω) (T : ℝ≥0) (i : ι) (ω : Ω) : M.priceGain T i 0 ω = 0 := by
  simp [priceGain]

theorem stronglyAdapted_priceGain (M : Market ι Ω) (T : ℝ≥0) (i : ι) :
    StronglyAdapted M.𝓕 (M.priceGain T i) := fun t ↦
  ((M.stronglyAdapted_deflated i _).mono (M.𝓕.mono (min_le_left t T))).sub
    ((M.stronglyAdapted_deflated i 0).mono (M.𝓕.mono zero_le))

theorem continuous_priceGain {i : ι} {ω : Ω}
    (hc : Continuous fun t ↦ M.deflated i (min t T) ω) :
    Continuous fun t ↦ M.priceGain T i t ω :=
  hc.sub continuous_const

/-- **From the interval to the half-line.** Let `Y` be a local martingale on `[0, T]` for the
market filtration, with continuous paths there. Then `t ↦ Y (t ∧ T) − Y 0` is a local martingale
on all of `[0, ∞)`. -/
theorem isLocalMartingale_of_interval [IsFiniteMeasure Q] {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsLocalMartingale (fun t : Icc 0 T ↦ Y t) (M.intervalFiltration T) Q)
    (hc : ∀ ω, Continuous fun t ↦ Y (min t T) ω) :
    IsLocalMartingale (fun t ω ↦ Y (min t T) ω - Y 0 ω) M.𝓕 Q := by
  obtain ⟨σ, hσ, hσY⟩ := hY
  set G : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y (min t T) ω - Y 0 ω with hG
  have hG0 (ω : Ω) : G 0 ω = 0 := by simp [hG]
  -- the localising times, read on the market clock
  set ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ (σ n ω).map Subtype.val with hρ
  have hmono : Monotone (WithTop.map (Subtype.val : Icc (0 : ℝ≥0) T → ℝ≥0)) :=
    WithTop.monotone_map_iff.2 (Subtype.mono_coe _)
  have hle (x : WithTop (Icc (0 : ℝ≥0) T)) (s : Icc (0 : ℝ≥0) T) :
      x.map Subtype.val ≤ ((s : ℝ≥0) : WithTop ℝ≥0) ↔ x ≤ (s : WithTop (Icc (0 : ℝ≥0) T)) := by
    induction x using WithTop.recTopCoe with
    | top => simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top]
    | coe x =>
      rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
      exact Subtype.coe_le_coe
  have hρs (n : ℕ) : IsStoppingTime M.𝓕 (ρ n) := fun t ↦ by
    have h (s : Icc (0 : ℝ≥0) T) : MeasurableSet[M.𝓕 (s : ℝ≥0)]
        {ω | ρ n ω ≤ ((s : ℝ≥0) : WithTop ℝ≥0)} := by
      have e : {ω | ρ n ω ≤ ((s : ℝ≥0) : WithTop ℝ≥0)}
          = {ω | σ n ω ≤ (s : WithTop (Icc (0 : ℝ≥0) T))} := by
        ext ω
        exact hle _ s
      rw [e]
      exact hσ.isStoppingTime n s
    rcases le_or_gt t T with ht | ht
    · exact h ⟨t, zero_le, ht⟩
    · have e : {ω | ρ n ω ≤ (t : WithTop ℝ≥0)} = {ω | ρ n ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        change (σ n ω).map Subtype.val ≤ _ ↔ (σ n ω).map Subtype.val ≤ _
        induction σ n ω using WithTop.recTopCoe with
        | top => simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top]
        | coe x =>
          simp only [WithTop.map_coe, WithTop.coe_le_coe]
          exact iff_of_true (x.2.2.trans ht.le) x.2.2
      change MeasurableSet[M.𝓕 t] {ω | ρ n ω ≤ (t : WithTop ℝ≥0)}
      rw [e]
      exact M.𝓕.mono ht.le _ (h ⟨T, zero_le, le_rfl⟩)
  -- eventually the localising times are `⊤`
  have htop : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, σ n ω = ⊤ := by
    filter_upwards [hσ.tendsto_top] with ω hω
    have hopen : {(⊤ : WithTop (Icc (0 : ℝ≥0) T))} ∈ 𝓝 (⊤ : WithTop (Icc (0 : ℝ≥0) T)) := by
      have h : Ioi (((⟨T, zero_le, le_rfl⟩ : Icc (0 : ℝ≥0) T)) : WithTop (Icc (0 : ℝ≥0) T))
          = {⊤} := by
        ext x
        induction x using WithTop.recTopCoe with
        | top => simp
        | coe x =>
          simp only [mem_Ioi, WithTop.coe_lt_coe, mem_singleton_iff, WithTop.coe_ne_top,
            iff_false, not_lt]
          exact x.2.2
      rw [← h]
      exact Ioi_mem_nhds (WithTop.coe_lt_top _)
    exact hω.eventually hopen
  have hρloc : IsLocalizingSequence M.𝓕 ρ Q :=
    { isStoppingTime := hρs
      mono := hσ.mono.mono fun ω hω a b hab ↦ hmono (hω hab)
      tendsto_top := htop.mono fun ω hω ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [hω] with n hn
        simp [hρ, hn] }
  refine ⟨ρ, hρloc, fun n ↦ ?_⟩
  rw [stoppedProcess_indicator_of_zero hG0]
  set U : Icc (0 : ℝ≥0) T → Ω → ℝ := stoppedProcess
    (fun s ↦ {ω | ⊥ < σ n ω}.indicator (Y s)) (σ n) with hU
  have hUm : Martingale U (M.intervalFiltration T) Q := (hσY n).1
  set Z : ℝ≥0 → Ω → ℝ := stoppedProcess G (ρ n) with hZ
  have hZU (s : Icc (0 : ℝ≥0) T) (ω : Ω) : Z s ω = U s ω - U ⊥ ω := by
    by_cases hω : ⊥ < σ n ω
    · have hind (u : Icc (0 : ℝ≥0) T) :
          {ω | ⊥ < σ n ω}.indicator (Y u) ω = Y u ω :=
        indicator_of_mem hω _
      have hu : (min ((s : ℝ≥0) : WithTop ℝ≥0) ((σ n ω).map Subtype.val)).untopA
          = (((min (s : WithTop (Icc (0 : ℝ≥0) T)) (σ n ω)).untopA : Icc (0 : ℝ≥0) T) : ℝ≥0) := by
        induction σ n ω using WithTop.recTopCoe with
        | top =>
          rw [WithTop.map_top, min_top_right, min_top_right]
          rfl
        | coe v =>
          rcases le_total s v with h | h
          · rw [WithTop.map_coe, min_eq_left (WithTop.coe_le_coe.2 h),
              min_eq_left (WithTop.coe_le_coe.2 (show (s : ℝ≥0) ≤ v from h))]
            rfl
          · rw [WithTop.map_coe, min_eq_right (WithTop.coe_le_coe.2 h),
              min_eq_right (WithTop.coe_le_coe.2 (show (v : ℝ≥0) ≤ s from h))]
            rfl
      have hbot : (min ((⊥ : Icc (0 : ℝ≥0) T) : WithTop (Icc (0 : ℝ≥0) T)) (σ n ω)).untopA
          = (⊥ : Icc (0 : ℝ≥0) T) := by
        rw [min_eq_left (show ((⊥ : Icc (0 : ℝ≥0) T) : WithTop (Icc (0 : ℝ≥0) T)) ≤ σ n ω from
          hω.le)]
        rfl
      change G
          (min ((s : ℝ≥0) : WithTop ℝ≥0) ((σ n ω).map Subtype.val)).untopA ω
        = {ω | ⊥ < σ n ω}.indicator (Y
              (((min (s : WithTop (Icc (0 : ℝ≥0) T)) (σ n ω)).untopA : Icc (0 : ℝ≥0) T))) ω
          - {ω | ⊥ < σ n ω}.indicator (Y (((min ((⊥ : Icc (0 : ℝ≥0) T) :
              WithTop (Icc (0 : ℝ≥0) T)) (σ n ω)).untopA : Icc (0 : ℝ≥0) T))) ω
      rw [hind, hind, hbot, hu, hG]
      beta_reduce
      rw [min_eq_left ((min (s : WithTop (Icc (0 : ℝ≥0) T)) (σ n ω)).untopA.2.2)]
      rfl
    · have hσ0 : σ n ω = ⊥ := not_bot_lt_iff.1 hω
      have hρ0 : ρ n ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
        simp only [hρ, hσ0]
        rfl
      have hzero (u : Icc (0 : ℝ≥0) T) :
          {ω | ⊥ < σ n ω}.indicator (Y u) ω = 0 :=
        indicator_of_notMem hω _
      change G (min ((s : ℝ≥0) : WithTop ℝ≥0) (ρ n ω)).untopA ω
        = {ω | ⊥ < σ n ω}.indicator (Y
              (((min (s : WithTop (Icc (0 : ℝ≥0) T)) (σ n ω)).untopA : Icc (0 : ℝ≥0) T))) ω
          - {ω | ⊥ < σ n ω}.indicator (Y (((min ((⊥ : Icc (0 : ℝ≥0) T) :
              WithTop (Icc (0 : ℝ≥0) T)) (σ n ω)).untopA : Icc (0 : ℝ≥0) T))) ω
      rw [hzero, hzero, sub_zero, hρ0,
        min_eq_right (WithTop.coe_le_coe.2 (show (0 : ℝ≥0) ≤ s from zero_le)), coe_untopA, hG0]
  have hZT (t : ℝ≥0) (ω : Ω) : Z (min t T) ω = Z t ω := by
    have h (u v : ℝ≥0) (huv : min u T = min v T) : G u ω = G v ω := by
      simp only [hG, huv]
    refine h _ _ ?_
    induction ρ n ω using WithTop.recTopCoe with
    | top =>
      simp only [min_top_right, coe_untopA]
      rw [min_assoc, min_self]
    | coe u =>
      simp only [← WithTop.coe_min, coe_untopA]
      rw [min_right_comm (min t T), min_assoc t T T, min_self, min_right_comm]
  have hZm : Martingale (fun s : Icc (0 : ℝ≥0) T ↦ Z s) (M.intervalFiltration T) Q := by
    have h := hUm.sub (martingale_const_fun (M.intervalFiltration T) Q
      ((hUm.stronglyAdapted ⊥)) (hUm.integrable ⊥))
    have e : (fun s : Icc (0 : ℝ≥0) T ↦ Z s) = U - fun _ ↦ U ⊥ := by
      funext s ω
      exact hZU s ω
    rw [e]
    exact h
  have h := martingale_interval_iff.1 hZm
  have e : (fun t ↦ Z (min t T)) = Z := by
    funext t ω
    exact hZT t ω
  rw [e] at h
  exact ⟨h, fun ω ↦
    (continuous_stoppedProcess (fun ω ↦ (hc ω).sub continuous_const) _ ω).isCadlag⟩

/-- **Under a local pricing law a deflated price gain is a local martingale** of the market
filtration. -/
theorem isLocalMartingale_gain_of_mem_localPricingLaws (hQ : Q ∈ M.localPricingLaws T) (i : ι)
    (hc : ∀ ω, Continuous fun t ↦ M.deflated i (min t T) ω) :
    IsLocalMartingale (M.priceGain T i) M.𝓕 Q :=
  have := hQ.1.isProb
  isLocalMartingale_of_interval (hQ.2 i) hc

/-- A filtration complete for the market's law is complete for every local pricing law. -/
theorem isComplete_of_mem_localPricingLaws [M.𝓕.IsComplete M.P]
    (hQ : Q ∈ M.localPricingLaws T) : M.𝓕.IsComplete Q :=
  ⟨fun _ hs t ↦ Filtration.IsComplete.measurableSet_of_null (hQ.1.ac' hs) t⟩

/-! ### Gains of predictable holdings -/

/-- **The integral gains exist.** Under a local pricing law, a predictable locally bounded holding
of an asset whose deflated price has continuous paths has a gain: the stochastic integral against
the deflated price. -/
theorem exists_integralGains [IsProbabilityMeasure Q] [M.𝓕.IsComplete Q]
    (hQ : Q ∈ M.localPricingLaws T) {H : ι → ℝ≥0 × Ω → ℝ}
    (hc : ∀ i ω, Continuous fun t ↦ M.deflated i (min t T) ω)
    (hHm : ∀ i, StronglyMeasurable[M.𝓕.predictable] (H i))
    (hH : ∀ i, IsLocallyBounded M.𝓕 Q (H i)) :
    ∃ (A N : ι → ℝ≥0 → Ω → ℝ) (hI : ∀ i, IsIntegrandFor M.𝓕 Q (M.priceGain T i) (A i) (H i)),
      ∀ i, IsLocalMartingaleIntegral (hI i) (N i) := by
  have hloc (i : ι) := isLocalMartingale_gain_of_mem_localPricingLaws hQ i (hc i)
  have hcont (i : ι) (ω : Ω) := continuous_priceGain (hc i ω)
  choose A hA _ using fun i ↦ exists_isLocalBracket (hloc i) (M.stronglyAdapted_priceGain T i)
    (hcont i) (M.priceGain_zero T i)
  have hI (i : ι) : IsIntegrandFor M.𝓕 Q (M.priceGain T i) (A i) (H i) :=
    ⟨hloc i, M.stronglyAdapted_priceGain T i, hcont i, M.priceGain_zero T i, hA i, hHm i, hH i⟩
  choose N hN using fun i ↦ (hI i).exists_isLocalMartingaleIntegral
  exact ⟨A, N, hI, hN⟩

section Gains

variable {H : ι → ℝ≥0 × Ω → ℝ} {A N : ι → ℝ≥0 → Ω → ℝ} (s : Finset ι)
  [IsProbabilityMeasure Q] [M.𝓕.IsComplete Q]
  (hI : ∀ i, IsIntegrandFor M.𝓕 Q (M.priceGain T i) (A i) (H i))
  (hN : ∀ i, IsLocalMartingaleIntegral (hI i) (N i))

include hN

/-- The total gains of predictable locally bounded holdings are a local martingale. -/
theorem isLocalMartingale_integralGains :
    IsLocalMartingale (fun t ω ↦ ∑ i ∈ s, N i t ω) M.𝓕 Q := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Locally.of_prop ⟨martingale_const _ _ 0, fun _ ↦ continuous_const.isCadlag⟩
  | cons i s hi ih =>
    simpa only [Finset.sum_cons] using isLocalMartingale_add (hN i).isLocalMartingale ih

/-- **Gains bounded below are a supermartingale** under a local pricing law. -/
theorem supermartingale_integralGains {C : ℝ}
    (hb : ∀ᵐ ω ∂Q, ∀ t, -C ≤ ∑ i ∈ s, N i t ω) :
    Supermartingale (fun t ω ↦ ∑ i ∈ s, N i t ω) M.𝓕 Q :=
  supermartingale_of_isLocalMartingale_of_le (isLocalMartingale_integralGains s hI hN)
    (fun t ↦ Finset.stronglyMeasurable_fun_sum s fun i _ ↦ (hN i).adapted t)
    (fun ω ↦ Finset.sum_eq_zero fun i _ ↦ (hN i).zero ω) hb

/-- Gains bounded below have nonpositive mean under a local pricing law. -/
theorem integral_integralGains_nonpos {C : ℝ}
    (hb : ∀ᵐ ω ∂Q, ∀ t, -C ≤ ∑ i ∈ s, N i t ω) (t : ℝ≥0) :
    ∫ ω, ∑ i ∈ s, N i t ω ∂Q ≤ 0 := by
  have h := (supermartingale_integralGains s hI hN hb).setIntegral_le
    (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  refine h.trans_eq (integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_))
  exact Finset.sum_eq_zero fun i _ ↦ (hN i).zero ω

/-- **No arbitrage**: a gain which is bounded below along the way and nonnegative at `t`
vanishes at `t`. -/
theorem no_arbitrage_integralGains {C : ℝ}
    (hb : ∀ᵐ ω ∂Q, ∀ t, -C ≤ ∑ i ∈ s, N i t ω) (t : ℝ≥0)
    (hpos : ∀ᵐ ω ∂Q, 0 ≤ ∑ i ∈ s, N i t ω) : ∀ᵐ ω ∂Q, ∑ i ∈ s, N i t ω = 0 := by
  have hint := (supermartingale_integralGains s hI hN hb).integrable t
  have h0 : ∫ ω, ∑ i ∈ s, N i t ω ∂Q = 0 :=
    le_antisymm (integral_integralGains_nonpos s hI hN hb t) (integral_nonneg_of_ae hpos)
  exact (integral_eq_zero_iff_of_nonneg_ae hpos hint).1 h0

end Gains

/-- **On a simple holding the integral gains are the elementary sum** of the deflated price
increments, up to `T`. -/
theorem integralGains_simple [IsProbabilityMeasure Q] [M.𝓕.IsComplete Q] (i : ι)
    (V : SimpleProcess ℝ M.𝓕) {A N : ℝ≥0 → Ω → ℝ}
    (hI : IsIntegrandFor M.𝓕 Q (M.priceGain T i) A (Function.uncurry ⇑V))
    (hN : IsLocalMartingaleIntegral hI N) :
    ∀ᵐ ω ∂Q, ∀ t ≤ T, N t ω = ∑ p ∈ V.value.support,
      V.value p ω * (M.deflated i (min p.2 t) ω - M.deflated i (min p.1 t) ω) := by
  filter_upwards [hN.ae_eq (IsLocalMartingaleIntegral.of_simple V hI)] with ω h t ht
  rw [h t, simpleIntegral_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [priceGain, min_eq_left ((min_le_right p.2 t).trans ht),
    min_eq_left ((min_le_right p.1 t).trans ht), sub_sub_sub_cancel_right]

end MathFinLib.Market
