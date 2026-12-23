/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.Market
public import MathFinLib.Probability.Martingales.Semimartingale.Integral
public import MathFinLib.Probability.Martingales.LowerBoundedLimit

/-!
# Trading gains as stochastic integrals

Let `Q` be a local pricing law of a market up to `T`, so that the deflated prices are local
martingales on `[0, T]`. The gain of a predictable locally bounded holding `H` in asset `i` is the
stochastic integral of `H` against the deflated price of `i`, stopped at `T`.

**Prices which may jump.** For a deflated price with càdlàg paths the gain is taken under the law of
the market (`Market.holdingGain`), under which the price need not be a local martingale. It is an
integrator there because the market has a local pricing law. For a filtration complete for the law
of the market the gain is the integral under every equivalent law too, so it does not depend on
which pricing law is used. The gains of the holdings with values in `[-1, 1]` are bounded in
probability. On simple holdings they are the elementary sums.

**Continuous prices.** If the deflated prices have continuous paths and the filtration is complete
for `Q`, the integral can be built from the bracket under `Q`, and gives the same gains
(`Market.integralGains_ae_eq_holdingGain`), whichever local pricing law is used. The total gains
over finitely many assets are a continuous local martingale under `Q`; if they are bounded below
they are a supermartingale, so their mean is nonpositive, and a gain which is nonnegative at `T`
vanishes there.

The class of strategies here is: locally bounded predictable holdings whose gains are bounded
below. This gives the direction of the fundamental theorem of asset pricing from a local pricing
law to no arbitrage for continuous prices; it does not construct a pricing law from the absence
of arbitrage, and it does not treat integrands which are not locally bounded. For prices which jump
the gains are defined here, but it is not shown that they are local martingales under `Q`, and no
statement about arbitrage is made.

## Main definitions

* `MathFinLib.Market.priceGain`: the deflated gain of one unit of an asset, stopped at `T`.
* `MathFinLib.Market.holdingGain`: the gain of a predictable holding of an asset.

## Main results

* `MathFinLib.Market.isLocalMartingale_of_interval`: a càdlàg local martingale on `[0, T]`,
  frozen at `T`, is a local martingale on the half-line.
* `MathFinLib.Market.isLocalMartingale_gain_of_mem_localPricingLaws`: a deflated price gain is a
  local martingale of the market filtration.
* `MathFinLib.Market.isIntegrator_priceGain`: a price with a local pricing law is an integrator
  under the law of the market.
* `MathFinLib.Market.isIntegralOperator_holdingGain`: the gains are the integrals under every
  equivalent law.
* `MathFinLib.Market.exists_forall_measure_holdingGain_le`: bounded holdings have gains bounded in
  probability.
* `MathFinLib.Market.exists_integralGains`: for continuous prices the gains exist under a local
  pricing law, as integrals built from the bracket.
* `MathFinLib.Market.integralGains_ae_eq_holdingGain`, `MathFinLib.Market.integralGains_ae_eq`: the
  two gains agree, so two local pricing laws give the same gains.
* `MathFinLib.IsSemimartingaleIntegral.ae_eq_holdingGain`: so does the integral against a continuous
  semimartingale under the law of the market.
* `MathFinLib.Market.isSemimartingaleIntegral_ae_eq`: the integral under the law of the market and
  the one under a local pricing law agree when both are defined.
* `MathFinLib.Market.holdingGain_simple`, `MathFinLib.Market.integralGains_simple`: agreement with
  the elementary sums.
* `MathFinLib.Market.supermartingale_integralGains`,
  `MathFinLib.Market.integral_integralGains_nonpos`,
  `MathFinLib.Market.no_arbitrage_integralGains`.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

trading gains, stochastic integral, jumps, change of measure, supermartingale, no arbitrage,
JEL G13, MSC 60H05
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

theorem isCadlag_priceGain {i : ι} {ω : Ω} (hc : IsCadlag fun t ↦ M.deflated i (min t T) ω) :
    IsCadlag fun t ↦ M.priceGain T i t ω :=
  hc.sub .const

/-- The elementary integral against a price gain is the sum of the holdings times the increments of
the deflated price, up to `T`. -/
theorem simpleInt_priceGain {i : ι} (V : SimpleProcess ℝ M.𝓕) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    simpleInt V (M.priceGain T i) t ω = ∑ p ∈ V.value.support,
      V.value p ω * (M.deflated i (min p.2 t) ω - M.deflated i (min p.1 t) ω) := by
  rw [simpleInt, simpleIntegral_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [priceGain, min_eq_left ((min_le_right p.2 t).trans ht),
    min_eq_left ((min_le_right p.1 t).trans ht), sub_sub_sub_cancel_right]

/-- **From the interval to the half-line.** Let `Y` be a local martingale on `[0, T]` for the
market filtration, with càdlàg paths there. Then `t ↦ Y (t ∧ T) − Y 0` is a local martingale
on all of `[0, ∞)`. -/
theorem isLocalMartingale_of_interval [IsFiniteMeasure Q] {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsLocalMartingale (fun t : Icc 0 T ↦ Y t) (M.intervalFiltration T) Q)
    (hc : ∀ ω, IsCadlag fun t ↦ Y (min t T) ω) :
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
    IsCadlag.stoppedProcess (X := G) (ω := ω) ((hc ω).sub .const) (ρ n)⟩

/-- **Under a local pricing law a deflated price gain is a local martingale** of the market
filtration. The price may jump. -/
theorem isLocalMartingale_gain_of_mem_localPricingLaws (hQ : Q ∈ M.localPricingLaws T) (i : ι)
    (hc : ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω) :
    IsLocalMartingale (M.priceGain T i) M.𝓕 Q :=
  have := hQ.1.isProb
  isLocalMartingale_of_interval (hQ.2 i) hc

/-- A filtration complete for the market's law is complete for every local pricing law. -/
theorem isComplete_of_mem_localPricingLaws [M.𝓕.IsComplete M.P]
    (hQ : Q ∈ M.localPricingLaws T) : M.𝓕.IsComplete Q :=
  ⟨fun _ hs t ↦ Filtration.IsComplete.measurableSet_of_null (hQ.1.ac' hs) t⟩

/-! ### Gains under the law of the market, jumps allowed -/

/-- **A price with a local pricing law is an integrator under the law of the market.** The deflated
price may jump, and no completeness of the filtration is needed. Under the law of the market the
price need not be a local martingale. -/
theorem isIntegrator_priceGain [IsFiniteMeasure M.P] (hQ : Q ∈ M.localPricingLaws T) (i : ι)
    (hc : ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω) :
    IsIntegrator M.𝓕 M.P (M.priceGain T i) :=
  have := hQ.1.isProb
  (isIntegrator_of_isLocalMartingale (isLocalMartingale_gain_of_mem_localPricingLaws hQ i hc)
    (M.stronglyAdapted_priceGain T i) fun ω ↦ isCadlag_priceGain (hc ω)).of_absolutelyContinuous
      hQ.1.ac'

/-- **The gain of a holding.** `M.holdingGain T i H` is the stochastic integral, under the law of
the market, of the holding `H` in asset `i` against the deflated price, stopped at `T`. It has its
meaning for predictable, locally bounded holdings and prices against which there is an integral,
such as those with a local pricing law in a complete filtration
(`isIntegralOperator_holdingGain`). It is `0` when `H` is not predictable or not locally bounded, or
when there is no integral. -/
noncomputable def holdingGain (M : Market ι Ω) (T : ℝ≥0) (i : ι) (H : ℝ≥0 × Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  stochInt M.𝓕 M.P (M.priceGain T i) H

/-- **The gains are the integrals under every equivalent law.** Let the market have a local pricing
law, let the deflated price of asset `i` be càdlàg on `[0, T]`, and let the filtration be complete
for the law of the market. Then `H ↦ M.holdingGain T i H` is the integral against the price under
each finite measure `R` with the null sets of the market, in particular under the law of the market
and under every local pricing law. -/
theorem isIntegralOperator_holdingGain [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hQ : Q ∈ M.localPricingLaws T) (i : ι) (hc : ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
    {R : Measure Ω} [IsFiniteMeasure R] (hR : R ≪ M.P) (hR' : M.P ≪ R) :
    IsIntegralOperator M.𝓕 R (M.priceGain T i) (M.holdingGain T i) :=
  (isIntegralOperator_stochInt
    (isIntegrator_priceGain hQ i hc).exists_isIntegralOperator).of_absolutelyContinuous hR hR'

/-- **Bounded holdings have gains bounded in probability.** Let the market have a local pricing law,
let the deflated price of asset `i` be càdlàg on `[0, T]`, and let the filtration be complete for
the law of the market. For each `ε > 0` there is a level which the gains of a predictable holding
with values in `[-1, 1]` reach on `[0, T]` with probability at most `ε` under the law of the market,
the same level for all holdings. -/
theorem exists_forall_measure_holdingGain_le [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hQ : Q ∈ M.localPricingLaws T) (i : ι) (hc : ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ H : ℝ≥0 × Ω → ℝ, StronglyMeasurable[M.𝓕.predictable] H → (∀ z, |H z| ≤ 1) →
      M.P {ω | R ≤ supUpTo T (M.holdingGain T i H) ω} ≤ ε :=
  (isIntegralOperator_holdingGain hQ i hc .rfl .rfl).exists_forall_measure_le
    (isIntegrator_priceGain hQ i hc) T hε

/-- **On a simple holding the gain is the elementary sum** of the deflated price increments, up to
`T`. -/
theorem holdingGain_simple [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hQ : Q ∈ M.localPricingLaws T) (i : ι) (hc : ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
    (V : SimpleProcess ℝ M.𝓕) :
    ∀ᵐ ω ∂M.P, ∀ t ≤ T, M.holdingGain T i (Function.uncurry ⇑V) t ω = ∑ p ∈ V.value.support,
      V.value p ω * (M.deflated i (min p.2 t) ω - M.deflated i (min p.1 t) ω) := by
  filter_upwards [(isIntegralOperator_holdingGain hQ i hc .rfl .rfl).simple V] with ω h t ht
  rw [h t, simpleInt_priceGain V ht]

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
  have hloc (i : ι) := isLocalMartingale_gain_of_mem_localPricingLaws hQ i
    fun ω ↦ (hc i ω).isCadlag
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
  exact (h t).trans (simpleInt_priceGain V ht ω)

/-! ### One gain for all laws -/

/-- The deflated price has càdlàg paths up to `T` if its gain has continuous paths. -/
private theorem isCadlag_of_continuous_priceGain {i : ι}
    (hc : ∀ ω, Continuous fun t ↦ M.priceGain T i t ω) (ω : Ω) :
    IsCadlag fun t ↦ M.deflated i (min t T) ω := by
  have h : IsCadlag fun t ↦ M.priceGain T i t ω + M.deflated i 0 ω :=
    ((hc ω).add continuous_const).isCadlag
  simpa only [priceGain, sub_add_cancel] using h

/-- **For continuous prices the two gains agree.** Under a local pricing law `Q` the gain
`exists_integralGains` of a holding, built from the bracket of the price under `Q`, is
`M.holdingGain`, for a finite law of the market and a filtration complete for it. -/
theorem integralGains_ae_eq_holdingGain [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    [IsProbabilityMeasure Q] [M.𝓕.IsComplete Q] (hQ : Q ∈ M.localPricingLaws T) {i : ι}
    {H : ℝ≥0 × Ω → ℝ} {A N : ℝ≥0 → Ω → ℝ} (hI : IsIntegrandFor M.𝓕 Q (M.priceGain T i) A H)
    (hN : IsLocalMartingaleIntegral hI N) :
    ∀ᵐ ω ∂M.P, ∀ t, N t ω = M.holdingGain T i H t ω :=
  hQ.1.ac'.ae_le (hN.ae_eq_of_isIntegralOperator (isIntegralOperator_holdingGain hQ i
    (isCadlag_of_continuous_priceGain hI.continuous) hQ.1.ac hQ.1.ac'))

/-- **Two local pricing laws give the same gains.** The integrals of one holding against a
continuous deflated price, built from the brackets under two local pricing laws `Q` and `Q'`, are
indistinguishable, for a finite law of the market and a filtration complete for it. -/
theorem integralGains_ae_eq [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P] {Q' : Measure Ω}
    [IsProbabilityMeasure Q] [M.𝓕.IsComplete Q] [IsProbabilityMeasure Q'] [M.𝓕.IsComplete Q']
    (hQ : Q ∈ M.localPricingLaws T) (hQ' : Q' ∈ M.localPricingLaws T) {i : ι} {H : ℝ≥0 × Ω → ℝ}
    {A A' N N' : ℝ≥0 → Ω → ℝ} {hI : IsIntegrandFor M.𝓕 Q (M.priceGain T i) A H}
    {hI' : IsIntegrandFor M.𝓕 Q' (M.priceGain T i) A' H} (hN : IsLocalMartingaleIntegral hI N)
    (hN' : IsLocalMartingaleIntegral hI' N') : ∀ᵐ ω ∂M.P, ∀ t, N t ω = N' t ω := by
  filter_upwards [integralGains_ae_eq_holdingGain hQ hI hN,
    integralGains_ae_eq_holdingGain hQ' hI' hN'] with ω h h' t
  rw [h t, h' t]

/-- **The integral against a continuous semimartingale is the gain.** When a price with a local
pricing law is a continuous semimartingale under the law of the market, a probability measure for
which the filtration is complete, the integral `IsSemimartingaleIntegral` of a holding under that
law is `M.holdingGain`. -/
theorem _root_.MathFinLib.IsSemimartingaleIntegral.ae_eq_holdingGain [IsProbabilityMeasure M.P]
    [M.𝓕.IsComplete M.P] (hQ : Q ∈ M.localPricingLaws T) {i : ι} {H : ℝ≥0 × Ω → ℝ}
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsSemimartingaleIntegral M.𝓕 M.P (M.priceGain T i) H Y) :
    ∀ᵐ ω ∂M.P, ∀ t, Y t ω = M.holdingGain T i H t ω := by
  obtain ⟨N, F, A, Z, hX, hI, -⟩ := hY.parts
  have hc (ω : Ω) : Continuous fun t ↦ M.priceGain T i t ω := by
    rw [funext fun t ↦ hX.eq_add t ω]
    exact (continuous_const.add (hX.continuous ω)).add (hX.finiteVariation.continuous ω)
  exact ((hX.isSemimartingaleIntegral_iff (isIntegralOperator_holdingGain hQ i
    (isCadlag_of_continuous_priceGain hc) .rfl .rfl) hI.predictable hI.locallyBounded).1 hY).2.2

/-- **The two integrals against a continuous price agree when both are defined.** Let the price have
a local pricing law `Q` and be a continuous semimartingale under the law of the market, a
probability measure for which the filtration is complete. Then the integral `Y` of a holding against
this semimartingale and the integral `N` built from the bracket under `Q` are indistinguishable. -/
theorem isSemimartingaleIntegral_ae_eq [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]
    [IsProbabilityMeasure Q] [M.𝓕.IsComplete Q] (hQ : Q ∈ M.localPricingLaws T) {i : ι}
    {H : ℝ≥0 × Ω → ℝ} {A N Y : ℝ≥0 → Ω → ℝ} {hI : IsIntegrandFor M.𝓕 Q (M.priceGain T i) A H}
    (hY : IsSemimartingaleIntegral M.𝓕 M.P (M.priceGain T i) H Y)
    (hN : IsLocalMartingaleIntegral hI N) : ∀ᵐ ω ∂M.P, ∀ t, Y t ω = N t ω := by
  filter_upwards [hY.ae_eq_holdingGain hQ, integralGains_ae_eq_holdingGain hQ hI hN] with ω h h' t
  rw [h t, h' t]

end MathFinLib.Market
