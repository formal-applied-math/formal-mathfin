/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.Market
public import MathFinLib.Probability.Martingales.LowerBoundedLimit
public import MathFinLib.Probability.Martingales.Semimartingale.BurkholderInequality
public import MathFinLib.Probability.Martingales.Semimartingale.Integral
public import MathFinLib.Probability.Analysis.AffineMinorant
public import MathFinLib.Probability.Martingales.Semimartingale.ItoFormulaComplete
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral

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

The gains are local martingales under every local pricing law. Total gains over finitely many assets
which are bounded below are supermartingales under it, so they are integrable with nonpositive mean,
and a total gain which is nonnegative at a time vanishes there. If the deflated price is a
martingale under a pricing measure `Q` and the holding is at most `c` in absolute value, the
`Q`-probability that the gain reaches the level `r` by the time `T` is at most
`2 c E_Q|D_T - D_0| / r`.

**The delta hedge.** By Itô's formula with jumps, the deflated value of an option minus the gain of
its delta hedge is the integral of theta, half the integral of gamma against the continuous part of
the quadratic variation of the price, and at each jump of the price the distance between the value
and its tangent line at the price before the jump (`Market.value_sub_holdingGain_ae_eq`). If the
value is convex in the price, no jump costs the holder of the hedged option anything
(`Market.theta_gamma_le_value_sub_holdingGain`). The same holds for an option on finitely many
assets, with one delta for each. The option value is any function of the time and the prices with
enough derivatives. It need not be a price.

**Continuous prices.** If the deflated prices have continuous paths and the filtration is complete
for `Q`, the integral can be built from the bracket under `Q`, and gives the same gains
(`Market.integralGains_ae_eq_holdingGain`), whichever local pricing law is used. The total gains
over finitely many assets are a continuous local martingale under `Q`, and the statements about
supermartingales and arbitrage hold for them without a condition on the law of the market.

The class of strategies here is: locally bounded predictable holdings whose gains are bounded
below. Without the lower bound the statements about arbitrage are false in general. They are the
direction from a local pricing law to no arbitrage, and not the first fundamental theorem of asset
pricing: no pricing law is constructed from the absence of arbitrage, and integrands which are not
locally bounded are not treated.

## Main definitions

* `MathFinLib.Market.priceGain`: the deflated gain of one unit of an asset, stopped at `T`.
* `MathFinLib.Market.holdingGain`: the gain of a predictable holding of an asset.

## Main results

* `MathFinLib.Market.isLocalMartingale_of_interval`: a càdlàg local martingale on `[0, T]`,
  frozen at `T`, is a local martingale on the half-line.
* `MathFinLib.Market.isLocalMartingale_interval`: a process which is a local martingale when stopped
  at `T` is a local martingale on `[0, T]`.
* `MathFinLib.Market.isLocalMartingale_gain_of_mem_localPricingLaws`: a deflated price gain is a
  local martingale of the market filtration.
* `MathFinLib.Market.isIntegrator_priceGain`: a price with a local pricing law is an integrator
  under the law of the market.
* `MathFinLib.Market.isIntegralOperator_holdingGain`: the gains are the integrals under every
  equivalent law.
* `MathFinLib.Market.exists_forall_measure_holdingGain_le`: bounded holdings have gains bounded in
  probability.
* `MathFinLib.Market.isLocalMartingale_holdingGain`: the gains are local martingales under every
  local pricing law. Prices may jump.
* `MathFinLib.Market.supermartingale_sum_holdingGain`,
  `MathFinLib.Market.integral_sum_holdingGain_nonpos`,
  `MathFinLib.Market.no_arbitrage_sum_holdingGain`: total gains which are bounded below.
* `MathFinLib.Market.mul_measure_holdingGain_le`: a position limit bounds the probability of a
  large gain or loss.
* `MathFinLib.Market.value_sub_sum_holdingGain_ae_eq`,
`MathFinLib.Market.value_sub_holdingGain_ae_eq`: the gain of a delta-hedged option on finitely many
assets, or on one, when the prices jump.
* `MathFinLib.Market.theta_gamma_le_value_sub_sum_holdingGain`,
  `MathFinLib.Market.theta_gamma_le_value_sub_holdingGain`: if the value is convex in the prices,
  jumps never hurt the holder of the hedged option.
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
  `MathFinLib.Market.no_arbitrage_integralGains`: the same for continuous prices and the gains built
  from the bracket.

## References

* [D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*][Burkholder1988]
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

open MeasureTheory ProbabilityTheory Set Filter MathFinLib.FilteredIto.CommonIto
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

/-- **From the half-line to the interval**: a process which is a local martingale when stopped at
`T` is a local martingale on `[0, T]`. -/
theorem isLocalMartingale_interval {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsLocalMartingale (fun t ω ↦ Y (min t T) ω) M.𝓕 Q) :
    IsLocalMartingale (fun t : Icc 0 T ↦ Y t) (M.intervalFiltration T) Q := by
  obtain ⟨σ, hσ, hσY⟩ := hY
  -- the localising times, read on `[0, T]`, where a time after `T` becomes `⊤`
  have hr (x : WithTop ℝ≥0) : ∃ y : WithTop (Icc (0 : ℝ≥0) T), ∀ s : Icc (0 : ℝ≥0) T,
      y ≤ s ↔ x ≤ ((s : ℝ≥0) : WithTop ℝ≥0) := by
    by_cases h : x ≤ T
    · lift x to ℝ≥0 using ne_top_of_le_ne_top WithTop.coe_ne_top h
      exact ⟨((⟨x, zero_le, WithTop.coe_le_coe.1 h⟩ : Icc (0 : ℝ≥0) T) : WithTop _), fun s ↦
        (WithTop.coe_le_coe (α := Icc (0 : ℝ≥0) T)).trans
          (WithTop.coe_le_coe (a := (s : ℝ≥0)) (b := x)).symm⟩
    · exact ⟨⊤, fun s ↦ iff_of_false (by simp)
        fun hs ↦ h (hs.trans (WithTop.coe_le_coe.2 s.2.2))⟩
  choose r hr using hr
  have hrl {x : WithTop ℝ≥0} {s : Icc (0 : ℝ≥0) T} (h : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ x) :
      (s : WithTop (Icc (0 : ℝ≥0) T)) ≤ r x := by
    induction h' : r x using WithTop.recTopCoe with
    | top => exact le_top
    | coe z =>
      exact WithTop.coe_le_coe.2 (WithTop.coe_le_coe (α := ℝ≥0).1 (h.trans ((hr x z).1 h'.le)))
  have hrt {x : WithTop ℝ≥0} (hx : (T : WithTop ℝ≥0) < x) : r x = ⊤ := by
    by_contra h
    lift r x to Icc (0 : ℝ≥0) T using h with s hs
    exact (hx.trans_le ((hr x s).1 hs.symm.le)).not_ge (WithTop.coe_le_coe.2 s.2.2)
  have hrm : Monotone r := fun x y hxy ↦ by
    induction h : r y using WithTop.recTopCoe with
    | top => exact le_top
    | coe s => exact (hr x s).2 (hxy.trans ((hr y s).1 h.le))
  have hr0 (x : WithTop ℝ≥0) : ⊥ < r x ↔ ⊥ < x := by
    have h := hr x ⊥
    rw [← not_le, ← not_le]
    exact not_congr h
  refine ⟨fun n ω ↦ r (σ n ω), ⟨⟨fun n s ↦ ?_, ?_⟩, hσ.mono.mono fun ω hω a b hab ↦ hrm (hω hab)⟩,
    fun n ↦ ?_⟩
  · have e : {ω | r (σ n ω) ≤ (s : WithTop (Icc (0 : ℝ≥0) T))}
        = {ω | σ n ω ≤ ((s : ℝ≥0) : WithTop ℝ≥0)} := ext fun ω ↦ hr _ s
    rw [e]
    exact hσ.isStoppingTime n s
  · filter_upwards [hσ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))] with n hn
    exact (hrt hn).symm
  · have e : stoppedProcess (fun s : Icc (0 : ℝ≥0) T ↦ {ω | ⊥ < r (σ n ω)}.indicator (Y s))
          (fun ω ↦ r (σ n ω))
        = fun s : Icc (0 : ℝ≥0) T ↦ stoppedProcess
          (fun t ↦ {ω | ⊥ < σ n ω}.indicator fun ω ↦ Y (min t T) ω) (σ n) s := by
      funext s ω
      have hu (x : WithTop ℝ≥0) :
          (((min (s : WithTop (Icc (0 : ℝ≥0) T)) (r x)).untopA : Icc (0 : ℝ≥0) T) : ℝ≥0)
            = (min ((s : ℝ≥0) : WithTop ℝ≥0) x).untopA := by
        rcases le_total x ((s : ℝ≥0) : WithTop ℝ≥0) with h | h
        · rw [min_eq_right h, min_eq_right ((hr x s).2 h)]
          lift x to ℝ≥0 using ne_top_of_le_ne_top WithTop.coe_ne_top h
          have ex : r x = ((⟨x, zero_le, (WithTop.coe_le_coe.1 h).trans s.2.2⟩ :
              Icc (0 : ℝ≥0) T) : WithTop (Icc (0 : ℝ≥0) T)) :=
            le_antisymm ((hr _ _).2 le_rfl) (hrl le_rfl)
          rw [ex]
          rfl
        · rw [min_eq_left h, min_eq_left (hrl h)]
          rfl
      change {ω | ⊥ < r (σ n ω)}.indicator (Y _) ω = {ω | ⊥ < σ n ω}.indicator _ ω
      by_cases hω : ⊥ < σ n ω
      · rw [indicator_of_mem (show ω ∈ {ω | ⊥ < r (σ n ω)} from (hr0 _).2 hω),
          indicator_of_mem (show ω ∈ {ω | ⊥ < σ n ω} from hω), ← hu,
          min_eq_left (b := T) (min (s : WithTop (Icc (0 : ℝ≥0) T)) (r (σ n ω))).untopA.2.2]
      · rw [indicator_of_notMem (show ω ∉ {ω | ⊥ < r (σ n ω)} from mt (hr0 _).1 hω),
          indicator_of_notMem (show ω ∉ {ω | ⊥ < σ n ω} from hω)]
    rw [e]
    exact ⟨ContinuousMarket.martingale_comp_monotone (hσY n).1 (Subtype.mono_coe _), fun ω ↦
      ((hσY n).2 ω).comp_of_monotone_of_continuous (ψ := ((↑) : Icc 0 T → ℝ≥0))
        (Subtype.mono_coe _) continuous_subtype_val⟩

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
  .of_absolutelyContinuous hQ.1.ac'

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

/-- Prices continuous on `[0, T]` and frozen at `T` are continuous. -/
theorem continuous_deflated_min (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (i : ι) (ω : Ω) : Continuous fun t ↦ M.deflated i (min t T) ω :=
  (hc i ω).comp_continuous (by fun_prop) fun t ↦ ⟨zero_le, min_le_right t T⟩

/-- If there is a local pricing law, the gain of each asset with a deflated price continuous on
`[0, T]` is an integrator under the law of the market. -/
theorem isIntegrator_priceGain_of_continuousOn [IsFiniteMeasure M.P]
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T))
    (hQ : (M.localPricingLaws T).Nonempty) (i : ι) : IsIntegrator M.𝓕 M.P (M.priceGain T i) :=
  isIntegrator_priceGain hQ.some_mem i fun ω ↦ (continuous_deflated_min hc i ω).isCadlag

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

/-! ### Gains under a local pricing law, jumps allowed -/

/-- After the horizon nothing is gained or lost: the gain at `t` is the gain at `min t T`. -/
theorem holdingGain_min [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P] (hQ : Q ∈ M.localPricingLaws T)
    (i : ι) (hc : ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω) {H : ℝ≥0 × Ω → ℝ}
    (hH : StronglyMeasurable[M.𝓕.predictable] H) (hb : IsLocallyBounded M.𝓕 M.P H) :
    ∀ᵐ ω ∂M.P, ∀ t, M.holdingGain T i H t ω = M.holdingGain T i H (min t T) ω := by
  have hI := isIntegralOperator_holdingGain hQ i hc .rfl .rfl
  have h := hI.stopped (isStoppingTime_const M.𝓕 T)
  have e (Y : ℝ≥0 → Ω → ℝ) : stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0))
      = fun t ω ↦ Y (min t T) ω := by
    funext t ω
    rw [stoppedProcess, ← WithTop.coe_min, coe_untopA]
  simp only [e] at h
  have hX : (fun t ω ↦ M.priceGain T i (min t T) ω) = M.priceGain T i := by
    funext t ω
    simp only [priceGain, min_assoc, min_self]
  rw [hX] at h
  exact hI.ae_eq h hH hb

section Jumps

variable [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
  (hQ : Q ∈ M.localPricingLaws T)

include hQ

/-- **The gain of a holding is a local martingale under every local pricing law.** The price may
jump. The filtration is complete for the law of the market, and the holding is predictable and
locally bounded. -/
theorem isLocalMartingale_holdingGain {i : ι}
    (hc : ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω) {H : ℝ≥0 × Ω → ℝ}
    (hH : StronglyMeasurable[M.𝓕.predictable] H) (hb : IsLocallyBounded M.𝓕 M.P H) :
    IsLocalMartingale (M.holdingGain T i H) M.𝓕 Q :=
  have := hQ.1.isProb
  (isIntegralOperator_holdingGain hQ i hc hQ.1.ac hQ.1.ac').isLocalMartingale
    (isLocalMartingale_gain_of_mem_localPricingLaws hQ i hc) hH
    (hb.of_absolutelyContinuous hQ.1.ac)

variable {H : ι → ℝ≥0 × Ω → ℝ} (s : Finset ι)
  (hc : ∀ i ∈ s, ∀ ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
  (hH : ∀ i ∈ s, StronglyMeasurable[M.𝓕.predictable] (H i))
  (hb : ∀ i ∈ s, IsLocallyBounded M.𝓕 M.P (H i)) {C : ℝ}
  (hC : ∀ᵐ ω ∂M.P, ∀ t ≤ T, -C ≤ ∑ i ∈ s, M.holdingGain T i (H i) t ω)

include hc hH hb

/-- The total gain starts at `0`, almost surely. -/
private theorem sum_holdingGain_zero :
    (fun ω ↦ ∑ i ∈ s, M.holdingGain T i (H i) 0 ω) =ᵐ[Q] 0 := by
  have h : ∀ i ∈ s, ∀ᵐ ω ∂Q, M.holdingGain T i (H i) 0 ω = 0 := fun i hi ↦
    hQ.1.ac.ae_le ((isIntegralOperator_holdingGain hQ i (hc i hi) .rfl .rfl).zero_ae_eq
      (hH i hi) (hb i hi))
  filter_upwards [(ae_ball_iff s.countable_toSet).2 h] with ω h
  exact Finset.sum_eq_zero h

include hC

/-- **Gains bounded below are a supermartingale under every local pricing law**, for prices which
may jump. In particular they are integrable. The bound is needed up to the horizon only. -/
theorem supermartingale_sum_holdingGain :
    Supermartingale (fun t ω ↦ ∑ i ∈ s, M.holdingGain T i (H i) t ω) M.𝓕 Q := by
  have := hQ.1.isProb
  refine supermartingale_of_isLocalMartingale_of_le (b := -C)
    (isLocalMartingale_sum s fun i hi ↦
      isLocalMartingale_holdingGain hQ (hc i hi) (hH i hi) (hb i hi))
    (fun t ↦ Finset.stronglyMeasurable_fun_sum s fun i hi ↦ (isIntegralOperator_holdingGain hQ i
      (hc i hi) .rfl .rfl).adapted _ (hH i hi) (hb i hi) t)
    (sum_holdingGain_zero hQ s hc hH hb) ?_
  have h : ∀ i ∈ s, ∀ᵐ ω ∂M.P, ∀ t,
      M.holdingGain T i (H i) t ω = M.holdingGain T i (H i) (min t T) ω :=
    fun i hi ↦ holdingGain_min hQ i (hc i hi) (hH i hi) (hb i hi)
  filter_upwards [hQ.1.ac.ae_le hC, hQ.1.ac.ae_le ((ae_ball_iff s.countable_toSet).2 h)]
    with ω h1 h2 t
  rw [Finset.sum_congr rfl fun i hi ↦ h2 i hi t]
  exact h1 _ (min_le_right t T)

/-- Gains bounded below are integrable with nonpositive mean under every local pricing law, for
prices which may jump. -/
theorem integral_sum_holdingGain_nonpos (t : ℝ≥0) :
    Integrable (fun ω ↦ ∑ i ∈ s, M.holdingGain T i (H i) t ω) Q ∧
      ∫ ω, ∑ i ∈ s, M.holdingGain T i (H i) t ω ∂Q ≤ 0 :=
  have := hQ.1.isProb
  have h := supermartingale_sum_holdingGain hQ s hc hH hb hC
  ⟨h.integrable t, h.integral_nonpos_of_bot (sum_holdingGain_zero hQ s hc hH hb) t⟩

/-- **No arbitrage when prices jump.** Let the market have a finite law, a filtration complete for
it and a local pricing law, and let the deflated prices of finitely many assets be càdlàg on
`[0, T]`. A strategy of predictable, locally bounded holdings of these assets whose total gain stays
above a constant up to `T` and is nonnegative at `t` has the gain `0` at `t`, almost surely under
the law of the market. -/
theorem no_arbitrage_sum_holdingGain {t : ℝ≥0}
    (hpos : ∀ᵐ ω ∂M.P, 0 ≤ ∑ i ∈ s, M.holdingGain T i (H i) t ω) :
    ∀ᵐ ω ∂M.P, ∑ i ∈ s, M.holdingGain T i (H i) t ω = 0 :=
  have := hQ.1.isProb
  hQ.1.ac'.ae_le ((supermartingale_sum_holdingGain hQ s hc hH hb hC).ae_eq_zero_of_nonneg
    (sum_holdingGain_zero hQ s hc hH hb) (hQ.1.ac.ae_le hpos))

end Jumps

/-- **A position limit bounds the probability of a large gain or loss.** Let `Q` be a pricing
measure equivalent to the finite law of the market, let the deflated prices of all assets be càdlàg
on `[0, T]`, and let the filtration be complete for the law of the market. If a predictable holding
of asset `i`, with deflated price `D`, is at most `c` in absolute value, then its gain reaches the
level `r` in absolute value by the time `T` with `Q`-probability at most `2 c E_Q|D_T - D_0| / r`,
whatever the holding does. -/
theorem mul_measure_holdingGain_le [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hQ : M.IsPricingMeasure T Q) (hq : IsEquivProbMeasure M.P Q)
    (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω) (i : ι) {H : ℝ≥0 × Ω → ℝ}
    (hH : StronglyMeasurable[M.𝓕.predictable] H) {c : ℝ≥0} (hb : ∀ z, |H z| ≤ c) {r : ℝ≥0∞} :
    r * Q {ω | r ≤ supUpTo T (M.holdingGain T i H) ω}
      ≤ 2 * c * ∫⁻ ω, ‖M.deflated i T ω - M.deflated i 0 ω‖ₑ ∂Q := by
  have := hq.isProb
  have hl : Q ∈ M.localPricingLaws T := by
    refine hQ.mem_localPricingLaws_of_isCadlag (fun i ω ↦ ?_) hq
    have h := (hc i ω).comp_of_monotone_of_continuous (ψ := ((↑) : Icc 0 T → ℝ≥0))
      (Subtype.mono_coe _) continuous_subtype_val
    have e : (fun t ↦ M.deflated i (min t T) ω) ∘ ((↑) : Icc 0 T → ℝ≥0)
        = fun t : Icc 0 T ↦ M.deflated i t ω :=
      funext fun t ↦ by rw [Function.comp_apply, min_eq_left t.2.2]
    rwa [e] at h
  have hm : Martingale (M.priceGain T i) M.𝓕 Q := (hQ.martingale i).sub
    (martingale_const_fun M.𝓕 Q (M.stronglyAdapted_deflated i 0)
      (by simpa using (hQ.martingale i).integrable 0))
  simpa only [priceGain, min_self, zero_min, sub_self, sub_zero] using
    (isIntegralOperator_holdingGain hl i (hc i) hq.ac hq.ac').mul_measure_supUpTo_le hm
      (fun ω ↦ isCadlag_priceGain (hc i ω)) hH hb T (r := r)

/-! ### The delta hedge of an option when the price jumps -/

/-- The gain operator of an asset is the integral against the deflated price stopped at `T`, because
the integral does not see the starting value. -/
private lemma isIntegralOperator_holdingGain_stopped [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hQ : Q ∈ M.localPricingLaws T) (i : ι) {S : ℝ≥0 → Ω → ℝ}
    (hS : ∀ t ω, S t ω = M.deflated i (min t T) ω) (hSc : ∀ ω, IsCadlag (S · ω)) :
    StronglyAdapted M.𝓕 S ∧ IsIntegralOperator M.𝓕 M.P S (M.holdingGain T i) := by
  have hS' : S = fun t ω ↦ M.deflated i (min t T) ω := funext fun t ↦ funext fun ω ↦ hS t ω
  refine ⟨fun t ↦ ?_, (isIntegralOperator_holdingGain hQ i (fun ω ↦ by simpa only [hS'] using hSc ω)
    .rfl .rfl).iff_of_sub_zero.2 (.of_forall fun ω t ↦ by simp [priceGain, hS'])⟩
  rw [hS']
  exact (M.stronglyAdapted_deflated i _).mono (M.𝓕.mono (min_le_left t T))

section Assets

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
  (hQ : Q ∈ M.localPricingLaws T) (a : κ → ι) {S : κ → ℝ≥0 → Ω → ℝ}
  (hS : ∀ k t ω, S k t ω = M.deflated (a k) (min t T) ω) (hSc : ∀ k ω, IsCadlag (S k · ω))
  {D : Set (κ → ℝ)} (hD : IsOpen D) (hSD : ∀ t ω, (S · t ω) ∈ D ∧ leftVector S (t, ω) ∈ D)
  {v θ : ℝ × (κ → ℝ) → ℝ} {v_x : κ → ℝ × (κ → ℝ) → ℝ} {v_xx : κ → κ → ℝ × (κ → ℝ) → ℝ}
  (hv : HasC12On v θ v_x v_xx (Set.Icc 0 (T : ℝ) ×ˢ D))

include hQ hS hSc hD hSD hv

/-- **The gain of a delta-hedged option on finitely many assets when the prices jump.** Let the
market have a local pricing law, let its law be finite and its filtration complete, and let `S k` be
the deflated price of the asset `a k`, stopped at `T`. Let every path of `S` be càdlàg and stay,
with its left limits, in the open set `D`. Let the deflated option value `v (s, x)` be of class
`C^{1,2}` for `s` in `[0, T]` and `x` in `D`, with the derivative `θ` in the time and the
derivatives `v_x` and `v_xx` in the prices (`HasC12On`). Hold the option and sell
`∂ₖv (s, S_{s-})` units of each asset `a k`.
Then almost surely, for all `t ≤ T` at once, the gain of the position is
`∫₀ᵗ θ (s, S_s) ds + ½ ∑ₖₗ ∫ ∂ₖₗv (s, S_{s-}) d[Sₖ, Sₗ]ᶜ`
`+ ∑_{0 < s ≤ t} [v (s, S_s) - v (s, S_{s-}) - ∑ₖ ∂ₖv (s, S_{s-}) ΔSₖ]`,
and the sum over the jumps converges absolutely. Nothing is assumed about how `v` prices the option.
The holdings are written with the time `min s T`, because nothing is known about `v` after the
time `T`. -/
theorem value_sub_sum_holdingGain_ae_eq : ∀ᵐ ω ∂M.P, ∀ t ≤ T,
      Summable (fun s : Set.Ioc 0 t ↦ v ((s : ℝ≥0), (S · s ω)) - v ((s : ℝ≥0), leftVector S (s, ω))
        - ∑ k, v_x k ((s : ℝ≥0), leftVector S (s, ω))
          * (S k s ω - leftProcess (S k) (s, ω))) ∧
      v (t, (S · t ω)) - v (0, (S · 0 ω)) - ∑ k, M.holdingGain T (a k)
            (fun z ↦ v_x k ((min z.1 T : ℝ≥0), leftVector S z)) t ω
        = ∫ s in Set.Ioc 0 t, θ (s, (S · s ω)) ∂ItoIntegralL2.timeMeasure
          + (1 / 2) * ∑ k, ∑ l, stochInt M.𝓕 M.P (covariationContinuousPart
              (M.holdingGain T (a k)) (M.holdingGain T (a l)) (S k) (S l))
            (fun z ↦ v_xx k l ((min z.1 T : ℝ≥0), leftVector S z)) t ω
          + ∑' s : Set.Ioc 0 t, (v ((s : ℝ≥0), (S · s ω)) - v ((s : ℝ≥0), leftVector S (s, ω))
            - ∑ k, v_x k ((s : ℝ≥0), leftVector S (s, ω))
              * (S k s ω - leftProcess (S k) (s, ω))) := by
  have h (k : κ) := isIntegralOperator_holdingGain_stopped hQ (a k) (hS k) (hSc k)
  filter_upwards [ito_formula_cadlag_continuousPart (fun k ↦ (h k).2) (fun k ↦ (h k).1) hSc
    (fun k l ↦ isIntegralOperator_stochInt (exists_isIntegralOperator_covariationContinuousPart
      (h k).2 (h l).2 (h k).1 (hSc k) (h l).1 (hSc l))) hD hv hSD] with ω h1 t ht
  refine ⟨(h1 t ht).1, ?_⟩
  rw [(h1 t ht).2]
  ring

/-- **Jumps never hurt the holder of a hedged convex option on finitely many assets.** Under the
hypotheses of `value_sub_sum_holdingGain_ae_eq`, let the value be convex in the prices on `D`. Then
almost surely, for all `t ≤ T` at once, the gain of the option minus the gains of its delta hedge is
at least the theta and gamma part. -/
theorem theta_gamma_le_value_sub_sum_holdingGain
    (hconv : ∀ s ∈ Set.Icc 0 (T : ℝ), ConvexOn ℝ D fun y ↦ v (s, y)) : ∀ᵐ ω ∂M.P, ∀ t ≤ T,
      ∫ s in Set.Ioc 0 t, θ (s, (S · s ω)) ∂ItoIntegralL2.timeMeasure
          + (1 / 2) * ∑ k, ∑ l, stochInt M.𝓕 M.P (covariationContinuousPart
              (M.holdingGain T (a k)) (M.holdingGain T (a l)) (S k) (S l))
            (fun z ↦ v_xx k l ((min z.1 T : ℝ≥0), leftVector S z)) t ω
        ≤ v (t, (S · t ω)) - v (0, (S · 0 ω)) - ∑ k, M.holdingGain T (a k)
            (fun z ↦ v_x k ((min z.1 T : ℝ≥0), leftVector S z)) t ω := by
  filter_upwards [value_sub_sum_holdingGain_ae_eq hQ a hS hSc hD hSD hv] with ω h t ht
  refine (le_add_of_nonneg_right (tsum_nonneg fun s : Set.Ioc 0 t ↦ ?_)).trans_eq (h t ht).2.symm
  have hs : ((s : ℝ≥0) : ℝ) ∈ Set.Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (s.2.2.trans ht)⟩
  have hslice := hv.contDiffOn_slice hD hs
  have h1 := (hconv s hs).add_apply_sub_le_of_hasFDerivAt (hSD s ω).2 (hSD s ω).1
    ((hslice.1.contDiffAt (hD.mem_nhds (hSD s ω).2)).differentiableAt two_ne_zero).hasFDerivAt
  rw [fderiv_apply_eq_sum] at h1
  simp only [Pi.sub_apply, mul_comm (_ - _), hslice.2.1 _ _ (hSD s ω).2] at h1
  exact sub_nonneg.2 (le_sub_iff_add_le'.2 h1)

end Assets

/-- **The gain of a delta-hedged option when the price jumps.** Let the market have a local pricing
law, let its law be finite and its filtration complete, and let `S` be the deflated price of the
asset `i`, stopped at `T`. Let every path of `S` be càdlàg and stay, with its left limits, in the
open set `D`. For `s` in `[0, T]` and `x` in `D` let `θ`, `δ` and `γ` be the derivatives of the
deflated option value `v (s, x)` in time, in the price and twice in the price, all continuous in
both variables. Hold the option and sell `δ (s, S_{s-})` units of the asset. Then almost surely, for
all `t ≤ T` at once, the gain of the position is
`∫₀ᵗ θ (s, S_s) ds + ½ ∫ γ (s, S_{s-}) d[S, S]ᶜ`
`+ ∑_{0 < s ≤ t} [v (s, S_s) - v (s, S_{s-}) - δ (s, S_{s-}) ΔS_s]`:
the theta, the gamma for the continuous part of the quadratic variation, and at each jump the
distance between the option value and its tangent line. The sum over the jumps converges absolutely.
Nothing is assumed about how `v` prices the option. The holding is written with the time `min s T`,
because nothing is known about `v` after the time `T`. -/
theorem value_sub_holdingGain_ae_eq [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hQ : Q ∈ M.localPricingLaws T) (i : ι) {S : ℝ≥0 → Ω → ℝ}
    (hS : ∀ t ω, S t ω = M.deflated i (min t T) ω) (hSc : ∀ ω, IsCadlag (S · ω)) {D : Set ℝ}
    (hD : IsOpen D) (hSD : ∀ t ω, S t ω ∈ D ∧ leftProcess S (t, ω) ∈ D) {v θ δ γ : ℝ → ℝ → ℝ}
    (hθ : ∀ s ∈ Set.Ioo 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (v · x) (θ s x) s)
    (hδ : ∀ s ∈ Set.Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (v s) (δ s x) x)
    (hγ : ∀ s ∈ Set.Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (δ s) (γ s x) x)
    (hvc : ContinuousOn (Function.uncurry v) (Set.Icc 0 (T : ℝ) ×ˢ D))
    (hθc : ContinuousOn (Function.uncurry θ) (Set.Icc 0 (T : ℝ) ×ˢ D))
    (hδc : ContinuousOn (Function.uncurry δ) (Set.Icc 0 (T : ℝ) ×ˢ D))
    (hγc : ContinuousOn (Function.uncurry γ) (Set.Icc 0 (T : ℝ) ×ˢ D)) :
    ∀ᵐ ω ∂M.P, ∀ t ≤ T,
      Summable (fun s : Set.Ioc 0 t ↦ v (s : ℝ≥0) (S s ω) - v (s : ℝ≥0) (leftProcess S (s, ω))
        - δ (s : ℝ≥0) (leftProcess S (s, ω)) * (S s ω - leftProcess S (s, ω))) ∧
      v t (S t ω) - v 0 (S 0 ω)
          - M.holdingGain T i (fun z ↦ δ (min z.1 T : ℝ≥0) (leftProcess S z)) t ω
        = ∫ s in Set.Ioc 0 t, θ s (S s ω) ∂ItoIntegralL2.timeMeasure
          + (1 / 2) * stochInt M.𝓕 M.P
            (covariationContinuousPart (M.holdingGain T i) (M.holdingGain T i) S S)
            (fun z ↦ γ (min z.1 T : ℝ≥0) (leftProcess S z)) t ω
          + ∑' s : Set.Ioc 0 t, (v (s : ℝ≥0) (S s ω) - v (s : ℝ≥0) (leftProcess S (s, ω))
            - δ (s : ℝ≥0) (leftProcess S (s, ω)) * (S s ω - leftProcess S (s, ω))) := by
  obtain ⟨hSa, hI⟩ := isIntegralOperator_holdingGain_stopped hQ i hS hSc
  have hv : HasC12On (fun p : ℝ × (Unit → ℝ) ↦ v p.1 (p.2 ())) (fun p ↦ θ p.1 (p.2 ()))
      (fun _ p ↦ δ p.1 (p.2 ())) (fun _ _ p ↦ γ p.1 (p.2 ()))
      ((fun p ↦ (p.1, p.2 ())) ⁻¹' (Set.Icc 0 (T : ℝ) ×ˢ D)) :=
    HasC12On.of_scalar (f := v) (f_t := θ) (f_x := δ) (f_xx := γ)
      (fun p hp ↦ by
        rw [interior_prod_eq, interior_Icc, hD.interior_eq] at hp
        exact hθ p.1 hp.1 p.2 hp.2)
      (fun p hp ↦ hδ p.1 hp.1 p.2 hp.2) (fun p hp ↦ hγ p.1 hp.1 p.2 hp.2) hvc hθc hδc hγc
  filter_upwards [ito_formula_cadlag_time_real hI hSa hSc (isIntegralOperator_stochInt
    (exists_isIntegralOperator_covariationContinuousPart hI hI hSa hSc hSa hSc)) hD hv hSD]
    with ω h t ht
  refine ⟨(h t ht).1, ?_⟩
  rw [(h t ht).2]
  ring

/-- **Jumps never hurt the holder of a hedged convex option.** Under the hypotheses of
`value_sub_holdingGain_ae_eq`, let the value be convex in the price on `D`. Then almost surely, for
all `t ≤ T` at once, the gain of the option minus the gain of its delta hedge is at least the theta
and gamma part. -/
theorem theta_gamma_le_value_sub_holdingGain [IsFiniteMeasure M.P] [M.𝓕.IsComplete M.P]
    (hQ : Q ∈ M.localPricingLaws T) (i : ι) {S : ℝ≥0 → Ω → ℝ}
    (hS : ∀ t ω, S t ω = M.deflated i (min t T) ω) (hSc : ∀ ω, IsCadlag (S · ω)) {D : Set ℝ}
    (hD : IsOpen D) (hSD : ∀ t ω, S t ω ∈ D ∧ leftProcess S (t, ω) ∈ D) {v θ δ γ : ℝ → ℝ → ℝ}
    (hθ : ∀ s ∈ Set.Ioo 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (v · x) (θ s x) s)
    (hδ : ∀ s ∈ Set.Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (v s) (δ s x) x)
    (hγ : ∀ s ∈ Set.Icc 0 (T : ℝ), ∀ x ∈ D, HasDerivAt (δ s) (γ s x) x)
    (hvc : ContinuousOn (Function.uncurry v) (Set.Icc 0 (T : ℝ) ×ˢ D))
    (hθc : ContinuousOn (Function.uncurry θ) (Set.Icc 0 (T : ℝ) ×ˢ D))
    (hδc : ContinuousOn (Function.uncurry δ) (Set.Icc 0 (T : ℝ) ×ˢ D))
    (hγc : ContinuousOn (Function.uncurry γ) (Set.Icc 0 (T : ℝ) ×ˢ D))
    (hconv : ∀ s ∈ Set.Icc 0 (T : ℝ), ConvexOn ℝ D (v s)) : ∀ᵐ ω ∂M.P, ∀ t ≤ T,
      ∫ s in Set.Ioc 0 t, θ s (S s ω) ∂ItoIntegralL2.timeMeasure
          + (1 / 2) * stochInt M.𝓕 M.P
            (covariationContinuousPart (M.holdingGain T i) (M.holdingGain T i) S S)
            (fun z ↦ γ (min z.1 T : ℝ≥0) (leftProcess S z)) t ω
        ≤ v t (S t ω) - v 0 (S 0 ω)
          - M.holdingGain T i (fun z ↦ δ (min z.1 T : ℝ≥0) (leftProcess S z)) t ω := by
  filter_upwards [value_sub_holdingGain_ae_eq hQ i hS hSc hD hSD hθ hδ hγ hvc hθc hδc hγc]
    with ω h t ht
  refine (le_add_of_nonneg_right (tsum_nonneg fun s : Set.Ioc 0 t ↦ ?_)).trans_eq (h t ht).2.symm
  have hs : ((s : ℝ≥0) : ℝ) ∈ Set.Icc 0 (T : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (s.2.2.trans ht)⟩
  have h1 := (hconv s hs).add_deriv_mul_sub_le (hSD s ω).2 (hSD s ω).1 (hδ s hs _ (hSD s ω).2)
  linarith

/-! ### Gains built from the bracket, for continuous prices -/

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
    IsLocalMartingale (fun t ω ↦ ∑ i ∈ s, N i t ω) M.𝓕 Q :=
  isLocalMartingale_sum s fun i _ ↦ (hN i).isLocalMartingale

/-- **Gains bounded below are a supermartingale** under a local pricing law. -/
theorem supermartingale_integralGains {C : ℝ}
    (hb : ∀ᵐ ω ∂Q, ∀ t, -C ≤ ∑ i ∈ s, N i t ω) :
    Supermartingale (fun t ω ↦ ∑ i ∈ s, N i t ω) M.𝓕 Q :=
  supermartingale_of_isLocalMartingale_of_le (isLocalMartingale_integralGains s hI hN)
    (fun t ↦ Finset.stronglyMeasurable_fun_sum s fun i _ ↦ (hN i).adapted t)
    (.of_forall fun ω ↦ Finset.sum_eq_zero fun i _ ↦ (hN i).zero ω) hb

/-- Gains bounded below have nonpositive mean under a local pricing law. -/
theorem integral_integralGains_nonpos {C : ℝ}
    (hb : ∀ᵐ ω ∂Q, ∀ t, -C ≤ ∑ i ∈ s, N i t ω) (t : ℝ≥0) :
    ∫ ω, ∑ i ∈ s, N i t ω ∂Q ≤ 0 :=
  (supermartingale_integralGains s hI hN hb).integral_nonpos_of_bot
    (.of_forall fun ω ↦ Finset.sum_eq_zero fun i _ ↦ (hN i).zero ω) t

/-- **No arbitrage**: a gain which is bounded below along the way and nonnegative at `t`
vanishes at `t`. -/
theorem no_arbitrage_integralGains {C : ℝ}
    (hb : ∀ᵐ ω ∂Q, ∀ t, -C ≤ ∑ i ∈ s, N i t ω) (t : ℝ≥0)
    (hpos : ∀ᵐ ω ∂Q, 0 ≤ ∑ i ∈ s, N i t ω) : ∀ᵐ ω ∂Q, ∑ i ∈ s, N i t ω = 0 :=
  (supermartingale_integralGains s hI hN hb).ae_eq_zero_of_nonneg
    (.of_forall fun ω ↦ Finset.sum_eq_zero fun i _ ↦ (hN i).zero ω) hpos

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
