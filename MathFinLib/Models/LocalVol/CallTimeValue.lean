/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Models.LocalVol.MarketCallSurface
public import MathFinLib.Probability.Martingales.LocalTime.ItoTanaka
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# The time value of a call is half the mean local time at the strike

Let the forward price `F` be a continuous martingale under a pricing measure, with the local time
`L`, and let `C (T, K) = E (F_T - K)⁺` be the call surface (`Dupire.callSurface`). Tanaka's formula
gives

`C (T, K) - C (0, K) = ½ E L^K_T`.

The left side is the time value of the call: its price above the mean `E (F_0 - K)⁺` of the
intrinsic value. So a call has time value only through the local time of the price at the strike.
Dupire's equation in the module
`Models/LocalVol/Dupire` is the statement on the derivative in `T`, tested against smooth functions
of the strike; the equation here holds at every strike, for every continuous martingale, and needs
no volatility.

**The stop-loss start-gain strategy** holds one unit forward while `F > K` and nothing while
`F ≤ K`, and starts with the intrinsic value `(F_0 - K)⁺`. Its value is short of the payoff
`(F_T - K)⁺` by `½ L^K_T`, and the mean of the shortfall is the time value.

**Convex payoffs.** For two laws with the same mass and mean, the difference of the means of a
convex payoff is the integral of the differences of the call prices against the second derivative
measure of the payoff. In particular the time value `E f (F_T) - E f (F_0)` of a convex payoff `f`
with `f (F_T)` integrable is the integral of the time values of the calls against the second
derivative measure of `f`. This is an identity of means, the expected form of the static replication
by calls; `f` need not be differentiable.

**In a market** with unit numéraire, a continuous asset and a pricing measure `Q` up to `T`, the
price of the call less the mean of its intrinsic value is half the mean local time at the strike of
the asset frozen at `T`.

Prices are forward prices: there is no interest. The measure is finite and the filtration complete.

## Main definitions

* `Dupire.stopLossWealth`: the wealth of the stop-loss start-gain strategy.

## Main results

* `Dupire.callSurface_sub_eq_integral_localTime`: `C (T, K) - C (0, K) = ½ E L^K_T`.
* `Dupire.payoff_sub_stopLossWealth`: the strategy is short of the payoff by `½ L^K_t`.
* `Dupire.integral_payoff_sub_stopLossWealth`: the mean of the shortfall is the time value.
* `Dupire.integral_convex_sub_integral_convex`: the difference of the means of a convex payoff
  under two laws with the same mass and mean, by the call prices.
* `Dupire.integral_convex_sub_eq`: the time value of a convex payoff.
* `Market.IsPricingMeasure.exists_isLocalTime`: the asset of a market, frozen at `T`, has a local
  time.
* `Market.IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime`: the time value of a call
  in a market.

## References

* [P. Carr and R. Jarrow, *The stop-loss start-gain paradox and option valuation: a new
  decomposition into intrinsic and time value*][CarrJarrow1990]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  chapter 3
* [P. Carr and D. Madan, *Towards a theory of volatility trading*][CarrMadan1998], for convex payoffs
  as mixtures of calls

## Tags

call option, time value, intrinsic value, local time, Tanaka's formula, stop-loss start-gain
strategy, static replication, MSC 91G20, MSC 60H05, MSC 60J55, JEL G13
-/

@[expose] public section

namespace MathFinLib.Dupire

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {F : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}

/-- The wealth of the **stop-loss start-gain strategy**: the intrinsic value `(F_0 - K)⁺` at time
zero and the gains from one unit forward while the price `F` is above the strike `K`. -/
noncomputable def stopLossWealth (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (F : ℝ≥0 → Ω → ℝ) (K : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (F 0 ω - K) 0 + stochInt 𝓕 P F ({z | K < F z.1 z.2}.indicator 1) t ω

/-- **The shortfall of the stop-loss start-gain strategy is one half of the local time at the
strike**, for every price with a local time. -/
theorem payoff_sub_stopLossWealth (h : IsLocalTime 𝓕 P F L) (K : ℝ) :
    ∀ᵐ ω ∂P, ∀ t, max (F t ω - K) 0 - stopLossWealth 𝓕 P F K t ω = L K t ω / 2 := by
  filter_upwards [h.tanaka K] with ω hω t
  rw [hω t, stopLossWealth]
  ring

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **The time value of a call is half the mean local time at the strike**: for a continuous
martingale `F` with the local time `L`, a finite measure and a complete filtration,
`C (T, K) - C (0, K) = ½ E L^K_T`. -/
theorem callSurface_sub_eq_integral_localTime (h : IsLocalTime 𝓕 P F L) (hF : Martingale F 𝓕 P)
    (hFc : ∀ ω, Continuous (F · ω)) (T : ℝ≥0) (K : ℝ) :
    callSurface P F T K - callSurface P F 0 K = (∫ ω, L K T ω ∂P) / 2 := by
  rw [(h.integral_eq_of_martingale hF hFc K T).2]
  simp only [callSurface, Real.toNNReal_coe, Real.toNNReal_zero]
  ring

/-- **The mean shortfall of the stop-loss start-gain strategy is the time value of the call**, for a
continuous martingale `F`, a finite measure and a complete filtration. -/
theorem integral_payoff_sub_stopLossWealth (hF : Martingale F 𝓕 P)
    (hFc : ∀ ω, Continuous (F · ω)) (T : ℝ≥0) (K : ℝ) :
    ∫ ω, (max (F T ω - K) 0 - stopLossWealth 𝓕 P F K T ω) ∂P
      = callSurface P F T K - callSurface P F 0 K := by
  have hc (ω : Ω) := (hFc ω).isCadlag
  obtain ⟨L, hL, -⟩ := (isSemimartingale_of_isLocalMartingale (.of_prop ⟨hF, hc⟩)
    hF.stronglyAdapted hc).exists_isLocalTime hFc
  rw [callSurface_sub_eq_integral_localTime hL hF hFc, ← integral_div]
  exact integral_congr_ae ((payoff_sub_stopLossWealth hL K).mono fun ω hω ↦ hω T)

/-- The payoff at the strike `K` of the option that is out of the money at the price `0`: the
call for `K ≥ 0` and the put for `K < 0`. -/
private noncomputable def outPayoff (K x : ℝ) : ℝ := if 0 ≤ K then max (x - K) 0 else max (K - x) 0

private theorem outPayoff_nonneg (K x : ℝ) : 0 ≤ outPayoff K x := by
  unfold outPayoff
  split_ifs <;> exact le_max_right _ _

private theorem measurable_outPayoff : Measurable fun p : ℝ × ℝ ↦ outPayoff p.1 p.2 :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (by fun_prop) (by fun_prop)

/-- A convex function less its tangent at `0` is a mixture of out-of-the-money options. -/
private theorem integral_outPayoff {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (x : ℝ) :
    Integrable (fun K ↦ outPayoff K x) hf.secondDerivMeasure ∧
      ∫ K, outPayoff K x ∂hf.secondDerivMeasure
        = f x - f 0 - derivWithin f (Iio 0) 0 * x := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, |x| < R := ⟨|x| + 1, lt_add_one _⟩
  have hR0 : 0 < R := (abs_nonneg x).trans_lt hR
  obtain ⟨hxl, hxr⟩ := abs_lt.1 hR
  set ν := hf.secondDerivMeasure.restrict (Ico (-R) R) with hν
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.2 ((measure_mono Ico_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top).ne
  have hzero (K : ℝ) (hK : K ∉ Ico (-R) R) : outPayoff K x = 0 := by
    rw [mem_Ico, not_and_or, not_le, not_lt] at hK
    unfold outPayoff
    rcases hK with h | h
    · rw [ite_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [ite_eq_left (by linarith), max_eq_right (by linarith)]
  have hm (y : ℝ) : Measurable fun K ↦ outPayoff K y :=
    measurable_outPayoff.comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun K ↦ outPayoff K x) ν := by
    refine Integrable.of_bound (C := 2 * R) (hm x).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with K hK
    rw [Real.norm_of_nonneg (outPayoff_nonneg K x)]
    unfold outPayoff
    split_ifs <;> exact max_le (by linarith [hK.1, hK.2]) (by linarith)
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hi hzero, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← hν]
  have hlip (y : ℝ) : Integrable (fun K ↦ max (y - K) 0 - max (0 - K) 0) ν := by
    refine Integrable.of_bound (C := |y - 0|) (by fun_prop) (.of_forall fun K ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right]
  have hind : Integrable ((Iio (0 : ℝ)).indicator fun _ ↦ x) ν :=
    (integrable_const x).indicator measurableSet_Iio
  have hsplit (K : ℝ) : outPayoff K x
      = (max (x - K) 0 - max (0 - K) 0) - (Iio (0 : ℝ)).indicator (fun _ ↦ x) K := by
    unfold outPayoff
    rcases le_or_gt 0 K with h | h
    · rw [ite_eq_left h, indicator_of_notMem (show K ∉ Iio (0 : ℝ) from not_lt.2 h),
        max_eq_right (show 0 - K ≤ 0 by linarith), sub_zero, sub_zero]
    · rw [ite_eq_right (not_le.2 h), indicator_of_mem (show K ∈ Iio (0 : ℝ) from h),
        max_eq_left (show 0 ≤ 0 - K by linarith)]
      rcases le_total x K with h' | h'
      · rw [max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h')]
        ring
      · rw [max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h')]
        ring
  have hmass (u : ℝ) (hl : -R ≤ u) (hr : u ≤ R) :
      ν.real (Iio u) = derivWithin f (Iio u) u - derivWithin f (Iio (-R)) (-R) := by
    have h1 : Iio u ∩ Ico (-R) R = Ico (-R) u := by
      rw [inter_comm, Ico_inter_Iio, min_eq_right hr]
    rw [measureReal_def, hν, Measure.restrict_apply measurableSet_Iio, h1,
      hf.secondDerivMeasure_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 (hf.monotone_leftDeriv hl))]
  have hsub : ∫ u in (0 : ℝ)..x, ν.real (Iio u)
      = f x - f 0 - x * derivWithin f (Iio (-R)) (-R) := by
    have h1 : EqOn (fun u ↦ ν.real (Iio u))
        (fun u ↦ derivWithin f (Iio u) u - derivWithin f (Iio (-R)) (-R)) (uIcc 0 x) := by
      intro u hu
      have h2 : u ∈ Icc (-R) R :=
        ordConnected_Icc.uIcc_subset ⟨by linarith, hR0.le⟩ ⟨hxl.le, hxr.le⟩ hu
      exact hmass u h2.1 h2.2
    rw [intervalIntegral.integral_congr h1,
      intervalIntegral.integral_sub hf.monotone_leftDeriv.intervalIntegrable
        intervalIntegrable_const,
      ← hf.sub_eq_integral_leftDeriv isOpen_univ (mem_univ 0) (mem_univ x),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp only [hsplit]
  rw [integral_sub (hlip x) hind, integral_max_sub_max_eq, hsub,
    integral_indicator_const x measurableSet_Iio, hmass 0 (by linarith) hR0.le, smul_eq_mul]
  ring

/-- The mean of a convex function under one law, as a mixture of the means of the out-of-the-money
options. -/
private theorem integral_integral_outPayoff {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h1 : Integrable (fun x ↦ x) μ) {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hfi : Integrable f μ) :
    Integrable (fun K ↦ ∫ x, outPayoff K x ∂μ) hf.secondDerivMeasure ∧
      ∫ K, ∫ x, outPayoff K x ∂μ ∂hf.secondDerivMeasure
        = ∫ x, f x ∂μ - f 0 * μ.real univ - derivWithin f (Iio 0) 0 * ∫ x, x ∂μ := by
  have hfi' : Integrable (fun x ↦ f x - f 0) μ := hfi.sub (integrable_const _)
  have hg : Integrable (fun x ↦ f x - f 0 - derivWithin f (Iio 0) 0 * x) μ :=
    hfi'.sub (h1.const_mul _)
  have hp : Integrable (fun p : ℝ × ℝ ↦ outPayoff p.2 p.1) (μ.prod hf.secondDerivMeasure) := by
    refine (integrable_prod_iff
      (measurable_outPayoff.comp measurable_swap).aestronglyMeasurable).2
      ⟨.of_forall fun x ↦ (integral_outPayoff hf x).1, hg.congr (.of_forall fun x ↦ ?_)⟩
    change _ = ∫ K, ‖outPayoff K x‖ ∂hf.secondDerivMeasure
    simp only [Real.norm_of_nonneg (outPayoff_nonneg _ _), (integral_outPayoff hf x).2]
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun x K ↦ outPayoff K x) hp]
  simp only [(integral_outPayoff hf _).2]
  rw [integral_sub hfi' (h1.const_mul _), integral_sub hfi (integrable_const _),
    integral_const, integral_const_mul, smul_eq_mul, mul_comm (μ.real univ)]

/-- **The difference of the means of a convex payoff under two laws with the same mass and mean**
is the integral of the differences of the call prices against the second derivative measure of the
payoff: `∫ f dν - ∫ f dμ = ∫ (C_ν (K) - C_μ (K)) f'' (dK)`, where `C (K)` is the integral of
`(x - K)⁺`. The measures are finite, with finite first moments, and `f` is integrable under
both. -/
theorem integral_convex_sub_integral_convex {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : Integrable (fun x ↦ x) μ) (hν : Integrable (fun x ↦ x) ν)
    (hmass : μ.real univ = ν.real univ) (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    Integrable (fun K ↦ ∫ x, max (x - K) 0 ∂ν - ∫ x, max (x - K) 0 ∂μ) hf.secondDerivMeasure ∧
      ∫ x, f x ∂ν - ∫ x, f x ∂μ
        = ∫ K, (∫ x, max (x - K) 0 ∂ν - ∫ x, max (x - K) 0 ∂μ) ∂hf.secondDerivMeasure := by
  have hcall {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : Integrable (fun x ↦ x) ρ) (K : ℝ) :
      ∫ x, outPayoff K x ∂ρ = ∫ x, max (x - K) 0 ∂ρ
        - (if 0 ≤ K then 0 else ∫ x, x ∂ρ - ρ.real univ * K) := by
    have hi : Integrable (fun x ↦ max (x - K) 0) ρ := (hρ.sub (integrable_const K)).pos_part
    split_ifs with h
    · simp only [outPayoff, ite_eq_left h, sub_zero]
    · have e (x : ℝ) : outPayoff K x = max (x - K) 0 - (x - K) := by
        rw [outPayoff, ite_eq_right h]
        rcases le_total x K with h' | h'
        · rw [max_eq_left (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h')]
          ring
        · rw [max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h')]
          ring
      have hx : Integrable (fun x ↦ x - K) ρ := hρ.sub (integrable_const K)
      simp only [e]
      rw [integral_sub hi hx, integral_sub hρ (integrable_const K), integral_const, smul_eq_mul]
  have hdiff : (fun K ↦ ∫ x, max (x - K) 0 ∂ν - ∫ x, max (x - K) 0 ∂μ)
      = fun K ↦ ∫ x, outPayoff K x ∂ν - ∫ x, outPayoff K x ∂μ := by
    funext K
    rw [hcall hν, hcall hμ, hmass, hmean]
    ring
  obtain ⟨hi1, he1⟩ := integral_integral_outPayoff hμ hf hfμ
  obtain ⟨hi2, he2⟩ := integral_integral_outPayoff hν hf hfν
  rw [hdiff]
  refine ⟨hi2.sub hi1, ?_⟩
  rw [integral_sub hi2 hi1, he1, he2, hmass, hmean]
  ring

omit [𝓕.IsComplete P] in
/-- **The time value of a convex payoff** is the integral of the time values of the calls against
its second derivative measure: for a martingale `F`, a finite measure and a convex `f` with
`f (F_T)` integrable, `E f (F_T) - E f (F_0) = ∫ (C (T, K) - C (0, K)) f'' (dK)`. -/
theorem integral_convex_sub_eq (hF : Martingale F 𝓕 P) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) {T : ℝ≥0} (hi : Integrable (fun ω ↦ f (F T ω)) P) :
    Integrable (fun K ↦ callSurface P F T K - callSurface P F 0 K) hf.secondDerivMeasure ∧
      ∫ ω, f (F T ω) ∂P - ∫ ω, f (F 0 ω) ∂P
        = ∫ K, (callSurface P F T K - callSurface P F 0 K) ∂hf.secondDerivMeasure := by
  have hfc : Continuous f :=
    continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hm (t : ℝ≥0) : AEMeasurable (F t) P := (hF.integrable t).aemeasurable
  have h0 : F 0 =ᵐ[P] P[F T | 𝓕 0] := (hF.condExp_ae_eq zero_le).symm
  have hi0 : Integrable (fun ω ↦ f (F 0 ω)) P := by
    have hlow (x : ℝ) : f 0 + derivWithin f (Iio 0) 0 * x ≤ f x := by
      have := integral_nonneg (μ := hf.secondDerivMeasure) (f := fun K ↦ outPayoff K x)
        fun K ↦ outPayoff_nonneg K x
      rw [(integral_outPayoff hf x).2] at this
      linarith
    refine integrable_of_le_of_le (hfc.comp_aestronglyMeasurable (hF.integrable 0).1)
      (g₁ := fun ω ↦ f 0 + derivWithin f (Iio 0) 0 * F 0 ω)
      (g₂ := P[fun ω ↦ f (F T ω) | 𝓕 0]) (.of_forall fun ω ↦ hlow _) ?_
      ((integrable_const _).add ((hF.integrable 0).const_mul _)) integrable_condExp
    filter_upwards [hf.map_condExp_le_univ (𝓕.le 0) hfc.lowerSemicontinuous (hF.integrable T) hi,
      h0] with ω h1 h2
    rw [h2]
    exact h1
  have hmap (t : ℝ≥0) (g : ℝ → ℝ) (hg : Continuous g) :
      ∫ x, g x ∂P.map (F t) = ∫ ω, g (F t ω) ∂P :=
    integral_map (hm t) hg.aestronglyMeasurable
  have hint (t : ℝ≥0) (g : ℝ → ℝ) (hg : Continuous g) (h : Integrable (fun ω ↦ g (F t ω)) P) :
      Integrable g (P.map (F t)) :=
    (integrable_map_measure hg.aestronglyMeasurable (hm t)).2 h
  have hmass : (P.map (F 0)).real univ = (P.map (F T)).real univ := by
    simp only [measureReal_def, Measure.map_apply_of_aemeasurable (hm _) MeasurableSet.univ,
      preimage_univ]
  have hmean : ∫ x, x ∂P.map (F 0) = ∫ x, x ∂P.map (F T) := by
    rw [hmap 0 (fun x ↦ x) continuous_id, hmap T (fun x ↦ x) continuous_id, integral_congr_ae h0,
      integral_condExp (𝓕.le 0)]
  have h := integral_convex_sub_integral_convex (hint 0 (fun x ↦ x) continuous_id (hF.integrable 0))
    (hint T (fun x ↦ x) continuous_id (hF.integrable T)) hmass hmean hf (hint 0 f hfc hi0)
    (hint T f hfc hi)
  have hc (t : ℝ≥0) (K : ℝ) : ∫ x, max (x - K) 0 ∂P.map (F t) = callSurface P F t K := by
    rw [hmap t (fun x ↦ max (x - K) 0) (by fun_prop)]
    simp only [callSurface, Real.toNNReal_coe]
  simp only [hc] at h
  rw [hmap T f hfc, hmap 0 f hfc] at h
  exact h

end MathFinLib.Dupire

namespace MathFinLib.Market

open MeasureTheory ProbabilityTheory Contracts
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {M : Market Unit Ω} {T : ℝ≥0} {Q : Measure Ω}

/-- With unit numéraire the asset frozen at `T` is a martingale. -/
private theorem IsPricingMeasure.martingale_frozen (hQ : M.IsPricingMeasure T Q)
    (hN : M.IsMoneyMarket 0) : Martingale (fun t ↦ M.asset () (min t T)) M.𝓕 Q := by
  have e : M.deflated () = M.asset () := by
    ext t ω
    simp [deflated, hN.numeraire_eq]
  simpa only [e] using hQ.martingale ()

/-- In a market with unit numéraire and a continuous asset, the asset frozen at `T` has a local time
under every pricing measure up to `T` for which the filtration is complete. -/
theorem IsPricingMeasure.exists_isLocalTime (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0)
    [M.𝓕.IsComplete Q] (hSc : ∀ ω, Continuous (M.asset () · ω)) :
    ∃ L, IsLocalTime M.𝓕 Q (fun t ↦ M.asset () (min t T)) L := by
  have := hQ.isProb
  have hS := hQ.martingale_frozen hN
  have hc (ω : Ω) : Continuous fun t ↦ M.asset () (min t T) ω :=
    (hSc ω).comp (continuous_id.min continuous_const)
  obtain ⟨L, hL, -⟩ := (isSemimartingale_of_isLocalMartingale
    (.of_prop ⟨hS, fun ω ↦ (hc ω).isCadlag⟩) hS.stronglyAdapted
      fun ω ↦ (hc ω).isCadlag).exists_isLocalTime hc
  exact ⟨L, hL⟩

/-- **The time value of a call in a market.** In a market with unit numéraire and a continuous
asset, let `Q` be a pricing measure up to `T` for which the filtration is complete, and let `L` be
the local time under `Q` of the asset frozen at `T`. Then `L^K_T` is integrable, and the price of
the call with the strike `K` and the maturity `T`, less the mean of the intrinsic value
`(S_0 - K)⁺`, is `½ E_Q L^K_T`. -/
theorem IsPricingMeasure.price_europeanCall_sub_eq_integral_localTime
    (hQ : M.IsPricingMeasure T Q) (hN : M.IsMoneyMarket 0) [M.𝓕.IsComplete Q]
    (hSc : ∀ ω, Continuous (M.asset () · ω)) {L : ℝ → ℝ≥0 → Ω → ℝ}
    (h : IsLocalTime M.𝓕 Q (fun t ↦ M.asset () (min t T)) L) (K : ℝ) :
    Integrable (L K T) Q ∧ M.price Q (europeanCall K T) - ∫ ω, max (M.asset () 0 ω - K) 0 ∂Q
      = (∫ ω, L K T ω ∂Q) / 2 := by
  have := hQ.isProb
  have hS := hQ.martingale_frozen hN
  have hc (ω : Ω) : Continuous fun t ↦ M.asset () (min t T) ω :=
    (hSc ω).comp (continuous_id.min continuous_const)
  refine ⟨(h.integral_eq_of_martingale hS hc K T).1, ?_⟩
  rw [price_europeanCall_eq_callSurface hN,
    ← Dupire.callSurface_sub_eq_integral_localTime h hS hc T K]
  simp [Dupire.callSurface]

end MathFinLib.Market
