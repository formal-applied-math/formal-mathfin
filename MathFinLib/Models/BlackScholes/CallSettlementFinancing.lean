/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.CallSettlement

/-!
# Financing the continuous Black–Scholes call through expiry

The closed-horizon portfolio holds the usual stock delta and bank units
before expiry. At expiry it holds the payoff in the bank account. In bank
units the traded stock has zero drift, the bank account is one, and the
value process equals the initial premium plus the delta gain throughout
the horizon. In the currency market the same holdings mark to the settled call.

## Main results

* `settledCallValue_continuousOn` includes the exercise date in the value path.
* `settledCall_isSelfFinancing_discounted` verifies the funded portfolio in bank units.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

European call, replication, self-financing strategy, delta hedging,
MSC 60H05, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Topology Set Filter
open MathFinLib.ContinuousMarket MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralProcessGeneral
open MathFinLib.FilteredIto.CommonContinuous MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
  {Q : Measure Ω} {S₀ K r σ : ℝ} {T : ℝ≥0}

omit mΩ in
/-- The discounted mark along a continuous stock path is continuous on the
whole trading horizon, using the contractual payoff at the terminal point. -/
theorem settledCallValue_continuousOn (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (ω : Ω) :
    ContinuousOn (fun t : ℝ≥0 ↦ Real.exp (-r * t) * settledCallValue K r σ S₀ T B t ω)
      (Icc 0 T) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · obtain ⟨v, htv, hv⟩ := exists_between hlt
    have hcont := (continuousOn_hedgeDelta_hedgeValue (r := r) hBc hS hK hσ hv ω).2
      t ⟨zero_le, htv.le⟩
    have hm : Icc (0 : ℝ≥0) v ∈ 𝓝[Icc 0 T] t :=
      mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds htv)) (fun _ h ↦ ⟨zero_le, h.le⟩)
    have hexp : ContinuousWithinAt (fun t : ℝ≥0 ↦ Real.exp (-r * t)) (Icc 0 T) t := by fun_prop
    refine (hexp.mul (hcont.mono_of_mem_nhdsWithin hm)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hm] with x hx
      exact congrArg (Real.exp (-r * x) * ·) (ite_eq_left (hx.2.trans_lt hv))
    · exact congrArg (Real.exp (-r * t) * ·) (ite_eq_left hlt)
  · rw [← Ico_union_right ht.1, continuousWithinAt_union]
    refine ⟨?_, continuousWithinAt_singleton⟩
    have hpre := tendsto_hedge_europeanCall_payoff (r := r) hK hσ hS t (hBc ω).continuousAt
    change Tendsto (fun v : ℝ≥0 ↦ Real.exp (-r * v) * settledCallValue K r σ S₀ t B v ω)
      (𝓝[Ico 0 t] t) (𝓝 (Real.exp (-r * t) * settledCallValue K r σ S₀ t B t ω))
    rw [discounted_settledCallValue_terminal]
    refine (hpre.mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ico 0 t)] with v hv
    have hspot : 0 < pathAssets S₀ r σ B () v ω := mul_pos hS (Real.exp_pos _)
    rw [settledCallValue, ite_eq_left hv.2, hedgeValue, neg_mul,
      bsCallPrice_eq_formula hspot hK hσ (sub_pos.2 (NNReal.coe_lt_coe.2 hv.2))]

variable [IsProbabilityMeasure Q]

/-- The continuous call hedge, including the terminal bank settlement, is self-financing
on the full horizon in the market measured in bank-account units. Its stock is the discounted
Black–Scholes stock with the original volatility and the bank asset is one. -/
theorem settledCall_isSelfFinancing_discounted (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) :
    let M := market Q hBm S₀ 0 0 σ
    letI : IsProbabilityMeasure M.P := ‹IsProbabilityMeasure Q›
    IsSelfFinancing (itoMarket hB hBm hBc T S₀ 0 0 σ)
      (settledCallShares K r σ S₀ T B) (settledCallBankUnits K r σ S₀ T B) := by
  let M := market Q hBm S₀ 0 0 σ
  let : IsProbabilityMeasure M.P := ‹IsProbabilityMeasure Q›
  let D := itoMarket hB hBm hBc T S₀ 0 0 σ
  let Δ := settledCallShares K r σ S₀ T B
  let θ := settledCallBankUnits K r σ S₀ T B
  let 𝓕 := natFiltration hBm
  have htime : Measurable[𝓕.predictable] (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) :=
    (isStronglyPredictable_deterministic hBm NNReal.continuous_coe).measurable
  have htset : MeasurableSet[𝓕.predictable] {z : ℝ≥0 × Ω | z.1 < T} := by
    rw [show {z : ℝ≥0 × Ω | z.1 < T} = {z : ℝ≥0 × Ω | (z.1 : ℝ) < (T : ℝ)} from by
      ext z
      exact NNReal.coe_lt_coe.symm]
    exact measurableSet_lt htime measurable_const
  have hΔ : IsStronglyPredictable 𝓕 Δ := by
    classical
    exact (hedgeDelta_isStronglyPredictable hBm hBc K r σ S₀ T).ite htset stronglyMeasurable_const
  have hstock := isStronglyPredictable_pathAssets hBm hBc S₀ r σ
  have hmark : IsStronglyPredictable 𝓕 (settledCallValue K r σ S₀ T B) := by
    classical
    have hp : IsStronglyPredictable 𝓕 (fun t ω ↦ max (pathAssets S₀ r σ B () t ω - K) 0) :=
      ((continuous_id.sub continuous_const).max continuous_const).comp_stronglyMeasurable hstock
    exact (hedgeValue_isStronglyPredictable hBm hBc K r σ S₀ T).ite htset hp
  have he : IsStronglyPredictable 𝓕 (fun t _ ↦ Real.exp (r * t)) :=
    isStronglyPredictable_deterministic hBm (by fun_prop)
  have hθ : IsStronglyPredictable 𝓕 θ := (hmark.sub (hΔ.mul hstock)).div he
  have hnonterminal : ∀ᵐ z ∂trimMeasureT (μ := Q) T 𝓕, z.1 < T := by
    have hpoint : timeMeasureT T {T} = 0 := le_antisymm
      ((Measure.restrict_le_self (s := Ioc 0 T) ({T} : Set ℝ≥0)).trans_eq
        (timeMeasure_singleton T)) bot_le
    have hlt : ∀ᵐ t ∂timeMeasureT T, t < T := by
      have hne : ∀ᵐ t ∂timeMeasureT T, t ≠ T := by rw [ae_iff]; simpa using hpoint
      filter_upwards [ae_restrict_mem (μ := timeMeasure)
        (measurableSet_Ioc (a := 0) (b := T)), hne] with t ht hne
      exact ht.2.lt_of_ne hne
    have hprod : ∀ᵐ z ∂(timeMeasureT T).prod Q, z ∈ {z : ℝ≥0 × Ω | z.1 < T} :=
      (Measure.quasiMeasurePreserving_fst (μ := timeMeasureT T) (ν := Q)).ae hlt
    exact ae_trimMeasureT_of_ae_prod T 𝓕 htset hprod
  let F := deltaHedgeLp hB hBm hBc T K r σ S₀ T
  have hF : ⇑F =ᵐ[trimMeasureT (μ := Q) T 𝓕]
      Function.uncurry (fun t ω ↦ Δ t ω * D.stockVol t ω) := by
    filter_upwards [deltaHedgeLp_ae_eq hB hBm hBc T K r σ S₀ T, hnonterminal] with z hz ht
    rw [hz]
    change deltaHedgeIntegrand K r σ S₀ T z.1 (B z.1 z.2) =
      settledCallShares K r σ S₀ T B z.1 z.2 * (σ * pathAssets S₀ 0 σ B () z.1 z.2)
    rw [settledCallShares, ite_eq_left ht, deltaHedgeIntegrand_eq_hedgeDelta_mul]
  have hL : MemLp (Function.uncurry fun t ω ↦ Δ t ω * D.stockVol t ω) 2
      (trimMeasureT (μ := Q) T 𝓕) := (Lp.memLp F).ae_eq hF
  have hLF : hL.toLp _ = F := Lp.ext (hL.coeFn_toLp.trans hF.symm)
  have hv (t : ℝ≥0) (ω : Ω) :
      portfolioValue M Δ θ t ω = Real.exp (-r * t) * settledCallValue K r σ S₀ T B t ω := by
    have hs := exp_neg_mul_pathAssets (B := B) S₀ r σ t ω
    have hexp : Real.exp (-r * t) = (Real.exp (r * t))⁻¹ := by rw [neg_mul, Real.exp_neg]
    change Δ t ω * pathAssets S₀ 0 σ B () t ω + θ t ω * Real.exp (0 * t) = _
    rw [← hs, hexp, zero_mul, Real.exp_zero, mul_one]
    unfold θ settledCallBankUnits
    ring
  have hleft : ∀ᵐ ω ∂Q, ContinuousOn (fun t ↦ portfolioValue M Δ θ t ω) (Icc 0 T) :=
    ae_of_all _ fun ω ↦ (settledCallValue_continuousOn (r := r) hBc hS hK hσ ω).congr
      (fun t _ ↦ hv t ω)
  have hright : ∀ᵐ ω ∂Q, ContinuousOn
      (fun t : ℝ≥0 ↦ bsCallPrice K r σ S₀ T + itoContinuousMod T hBm F t ω) (Icc 0 T) :=
    (itoContinuousMod_continuousOn (hB.isFilteredPreBrownian hBm) T hBm hBc F).mono
      (fun _ hc ↦ continuousOn_const.add hc)
  have hrep := MathFinLib.FilteredIto.ae_forall_eq_of_continuousOn T hleft hright
    (fun t ht ↦ by
      filter_upwards [discounted_settledCallValue_eq (r := r) hB hBm hBc hT hS hK hσ ht,
        itoContinuousMod_modification (hB.isFilteredPreBrownian hBm) T hBm hBc F ht] with ω h₁ h₂
      exact (hv t ω).trans (h₁.trans (congrArg (bsCallPrice K r σ S₀ T + ·) h₂.symm)))
  have hzero := itoContinuousMod_modification (hB.isFilteredPreBrownian hBm) T hBm hBc F zero_le
  refine ⟨hΔ, hθ, ae_of_all _ fun ω ↦ ?_, ae_of_all _ fun ω ↦ ?_, hL, ?_⟩
  · change IntegrableOn (fun t ↦ Δ t ω * (0 * pathAssets S₀ 0 σ B () t ω)) _ _
    simp
  · change IntegrableOn (fun t ↦ θ t ω * (0 * Real.exp (0 * t))) _ _
    simp
  · filter_upwards [hrep, hzero, Lp.coeFn_zero ℝ 2 Q] with ω hw h0 hz t ht
    have h0 : itoContinuousMod T hBm F 0 ω = 0 := h0.trans <|
      (congrArg (fun X : Lp ℝ 2 Q ↦ X ω) (itoProcessCLM_zero_time hB T hBm F)).trans hz
    have hi : portfolioValue M Δ θ 0 ω = bsCallPrice K r σ S₀ T :=
      (hw 0 zero_le).trans ((congrArg (bsCallPrice K r σ S₀ T + ·) h0).trans (add_zero _))
    have hs : D.stockGain Δ hL t ω = itoContinuousMod T hBm F t ω := by
      change (∫ s in Ioc 0 t, Δ s ω * (0 * pathAssets S₀ 0 σ B () s ω) ∂timeMeasure) +
        itoContinuousMod T hBm (hL.toLp _) t ω = _
      simp [hLF]
    have hb : D.bankGain θ t ω = 0 := by
      change ∫ s in Ioc 0 t, θ s ω * (0 * Real.exp (0 * s)) ∂timeMeasure = 0
      simp
    change portfolioValue M Δ θ t ω =
      portfolioValue M Δ θ 0 ω + D.stockGain Δ hL t ω + D.bankGain θ t ω
    rw [hw t ht, hi, hs, hb, add_zero]

end MathFinLib.Contracts.BlackScholes
