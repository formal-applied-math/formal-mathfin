/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.CallSettlement
public import MathFinLib.Pricing.SelfFinancingNumeraire

/-!
# Financing the continuous Black–Scholes call through expiry

The closed-horizon portfolio holds the usual stock delta and bank units
before expiry. At expiry it holds the payoff in the bank account. In bank
units the traded stock has zero drift, the bank account is one, and the
value process equals the initial premium plus the delta gain throughout
the horizon. In the currency market the same holdings mark to the settled call, and by the
change of numéraire they are self-financing there too.

## Main results

* `settledCallValue_continuousOn` includes the exercise date in the value path.
* `settledCall_isSelfFinancing_discounted` verifies the funded portfolio in bank units.
* `isSelfFinancing_itoMarket_iff_discounted` compares self-financing holdings in currency and in
  bank units, for any stock drift and any volatility, with a condition on the bank units.
* `isSelfFinancing_itoMarket_iff_discounted_of_ne_zero`: for `σ ≠ 0` the two notions are equivalent
  and no condition is left.
* `settledCall_isSelfFinancing` verifies the funded portfolio in currency.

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
    have hprod : ∀ᵐ z ∂(timeMeasureT T).prod Q, z ∈ {z : ℝ≥0 × Ω | z.1 < T} :=
      (Measure.quasiMeasurePreserving_fst (μ := timeMeasureT T) (ν := Q)).ae (ae_lt_timeMeasureT T)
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

/-- **Discounting in the Black–Scholes market.** Holdings are self-financing in the currency
market with stock drift `m` and bank rate `r` if and only if they are self-financing in units of
the bank account, where the stock has drift `m - r` and the account costs `1`, and the gain
`∫ ψ d(e^{rs})` of the account is integrable in time along almost every path. -/
theorem isSelfFinancing_itoMarket_iff_discounted (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    (S₀ m r σ : ℝ) {Δ ψ : ℝ≥0 → Ω → ℝ} :
    letI : IsProbabilityMeasure (market Q hBm S₀ m r σ).P := ‹IsProbabilityMeasure Q›
    letI : IsProbabilityMeasure (market Q hBm S₀ (m - r) 0 σ).P := ‹IsProbabilityMeasure Q›
    IsSelfFinancing (itoMarket hB hBm hBc T S₀ m r σ) Δ ψ ↔
      IsSelfFinancing (itoMarket hB hBm hBc T S₀ (m - r) 0 σ) Δ ψ ∧
        ∀ᵐ ω ∂Q, IntegrableOn (fun s ↦ ψ s ω * (r * Real.exp (r * s))) (Ioc 0 T)
          timeMeasure := by
  let : IsProbabilityMeasure (market Q hBm S₀ m r σ).P := ‹IsProbabilityMeasure Q›
  let : IsProbabilityMeasure (market Q hBm S₀ (m - r) 0 σ).P := ‹IsProbabilityMeasure Q›
  refine isSelfFinancing_deflated_iff (itoMarket hB hBm hBc T S₀ m r σ)
    (itoMarket hB hBm hBc T S₀ (m - r) 0 σ) rfl rfl
    (ae_of_all _ fun ω t _ ↦ (deflated_market Q hBm S₀ m r σ t ω).symm)
    (ae_of_all _ fun ω t _ ↦ by simp [market])
    (Real.exp_pos (-(|r| * T))) (C := Real.exp (|r| * T)) (ae_of_all _ fun ω t ht ↦ ?_)
  have h : |r * t| ≤ |r| * T := by
    rw [abs_mul, NNReal.abs_eq]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg r)
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1, Real.exp_le_exp.mpr (abs_le.mp h).2⟩

/-- With noise in the stock the bank units of self-financing holdings are integrable in time. The
diffusion `σ Δ S` of the stock position is square integrable, so `Δ S` is integrable in time along
almost every path. The bank units are the difference of the wealth, which is continuous, and
`Δ S`. -/
theorem integrableOn_bankUnits_of_isSelfFinancing (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    (S₀ m σ : ℝ) (hσ : σ ≠ 0) {Δ ψ : ℝ≥0 → Ω → ℝ} :
    letI : IsProbabilityMeasure (market Q hBm S₀ m 0 σ).P := ‹IsProbabilityMeasure Q›
    IsSelfFinancing (itoMarket hB hBm hBc T S₀ m 0 σ) Δ ψ →
      ∀ᵐ ω ∂Q, IntegrableOn (fun s ↦ ψ s ω) (Ioc 0 T) timeMeasure := by
  let : IsProbabilityMeasure (market Q hBm S₀ m 0 σ).P := ‹IsProbabilityMeasure Q›
  intro h
  let D := itoMarket hB hBm hBc T S₀ m 0 σ
  obtain ⟨-, _, _, -, hV⟩ := ((isSelfFinancing_iff_portfolio D).mp h).2.2
  have hsq : Integrable (fun z : ℝ≥0 × Ω ↦ (Δ z.1 z.2 * D.stockVol z.1 z.2) ^ 2)
      ((timeMeasureT T).prod Q) :=
    (memLp_of_memLp_trim (natFiltration hBm).predictable_le_prod h.stockVol_memLp).integrable_sq
  filter_upwards [hV.ae_continuousOn fun _ : Unit ↦ hBc, hsq.prod_left_ae] with ω h1 h2
  have hΔ : AEStronglyMeasurable (fun s ↦ Δ s ω) (timeMeasureT T) :=
    ((h.stock_predictable.mono (natFiltration hBm).predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable
  have hpos : Integrable (fun s ↦ Δ s ω * pathAssets S₀ m σ B () s ω) (timeMeasureT T) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (h2.const_mul (σ⁻¹ ^ 2)))
      (hΔ.mul (continuous_pathAssets hBc S₀ m σ ω).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
    have he : (Δ s ω * D.stockVol s ω) ^ 2
        = σ ^ 2 * (Δ s ω * pathAssets S₀ m σ B () s ω) ^ 2 := by
      change (Δ s ω * (σ * pathAssets S₀ m σ B () s ω)) ^ 2 = _
      ring
    simp only [Pi.add_apply, he]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hσ, one_pow, one_mul, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|Δ s ω * pathAssets S₀ m σ B () s ω| - 1),
      sq_abs (Δ s ω * pathAssets S₀ m σ B () s ω)]
  have h3 : ContinuousOn (fun t ↦ ψ t ω * (market Q hBm S₀ m 0 σ).numeraire t ω
      + Δ t ω * (market Q hBm S₀ m 0 σ).asset () t ω) (Icc 0 T) := by
    simpa [Fintype.sum_option] using h1
  have hval : Integrable (fun s ↦ ψ s ω * Real.exp (0 * s) + Δ s ω * pathAssets S₀ m σ B () s ω)
      (timeMeasureT T) := MathFinLib.ItoFormulaAdapted.integrableOn_Ioc_of_continuousOn h3
  exact (hval.sub hpos).congr (ae_of_all _ fun s ↦ by simp)

/-- **Discounting in the Black–Scholes market with noise.** For `σ ≠ 0`, holdings are self-financing
in the currency market with stock drift `m` and bank rate `r` if and only if they are self-financing
in units of the bank account, where the stock has drift `m - r` and the account costs `1`. The
condition on the bank units in `isSelfFinancing_itoMarket_iff_discounted` then holds by itself. For
`σ = 0` it does not, and the equivalence can fail. -/
theorem isSelfFinancing_itoMarket_iff_discounted_of_ne_zero (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (T : ℝ≥0)
    (S₀ m r σ : ℝ) (hσ : σ ≠ 0) {Δ ψ : ℝ≥0 → Ω → ℝ} :
    letI : IsProbabilityMeasure (market Q hBm S₀ m r σ).P := ‹IsProbabilityMeasure Q›
    letI : IsProbabilityMeasure (market Q hBm S₀ (m - r) 0 σ).P := ‹IsProbabilityMeasure Q›
    IsSelfFinancing (itoMarket hB hBm hBc T S₀ m r σ) Δ ψ ↔
      IsSelfFinancing (itoMarket hB hBm hBc T S₀ (m - r) 0 σ) Δ ψ := by
  refine (isSelfFinancing_itoMarket_iff_discounted hB hBm hBc T S₀ m r σ).trans
    (and_iff_left_of_imp fun h ↦ ?_)
  have hc : Continuous fun s : ℝ≥0 ↦ r * Real.exp (r * s) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ≥0) T)
    hc.continuousOn
  filter_upwards [integrableOn_bankUnits_of_isSelfFinancing hB hBm hBc T S₀ (m - r) σ hσ h]
    with ω hω
  exact (hω.bdd_mul hc.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
    hC s (Ioc_subset_Icc_self hs))).congr (ae_of_all _ fun s ↦ mul_comm _ _)

/-- The continuous call hedge, including the terminal bank settlement, is self-financing on the
full horizon in the currency market with stock drift and bank rate `r`: the change of numéraire
applied to `settledCall_isSelfFinancing_discounted`. -/
theorem settledCall_isSelfFinancing (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) :
    letI : IsProbabilityMeasure (market Q hBm S₀ r r σ).P := ‹IsProbabilityMeasure Q›
    IsSelfFinancing (itoMarket hB hBm hBc T S₀ r r σ)
      (settledCallShares K r σ S₀ T B) (settledCallBankUnits K r σ S₀ T B) := by
  let (m : ℝ) : IsProbabilityMeasure (market Q hBm S₀ m 0 σ).P := ‹IsProbabilityMeasure Q›
  have h : ∀ m : ℝ, m = 0 → IsSelfFinancing (itoMarket hB hBm hBc T S₀ m 0 σ)
      (settledCallShares K r σ S₀ T B) (settledCallBankUnits K r σ S₀ T B) := by
    rintro _ rfl
    exact settledCall_isSelfFinancing_discounted hB hBm hBc hT hS hK hσ
  exact (isSelfFinancing_itoMarket_iff_discounted_of_ne_zero hB hBm hBc T S₀ r r σ hσ.ne').mpr
    (h _ (sub_self r))

end MathFinLib.Contracts.BlackScholes
