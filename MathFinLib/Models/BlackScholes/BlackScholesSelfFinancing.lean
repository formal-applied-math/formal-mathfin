/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Huishu Xue
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesItoMarket
public import MathFinLib.Models.ModelFree.PriceBounds

/-!
# The self-financing Black–Scholes delta hedge

Write `V_t = C(t, S_t)` and `Δ_t = Φ(d₁(S_t, T − t))`. The hedge holds `Δ_t` shares and
`(V_t − Δ_t S_t) / e^{rt}` bank units. On every horizon strictly before maturity, the holdings
are predictable and the marked portfolio value is the call formula. Applying the product rule to
the discounted replication identity and the finite-variation factor `e^{rt}` gives
`dV = rV dt + Δ σS dB`. Splitting the drift between the shares and the bank account identifies
the gains of the two holdings.

## Main definitions

* `hedgeDelta`, `hedgeValue`, `hedgeBank`: the share holding, the marked call value and the cash
  invested in the bank.
* `hedgeBankUnits`: the bank holding in units of its account.

## Main results

* `europeanCall_selfFinancing`: the undiscounted gain equation on each pre-maturity horizon,
  written in cash and the localized Brownian integral.
* `europeanCall_isSelfFinancing`: the holdings define a self-financing strategy on the
  Black–Scholes market, with gains given by its actual stock and bank dynamics.
* `portfolioValue_hedge_div_numeraire_nonneg`, `europeanCall_hedge_admissible`: the strategy has
  nonnegative discounted wealth, so it is admissible.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

self-financing strategy, delta hedging, replication, product rule, Itô formula, European call,
MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib MathFinLib.ItoIntegralL2 MathFinLib.ItoIntegralLocalised
    MathFinLib.ItoFormulaAdapted
  MathFinLib.AdaptedDrift MathFinLib.ContinuousMarket
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The call delta `Φ(d₁(S_s, T − s))` along the Black–Scholes path for `s < T`. -/
noncomputable def hedgeDelta (K r σ S_0 T : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  Phi (bsd1 (pathAssets S_0 r σ B () s ω) K r σ (T - s))

/-- The call delta lies in `[0, 1]`. -/
theorem norm_hedgeDelta_le_one {K r σ S_0 T : ℝ} {B : ℝ≥0 → Ω → ℝ} (s : ℝ≥0) (ω : Ω) :
    ‖hedgeDelta K r σ S_0 T B s ω‖ ≤ 1 :=
  (Real.norm_of_nonneg (Phi_nonneg _)).trans_le (Phi_le_one _)

/-- The call delta at any fixed date is measurable for the Brownian past at that date. -/
theorem hedgeDelta_stronglyMeasurable {K r σ S_0 T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hBmeas : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    StronglyMeasurable[natFiltration hBmeas t] (hedgeDelta K r σ S_0 T B t) := by
  have h := measurable_pathAssets_natFiltration hBmeas S_0 r σ () t
  unfold hedgeDelta bsd1
  exact (continuous_Phi.measurable.comp
    (((Real.measurable_log.comp (h.div_const K)).add_const _).div_const _)).stronglyMeasurable

/-- For `s < T`, the call value `C(s, S_s) = bsCallFormula K r σ S_s (T − s)`.
At expiry use the positive-part payoff. The raw formula here divides by zero there. -/
noncomputable def hedgeValue (K r σ S_0 T : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  bsCallFormula K r σ (pathAssets S_0 r σ B () s ω) (T - s)

/-- The bank position `ψ_s = C(s, S_s) − Δ_s S_s` of the delta hedge for `s < T`. -/
noncomputable def hedgeBank (K r σ S_0 T : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  hedgeValue K r σ S_0 T B s ω - hedgeDelta K r σ S_0 T B s ω * pathAssets S_0 r σ B () s ω

/-- The delta times the diffusion `σ S` of the stock is `e^{rs}` times the discounted hedge
integrand. -/
theorem delta_mul_diffusion (K r σ S_0 T : ℝ) (s x : ℝ) :
    Phi (bsd1 (gbmValue S_0 r σ s x) K r σ (T - s)) * (σ * gbmValue S_0 r σ s x)
      = Real.exp (r * s) * deltaHedgeIntegrand K r σ S_0 T s x := by
  unfold deltaHedgeIntegrand
  have h : Real.exp (r * s) * Real.exp (-(r * s)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination
    (-(σ * gbmValue S_0 r σ s x * Phi (bsd1 (gbmValue S_0 r σ s x) K r σ (T - s)))) * h

/-- Before expiry, the cash invested in the bank divided by its unit price. -/
noncomputable def hedgeBankUnits (K r σ S_0 T : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  hedgeBank K r σ S_0 T B s ω / Real.exp (r * s)

/-- The delta is predictable. -/
theorem hedgeDelta_isStronglyPredictable {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (K r σ S_0 T : ℝ) :
    IsStronglyPredictable (natFiltration hBmeas) (hedgeDelta K r σ S_0 T B) := by
  refine FilteredIto.isStronglyPredictable_comp
    (f := fun s x ↦ Phi (bsd1 (gbmValue S_0 r σ s x) K r σ (T - s))) ?_
    (stronglyAdapted_natFiltration hBmeas) hBcont
  have hPhi : Measurable Phi := continuous_Phi.measurable
  unfold bsd1 gbmValue
  fun_prop

/-- The marked call value is predictable. -/
theorem hedgeValue_isStronglyPredictable {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (K r σ S_0 T : ℝ) :
    IsStronglyPredictable (natFiltration hBmeas) (hedgeValue K r σ S_0 T B) := by
  refine FilteredIto.isStronglyPredictable_comp
    (f := fun s x ↦ bsCallFormula K r σ (gbmValue S_0 r σ s x) (T - s)) ?_
    (stronglyAdapted_natFiltration hBmeas) hBcont
  have hPhi : Measurable Phi := continuous_Phi.measurable
  unfold bsCallFormula bsd2 bsd1 gbmValue
  fun_prop

/-- The undiscounted hedge gain integrand `Δ σ S` is predictable. -/
theorem hedgeGain_isStronglyPredictable {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) (K r σ S_0 T : ℝ) :
    IsStronglyPredictable (natFiltration hBmeas) fun (s : ℝ≥0) ω ↦
      hedgeDelta K r σ S_0 T B s ω * (σ * pathAssets S_0 r σ B () s ω) :=
  (hedgeDelta_isStronglyPredictable hBmeas hBcont K r σ S_0 T).mul
    (isStronglyPredictable_diffusion_pathAssets hBmeas hBcont S_0 r σ)

/-- The delta and the call value have continuous paths on every compact pre-maturity interval. -/
theorem continuousOn_hedgeDelta_hedgeValue {B : ℝ≥0 → Ω → ℝ}
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {S_0 K r σ : ℝ}
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) {T T' : ℝ≥0} (hT' : T' < T) (ω : Ω) :
    ContinuousOn (fun s ↦ hedgeDelta K r σ S_0 T B s ω) (Icc 0 T') ∧
      ContinuousOn (fun s ↦ hedgeValue K r σ S_0 T B s ω) (Icc 0 T') := by
  let g (t : Icc (0 : ℝ≥0) T') := pathAssets S_0 r σ B () t ω
  let τ (t : Icc (0 : ℝ≥0) T') := (T : ℝ) - t.val
  have hg : Continuous g := (continuous_pathAssets hBcont S_0 r σ ω).comp continuous_subtype_val
  have hτ : Continuous τ := by unfold τ; fun_prop
  have hd := continuous_bsd1_comp (r := r) hK hσ hg
    (fun _ ↦ mul_pos hS₀ (Real.exp_pos _)) hτ
    fun x ↦ sub_pos.mpr (NNReal.coe_lt_coe.2 (x.property.2.trans_lt hT'))
  have he : Continuous (fun t ↦ bsd2 (g t) K r σ (τ t)) :=
    hd.sub (continuous_const.mul (Real.continuous_sqrt.comp hτ))
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr (continuous_Phi.comp hd),
    continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  change Continuous fun t ↦ bsCallFormula K r σ (g t) (τ t)
  exact (hg.mul (continuous_Phi.comp hd)).sub
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hτ).neg)).mul
      (continuous_Phi.comp he))

private theorem deltaHedgeIntegrand_eq_discounted_gain {B : ℝ≥0 → Ω → ℝ}
    (K r σ S_0 T : ℝ) (s : ℝ≥0) (ω : Ω) :
    deltaHedgeIntegrand K r σ S_0 T s (B s ω)
      = Real.exp (-(r * s)) *
          (hedgeDelta K r σ S_0 T B s ω * (σ * pathAssets S_0 r σ B () s ω)) := by
  simp only [deltaHedgeIntegrand, hedgeDelta, pathAssets_eq_gbmValue]
  ring

omit mΩ in
/-- The delta-hedge integrand has continuous paths on every compact pre-maturity interval. -/
theorem continuousOn_deltaHedgeIntegrand {B : ℝ≥0 → Ω → ℝ}
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    {K S_0 r σ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hS₀ : 0 < S_0) {T T' : ℝ≥0} (hT' : T' < T)
    (ω : Ω) :
    ContinuousOn (fun s : ℝ≥0 ↦ deltaHedgeIntegrand K r σ S_0 T s (B s ω)) (Icc 0 T') := by
  simp_rw [deltaHedgeIntegrand_eq_discounted_gain]
  have he : Continuous fun s : ℝ≥0 ↦ Real.exp (-(r * s)) := by fun_prop
  exact he.continuousOn.mul
    ((continuousOn_hedgeDelta_hedgeValue hBcont hS₀ hK hσ hT' ω).1.mul
      (continuousOn_diffusion_pathAssets hBcont S_0 r σ T' ω))

/-- **The self-financing equation of the Black–Scholes delta hedge.** Before maturity the
portfolio value is its initial cost plus the gain of holding delta shares and the interest
on the cash invested in the bank. The equality holds almost surely on the whole pre-maturity
horizon. -/
theorem europeanCall_selfFinancing {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (T' : ℝ≥0) (hT' : T' < T) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T',
      hedgeValue K r σ S_0 T B t ω
        = (europeanCall K T).value μ (fun u _ ↦ Real.exp (-r * u)) (pathAssets S_0 r σ B)
          + ((∫ s in Ioc 0 t, hedgeDelta K r σ S_0 T B s ω * (r * pathAssets S_0 r σ B () s ω)
                ∂timeMeasure)
              + predItoIntegral (μ := μ) T' hBmeas
                (hedgeGain_isStronglyPredictable hBmeas hBcont K r σ S_0 T) t ω)
          + ∫ s in Ioc 0 t, r * hedgeBank K r σ S_0 T B s ω ∂timeMeasure := by
  let V := hedgeValue K r σ S_0 T B
  let H (s : ℝ≥0) (ω : Ω) := deltaHedgeIntegrand K r σ S_0 T s (B s ω)
  let G (s : ℝ≥0) (ω : Ω) := hedgeDelta K r σ S_0 T B s ω * (σ * pathAssets S_0 r σ B () s ω)
  have hH := deltaHedgeIntegrand_isStronglyPredictable hBmeas hBcont K r σ S_0 (T : ℝ)
  have hcH (ω : Ω) : ContinuousOn (fun s ↦ H s ω) (Icc 0 T') :=
    continuousOn_deltaHedgeIntegrand hBcont hK hσ hS₀ hT' ω
  have he : Continuous fun s : ℝ≥0 ↦ Real.exp (r * s) := by fun_prop
  have hp := isStronglyPredictable_deterministic hBmeas he
  have hrep : ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ≥0) T',
      Real.exp (-(r * t)) * V t ω = bsCallFormula K r σ S_0 T
        + driftPath (fun _ _ ↦ (0 : ℝ)) t ω + predItoIntegral (μ := μ) T' hBmeas hH t ω := by
    simpa [V, hedgeValue, pathAssets_eq_gbmValue, driftPath] using
      bs_delta_hedge_replication hB hBmeas hBcont hK hσ hS₀ T' (NNReal.coe_lt_coe.2 hT')
  have hprod := ae_exp_mul_of_ito_representation hB T' hBmeas hBcont
    (b := fun _ _ ↦ (0 : ℝ)) stronglyMeasurable_const hH
    (fun _ ↦ continuousOn_const) hcH hrep r
  have hI := ae_predItoIntegral_congr hB T' hBmeas hBcont (hp.mul hH)
    (ae_of_all _ fun ω ↦ he.continuousOn.mul (hcH ω))
    (hedgeGain_isStronglyPredictable hBmeas hBcont K r σ S_0 T)
    (ae_of_all _ fun ω ↦ (continuousOn_hedgeDelta_hedgeValue hBcont hS₀ hK hσ hT' ω).1.mul
      (continuousOn_diffusion_pathAssets hBcont S_0 r σ T' ω))
    (ae_of_all _ fun ω s _ ↦ by
      change Real.exp (r * s) * H s ω = G s ω
      exact (delta_mul_diffusion K r σ S_0 T s (B s ω)).symm)
  have hexp (s : ℝ≥0) : Real.exp (r * s) * Real.exp (-(r * s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [value_europeanCall_pathAssets hB hT, bsCallPrice_eq_formula hS₀ hK hσ hT]
  filter_upwards [hprod, hI] with ω hprod hI t ht
  have hsub : Icc (0 : ℝ≥0) t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  obtain ⟨hΔ, hV⟩ := continuousOn_hedgeDelta_hedgeValue hBcont hS₀ hK hσ hT' ω
  have hS := (continuous_pathAssets hBcont S_0 r σ ω).continuousOn (s := Icc 0 T')
  have hbank : ContinuousOn (fun s ↦ hedgeBank K r σ S_0 T B s ω) (Icc 0 T') := hV.sub (hΔ.mul hS)
  have hr : ContinuousOn (fun _ : ℝ≥0 ↦ r) (Icc 0 T') := continuousOn_const
  have hd : IntegrableOn (fun s ↦ hedgeDelta K r σ S_0 T B s ω
      * (r * pathAssets S_0 r σ B () s ω)) (Ioc 0 t) timeMeasure :=
    integrableOn_Ioc_of_continuousOn ((hΔ.mul (hr.mul hS)).mono hsub)
  have hb : IntegrableOn (fun s ↦ r * hedgeBank K r σ S_0 T B s ω) (Ioc 0 t) timeMeasure :=
    integrableOn_Ioc_of_continuousOn ((hr.mul hbank).mono hsub)
  have hsplit :
      ∫ s in Ioc 0 t, Real.exp (r * s) * (0 + r * (Real.exp (-(r * s)) * V s ω)) ∂timeMeasure
        = (∫ s in Ioc 0 t, hedgeDelta K r σ S_0 T B s ω * (r * pathAssets S_0 r σ B () s ω)
          ∂timeMeasure) + ∫ s in Ioc 0 t, r * hedgeBank K r σ S_0 T B s ω ∂timeMeasure := by
    rw [← integral_add hd hb]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [V, hedgeBank, zero_add]
    linear_combination (r * hedgeValue K r σ S_0 T B s ω) * hexp s
  have h := hprod t ht
  rw [← mul_assoc, hexp t, one_mul, hsplit, hI t ht] at h
  linarith

/-- The liquidation value in the stock and bank holdings equals the marked call value. -/
theorem portfolioValue_hedgeDelta_hedgeBankUnits {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hBmeas : ∀ t, Measurable (B t)) (K r σ S_0 T : ℝ) (s : ℝ≥0) (ω : Ω) :
    portfolioValue (market μ hBmeas S_0 r r σ) (hedgeDelta K r σ S_0 T B)
      (hedgeBankUnits K r σ S_0 T B) s ω = hedgeValue K r σ S_0 T B s ω := by
  simp [portfolioValue, market, hedgeBankUnits, hedgeBank, (Real.exp_pos (r * s)).ne']

/-- The Black–Scholes delta and bank units define a self-financing trading strategy on every
strictly pre-maturity horizon. The bank and stock rates are those of the traded assets, and
the Brownian gain uses a square-integrable integrand. -/
theorem europeanCall_isSelfFinancing {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω) {T T' : ℝ≥0} (hT' : T' < T)
    {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    letI : IsProbabilityMeasure (market μ hBmeas S_0 r r σ).P := ‹IsProbabilityMeasure μ›
    IsSelfFinancing (itoMarket hB hBmeas hBcont T' S_0 r r σ) (hedgeDelta K r σ S_0 T B)
      (hedgeBankUnits K r σ S_0 T B) := by
  let : IsProbabilityMeasure (market μ hBmeas S_0 r r σ).P := ‹IsProbabilityMeasure μ›
  let D := itoMarket hB hBmeas hBcont T' S_0 r r σ
  have hΔ := hedgeDelta_isStronglyPredictable hBmeas hBcont K r σ S_0 (T : ℝ)
  have hS := isStronglyPredictable_pathAssets hBmeas hBcont S_0 r σ
  have he : IsStronglyPredictable (natFiltration hBmeas)
      (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (r * s)) :=
    isStronglyPredictable_deterministic hBmeas (by fun_prop)
  have hψ : IsStronglyPredictable (natFiltration hBmeas) (hedgeBankUnits K r σ S_0 T B) :=
    ((hedgeValue_isStronglyPredictable hBmeas hBcont K r σ S_0 T).sub (hΔ.mul hS)).div he
  have hG := hedgeGain_isStronglyPredictable hBmeas hBcont K r σ S_0 (T : ℝ)
  have hL : MemLp (Function.uncurry fun s ω ↦ hedgeDelta K r σ S_0 T B s ω * D.stockVol s ω) 2
      (trimMeasureT (μ := μ) T' (natFiltration hBmeas)) := by
    refine (memLp_two_diffusion_pathAssets hB hBmeas hBcont T' S_0 r σ).of_le
      hG.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    change ‖hedgeDelta K r σ S_0 T B z.1 z.2 * (σ * pathAssets S_0 r σ B () z.1 z.2)‖
      ≤ ‖σ * pathAssets S_0 r σ B () z.1 z.2‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      simp only [hedgeDelta, Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg _)]
      exact Phi_le_one _)
  have hc (ω : Ω) := continuousOn_hedgeDelta_hedgeValue (r := r) hBcont hS₀ hK hσ hT' ω
  have hSc (ω : Ω) := (continuous_pathAssets hBcont S_0 r σ ω).continuousOn (s := Icc 0 T')
  have hDr : ∀ᵐ ω ∂μ, IntegrableOn
      (fun s ↦ hedgeDelta K r σ S_0 T B s ω * D.stockDrift s ω) (Ioc 0 T') timeMeasure :=
    ae_of_all _ fun ω ↦ integrableOn_Ioc_of_continuousOn
      ((hc ω).1.mul (continuousOn_const.mul (hSc ω)))
  have hBD (s : ℝ≥0) (ω : Ω) :
      hedgeBankUnits K r σ S_0 T B s ω * D.bankRate s ω = r * hedgeBank K r σ S_0 T B s ω := by
    change hedgeBank K r σ S_0 T B s ω / Real.exp (r * s) * (r * Real.exp (r * s)) = _
    calc
      _ = r * (hedgeBank K r σ S_0 T B s ω / Real.exp (r * s) * Real.exp (r * s)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
  have hBr : ∀ᵐ ω ∂μ, IntegrableOn
      (fun s ↦ hedgeBankUnits K r σ S_0 T B s ω * D.bankRate s ω) (Ioc 0 T') timeMeasure := by
    simp_rw [hBD]
    exact ae_of_all _ fun ω ↦ integrableOn_Ioc_of_continuousOn
      (continuousOn_const.mul ((hc ω).2.sub ((hc ω).1.mul (hSc ω))))
  have hI := ae_predItoIntegral_eq_itoContinuousMod hB T' hBmeas hBcont hG
    (ae_of_all _ fun ω ↦ (hc ω).1.mul (continuousOn_diffusion_pathAssets hBcont S_0 r σ T' ω))
    (hL.toLp _) hL.coeFn_toLp
  have hT : 0 < (T : ℝ) := (NNReal.coe_nonneg T').trans_lt (NNReal.coe_lt_coe.2 hT')
  have hInit : ∀ᵐ ω ∂μ, hedgeValue K r σ S_0 T B 0 ω =
      (europeanCall K T).value μ (fun u _ ↦ Real.exp (-r * u)) (pathAssets S_0 r σ B) := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    rw [value_europeanCall_pathAssets hB hT, bsCallPrice_eq_formula hS₀ hK hσ hT]
    simp [hedgeValue, pathAssets, hω]
  refine ⟨hΔ, hψ, hDr, hBr, hL, ?_⟩
  filter_upwards [europeanCall_selfFinancing hB hBmeas hBcont hT hS₀ hK hσ T' hT', hI, hInit]
    with ω hSF hI hInit t ht
  rw [portfolioValue_hedgeDelta_hedgeBankUnits, portfolioValue_hedgeDelta_hedgeBankUnits, hInit]
  have h := hSF t ⟨zero_le, ht⟩
  rw [hI t ht] at h
  change _ = _ + ((∫ s in Ioc 0 t, hedgeDelta K r σ S_0 T B s ω
        * (r * pathAssets S_0 r σ B () s ω) ∂timeMeasure)
      + FilteredIto.CommonContinuous.itoContinuousMod T' hBmeas (hL.toLp _) t ω)
    + ∫ s in Ioc 0 t, hedgeBankUnits K r σ S_0 T B s ω * D.bankRate s ω ∂timeMeasure
  simp_rw [hBD]
  exact h

/-- **The Black–Scholes call hedge has nonnegative wealth**, in bank-account units, in every
scenario and at every date strictly before maturity: its wealth is the price of the call. -/
theorem portfolioValue_hedge_div_numeraire_nonneg {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hBmeas : ∀ t, Measurable (B t)) {T t : ℝ≥0} (ht : t < T)
    {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (ω : Ω) :
    0 ≤ portfolioValue (market μ hBmeas S_0 r r σ) (hedgeDelta K r σ S_0 T B)
        (hedgeBankUnits K r σ S_0 T B) t ω / (market μ hBmeas S_0 r r σ).numeraire t ω := by
  rw [portfolioValue_hedgeDelta_hedgeBankUnits]
  exact div_nonneg (bsCallFormula_nonneg_of_pos (mul_pos hS₀ (Real.exp_pos _)) hK hσ
    (sub_pos.mpr (NNReal.coe_lt_coe.2 ht))) (Real.exp_pos _).le

/-- The Black–Scholes call hedge is admissible on every strictly pre-maturity horizon: its wealth
in bank-account units is bounded below by zero. -/
theorem europeanCall_hedge_admissible {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hBmeas : ∀ t, Measurable (B t)) {T T' : ℝ≥0} (hT' : T' < T)
    {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    Admissible (market μ hBmeas S_0 r r σ) T' (hedgeDelta K r σ S_0 T B)
      (hedgeBankUnits K r σ S_0 T B) :=
  ⟨0, ae_of_all _ fun ω _ ht ↦
    portfolioValue_hedge_div_numeraire_nonneg hBmeas (ht.trans_lt hT') hS₀ hK hσ ω⟩

end MathFinLib.Contracts.BlackScholes
