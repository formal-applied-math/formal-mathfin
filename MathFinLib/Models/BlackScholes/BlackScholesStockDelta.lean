/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesHedge
public import MathFinLib.Models.BlackScholes.BlackScholesStockHedge

/-!
# The holding that replicates the Black–Scholes call in the stock is the delta

`europeanCall_hedge_in_stock` (`BlackScholesStockHedge`) gives a unique holding `ψ` in the
discounted stock, in the `L²` integral against `stockVol`, whose terminal wealth is the call's
discounted payoff at initial wealth `bsCallPrice`. `europeanCall_deltaHedge` (`BlackScholesHedge`)
gives the delta hedge as an Itô differential on `[0, T]`. This file joins the two: `ψ` is the delta
`Φ(d₁(S_t, T − t))` (`hedgeDelta`), almost everywhere for the bracket measure of the stock.

* The integrand `Δ σ S̃` of the delta hedge is predictable, and bounded in absolute value by the
  volatility `σ S̃` of the stock, so it is square-integrable on `(0, T] × Ω`
  (`memLp_two_deltaHedge`). A differential with a square-integrable coefficient and no drift is an
  `L²` Itô integral (`HasItoDifferential.ae_eq_add_itoProcessCLM`), so at every date the discounted
  call price is `bsCallPrice` plus the `L²` integral of `Δ σ S̃` up to that date
  (`discounted_bsCallPrice_ae_eq`), and at `T` this is the discounted payoff
  (`europeanCall_payoff_eq_value_add_itoIntegral`).
* A holding `ψ` with the same terminal wealth has `ψ φ` and the class of `Δ σ S̃` equal, by
  injectivity of the Itô isometry, hence `ψ = Δ` wherever `φ = σ S̃ ≠ 0`
  (`ae_eq_hedgeDelta_of_replicates`).

## Main definitions

* `deltaHedgeLp` is the class of `Δ σ S̃` in `L²(trimMeasureT T)`.

## Main results

* `BlackScholes.discounted_bsCallPrice_ae_eq`: the discounted call price at a date is `bsCallPrice`
  plus the `L²` Itô integral of `Δ σ S̃` up to that date.
* `BlackScholes.europeanCall_payoff_eq_value_add_itoIntegral`: the same at the maturity, for the
  discounted payoff of the contract.
* `BlackScholes.europeanCall_hedge_in_stock_eq_delta`: the replicating holding in the stock exists,
  is unique, and is the delta `Φ(d₁(S_t, T − t))` almost everywhere for the bracket measure.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.5
* [P. Bilokon, *The Contract Is Not the Model*][Bilokon2026]

## Tags

delta hedging, replication, Black–Scholes model, stochastic integral against price,
bracket measure, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM itoIntegralCLM_norm)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM itoProcessCLM_terminal_eq)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MeasureTheory ProbabilityTheory
open MathFinLib ItoIntegralAgainstMartingale ItoIntegralL2
  LpMulIsometry
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-! ### The delta hedge in the `L²` integral -/

/-- **The integrand of the delta hedge is square-integrable** on `(0, T] × Ω`: `Δ σ S̃` is
predictable, and dominated by the volatility `σ S̃` of the discounted stock
(`memLp_two_diffusion_pathAssets`) because the delta is in `[0, 1]`. -/
theorem memLp_two_deltaHedge (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0)
    (K r σ S_0 : ℝ) :
    MemLp (Function.uncurry fun (s : ℝ≥0) ω ↦
        hedgeDelta K r σ T (pathAssets S_0 r σ B ()) s ω * (σ * pathAssets S_0 0 σ B () s ω)) 2
      (trimMeasureT (μ := μ) T (natFiltration hBmeas)) := by
  have hS (m : ℝ) :=
    isStronglyPredictable_pathAssets (stronglyAdapted_natFiltration hBmeas) hBcont S_0 m σ
  have hp : IsStronglyPredictable (natFiltration hBmeas) fun (s : ℝ≥0) ω ↦
      hedgeDelta K r σ T (pathAssets S_0 r σ B ()) s ω * (σ * pathAssets S_0 0 σ B () s ω) :=
    (isStronglyPredictable_hedgeDelta (hS r)).mul (stronglyMeasurable_const.mul (hS 0))
  refine (memLp_two_diffusion_pathAssets hB hBmeas hBcont T S_0 0 σ).of_le hp.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  exact (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_hedgeDelta_le_one z.1 z.2))

/-- **The class of the integrand of the delta hedge** in `L²(trimMeasureT T)`: `Δ_s σ S̃_s` with the
delta `Δ_s = Φ(d₁(S_s, T − s))`. -/
noncomputable def deltaHedgeLp (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (K r σ S_0 : ℝ) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) :=
  (memLp_two_deltaHedge hB hBmeas hBcont T K r σ S_0).toLp _

/-- The class `deltaHedgeLp` is `Δ σ S̃` almost everywhere. -/
theorem deltaHedgeLp_ae_eq (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (K r σ S_0 : ℝ) :
    deltaHedgeLp hB hBmeas hBcont T K r σ S_0 =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)]
      Function.uncurry fun (s : ℝ≥0) ω ↦
        hedgeDelta K r σ T (pathAssets S_0 r σ B ()) s ω * (σ * pathAssets S_0 0 σ B () s ω) :=
  MemLp.coeFn_toLp _

/-- **The discounted call price is an `L²` Itô integral.** At every date `t ≤ T`, almost surely,
`e^{−rt} C(t, S_t) = C(0, S₀) + ∫₀ᵗ Δ σ S̃ dB`. -/
theorem discounted_bsCallPrice_ae_eq (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) {t : ℝ≥0}
    (ht : t ≤ T) :
    (fun ω ↦ Real.exp (-r * t) * bsCallPrice K r σ (pathAssets S_0 r σ B () t ω) (T - t))
      =ᵐ[μ] fun ω ↦ bsCallPrice K r σ S_0 T
        + (itoProcessCLM (hB.isFilteredPreBrownian hBmeas) T t
          (deltaHedgeLp hB hBmeas hBcont T K r σ S_0) : Ω → ℝ) ω := by
  have hF := hB.isFilteredPreBrownian hBmeas
  obtain ⟨h1, h2, -⟩ := europeanCall_deltaHedge (K := K) (r := r)
    ((IsBrownianFamily.singleton hF).nullAugmentation.filtered ()) hBcont le_sup_right
    (NNReal.coe_pos.1 hT) hS₀ hK hσ
  have h3 : Measurable[natFiltration hBmeas 0] fun ω ↦
      Real.exp (-r * (0 : ℝ≥0)) * bsCallPrice K r σ (pathAssets S_0 r σ B () 0 ω)
        (T - (0 : ℝ≥0)) :=
    (((measurable_bsCallPrice K r σ).comp (measurable_id.prodMk measurable_const)).comp
      (measurable_pathAssets_natFiltration hBmeas S_0 r σ () 0)).const_mul _
  filter_upwards [HasItoDifferential.ae_eq_add_itoProcessCLM hF hBcont h2 h3
    (memLp_two_deltaHedge hB hBmeas hBcont T K r σ S_0) ht, h1] with ω h4 h5
  rw [value_europeanCall_pathAssets hB hT] at h5
  rw [← h5]
  exact h4

/-- **The call's discounted payoff is its price plus the `L²` Itô integral of the delta hedge.**
Almost surely, the discounted payoff of `europeanCall K T` on the Black–Scholes stock is
`bsCallPrice K r σ S₀ T + ∫₀ᵀ Δ σ S̃ dB`. -/
theorem europeanCall_payoff_eq_value_add_itoIntegral (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
        (scenarioAt (pathAssets S_0 r σ B) ω))
      =ᵐ[μ] fun ω ↦ bsCallPrice K r σ S_0 T
        + (itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T
          (deltaHedgeLp hB hBmeas hBcont T K r σ S_0) : Ω → ℝ) ω := by
  rw [← itoProcessCLM_terminal_eq (hB.isFilteredPreBrownian hBmeas) T]
  filter_upwards [discounted_bsCallPrice_ae_eq (r := r) hB hBmeas hBcont hT hS₀ hK hσ
    (le_refl T)] with ω h
  rw [← exp_neg_mul_bsCallPrice_maturity K r σ T, h]

/-! ### The holding is the delta -/

/-- **A holding with the call's terminal wealth is the delta.** If `ψ` replicates the discounted
payoff of `europeanCall K T` at initial wealth `bsCallPrice` in the price `S₀ + (stockVol●B)`, then
`ψ` is
almost everywhere, for the bracket measure of `stockVol`, the delta process
`Φ(d₁(S_t, T − t))`. The holding times the volatility `φ = σ S̃` and the class of the delta hedge
integrand have the same terminal integral, hence are equal (the Itô isometry is injective); and
the hedge integrand is the delta times `φ`, with `φ ≠ 0`. -/
theorem ae_eq_hedgeDelta_of_replicates (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T (stockVol hB hBmeas hBcont T S_0 σ)))
    (hψ : (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        fun ω ↦ bsCallPrice K r σ S_0 T
          + (itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T
            (stockVol hB hBmeas hBcont T S_0 σ) ψ :
              Ω → ℝ) ω) :
    ⇑ψ =ᵐ[bracketMeasure (μ := μ) T (stockVol hB hBmeas hBcont T S_0 σ)]
      fun z ↦ hedgeDelta K r σ T (pathAssets S_0 r σ B ()) z.1 z.2 := by
  have hφm : Measurable[(natFiltration hBmeas).predictable] ⇑(stockVol hB hBmeas hBcont T S_0 σ) :=
    (Lp.stronglyMeasurable (stockVol hB hBmeas hBcont T S_0 σ)).measurable
  -- the two terminal integrals agree
  have h1 : itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T
      (mulLI (trimMeasureT (μ := μ) T (natFiltration hBmeas)) hφm
      ψ)
      = itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T
        (deltaHedgeLp hB hBmeas hBcont T K r σ S_0) := by
    refine Lp.ext ?_
    have hA := itoIntegralAgainstCLM_apply (hB := hB.isFilteredPreBrownian hBmeas) T
      (stockVol hB hBmeas hBcont T S_0 σ) ψ
    filter_upwards [hψ, europeanCall_payoff_eq_value_add_itoIntegral hB hBmeas hBcont hT hS₀ hK
      hσ] with ω h h'
    rw [hA] at h
    exact add_left_cancel (h.symm.trans h')
  -- so `φ ψ` is the class of the hedge integrand
  have h2 : mulLI (trimMeasureT (μ := μ) T (natFiltration hBmeas)) hφm ψ
      = deltaHedgeLp hB hBmeas hBcont T K r σ S_0 := by
    have h := itoIntegralCLM_norm (hB.isFilteredPreBrownian hBmeas) T
      (mulLI (trimMeasureT (μ := μ) T (natFiltration hBmeas)) hφm ψ
        - deltaHedgeLp hB hBmeas hBcont T K r σ S_0)
    rw [map_sub, h1, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 h.symm)
  -- hence `ψ = Δ` wherever `φ ≠ 0`, which is `trimMeasureT`-almost everywhere
  have h3 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), (ψ : ℝ≥0 × Ω → ℝ) z
      = hedgeDelta K r σ T (pathAssets S_0 r σ B ()) z.1 z.2 := by
    filter_upwards [coeFn_mulLI (trimMeasureT (μ := μ) T (natFiltration hBmeas)) hφm ψ,
      deltaHedgeLp_ae_eq hB hBmeas hBcont T K r σ S_0,
      stockVol_ae_eq hB hBmeas hBcont T S_0 σ,
      stockVol_ne_zero hB hBmeas hBcont T hS₀ hσ.ne'] with z hz1 hz2 hz3 hz4
    rw [h2] at hz1
    refine mul_left_cancel₀ hz4 ?_
    refine hz1.symm.trans (hz2.trans ?_)
    rw [hz3]
    exact mul_comm _ _
  have hac : bracketMeasure (μ := μ) T (stockVol hB hBmeas hBcont T S_0 σ)
      ≪ trimMeasureT (μ := μ) T (natFiltration hBmeas) :=
    withDensity_absolutelyContinuous _ _
  exact h3.filter_mono hac.ae_le

/-- **In Black–Scholes the call is replicated by the delta, held in the stock.** Let `B` be a
Brownian motion with continuous paths, `T > 0`, and `S₀, K, σ > 0`. There is a unique holding `ψ`
in the price `S₀ + (stockVol●B)` — the discounted stock — such that the discounted payoff of
`europeanCall K T` is `bsCallPrice K r σ S₀ T + ∫₀ᵀ ψ dS̃` almost surely, and it is the delta:
`ψ_t = Φ(d₁(S_t, T − t))` for the bracket measure of the stock, that is almost everywhere on
`(0, T] × Ω` for the predictable measure weighted by `(σ S̃)²`.

The `L²` class `ψ` is only defined up to that measure, and so is the identification: it is not a
pathwise statement about the delta at each `(t, ω)`. -/
theorem europeanCall_hedge_in_stock_eq_delta (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) {S_0 K r σ : ℝ} (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) :
    ∃! ψ : Lp ℝ 2 (bracketMeasure (μ := μ) T (stockVol hB hBmeas hBcont T S_0 σ)),
      (fun ω ↦ (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
          (scenarioAt (pathAssets S_0 r σ B) ω)) =ᵐ[μ]
        (fun ω ↦ bsCallPrice K r σ S_0 T
          + (itoIntegralAgainstCLM (hB.isFilteredPreBrownian hBmeas) T
            (stockVol hB hBmeas hBcont T S_0 σ) ψ :
              Ω → ℝ) ω) ∧
      ⇑ψ =ᵐ[bracketMeasure (μ := μ) T (stockVol hB hBmeas hBcont T S_0 σ)]
        fun z ↦ hedgeDelta K r σ T (pathAssets S_0 r σ B ()) z.1 z.2 := by
  obtain ⟨-, ψ, hψ, huniq⟩ := europeanCall_hedge_in_stock hB hBmeas hBcont hT hS₀ hK hσ
  exact ⟨ψ, ⟨hψ, ae_eq_hedgeDelta_of_replicates hB hBmeas hBcont hT hS₀ hK hσ ψ hψ⟩,
    fun ψ' h ↦ huniq ψ' h.1⟩

end MathFinLib.Contracts.BlackScholes
