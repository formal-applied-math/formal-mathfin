/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesContractHedge
public import MathFinLib.Models.BlackScholes.DiscreteHedgeMoments
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Pricing.ContinuousSimpleSelfFinancing
public import MathFinLib.Probability.Brownian.UnifPart

/-!
# Discrete rebalancing of the Black–Scholes call hedge

On each interval of the uniform grid the seller holds the call delta calculated
at its left endpoint. The seller invests the Black–Scholes premium and finances
stock purchases through the traded bank account. The loss in discounted units
is the promised exercise payoff less the marked stock and bank holdings at expiry.

## Main definitions

* `uniformCallStrategy` holds the call delta over the cells of `unifPart`.
* `callCellLoss` compares an increment of the marked call with the stock gain over the cell.
* `callGridLoss` is the short-call seller's terminal loss with a funded grid hedge.
* `callCellLossLp` is the Brownian integrand for the call loss on one interval.

## Main results

* `uniformCallStrategy_isSelfFinancing` verifies the hedge with both traded assets.
* `callGridLoss_ae_eq_sum_cells` states the exact accounting across the grid.
* `callCellLoss_ae_eq_integral` represents each cell loss by its delta-difference integral.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5

## Tags

European call, delta hedging, self-financing strategy, time discretisation,
hedging error, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLM)
open MathFinLib.FilteredIto.CommonLocality (itoIntegralCLM_smulAdapted)
open MathFinLib.FilteredIto.CommonProcessGeneral (itoProcessCLM)

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ContinuousMarket MathFinLib.ItoIntegralAgainstMartingale
open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonLocality MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {S₀ K r σ : ℝ} {s u T : ℝ≥0} {n : ℕ}

/-- The bounded elementary strategy that holds the left-endpoint call delta. -/
noncomputable def uniformCallStrategy (hBm : ∀ u, Measurable (B u)) (K r σ S₀ : ℝ)
    (T : ℝ≥0) (n : ℕ) : SimpleStrategy (natFiltration hBm) ℝ where
  N := n
  time i := unifPart T n i
  mono := fun _ _ hij ↦ unifPart_mono T n hij
  hold i := hedgeDelta K r σ T (pathAssets S₀ r σ B ()) (unifPart T n i)
  meas _ := stronglyMeasurable_hedgeDelta (measurable_pathAssets_natFiltration hBm S₀ r σ () _)
  bdd := ⟨1, fun i ω ↦ norm_hedgeDelta_le_one (unifPart T n i) ω⟩

/-- The seller, who starts with the call premium, can finance every rebalance with the bank
account on the closed horizon, whatever the information beyond the natural filtration. -/
theorem uniformCallStrategy_isSelfFinancing [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B ℱ Q)
    (hBc : ∀ ω, Continuous fun u ↦ B u ω) (K r σ S₀ : ℝ) (T : ℝ≥0) (n : ℕ) :
    let M := market Q hB.measurable_eval S₀ r r σ
    let A : SimpleStrategy M.𝓕 ℝ := uniformCallStrategy hB.measurable_eval K r σ S₀ T n
    IsSelfFinancing M (.singleton hB) T (fun _ ↦ A.shares)
      (A.bankUnits (M.price Q (europeanCall K T))) :=
  SimpleStrategy.isSelfFinancing (μ := Q) (M := market Q hB.measurable_eval S₀ r r σ)
    (uniformCallStrategy hB.measurable_eval K r σ S₀ T n)
    Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl (fun _ ↦ hBc)
    (FilteredIto.CommonLift.natural_le hB) (hasItoDifferential_pathAssets hB hBc T S₀ r σ)
    (HasItoDifferential.exp_mul (.singleton hB) (fun _ ↦ hBc) T r) _

/-- The increment of the discounted call liability less the discounted gain in the
stock, with delta fixed at the beginning of the interval. -/
noncomputable def callCellLoss (K r σ S₀ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
    (s u : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-r * u) * bsCallPrice K r σ (pathAssets S₀ r σ B () u ω) (T - u) -
    Real.exp (-r * s) * bsCallPrice K r σ (pathAssets S₀ r σ B () s ω) (T - s) -
    hedgeDelta K r σ T (pathAssets S₀ r σ B ()) s ω *
      (pathAssets S₀ 0 σ B () u ω - pathAssets S₀ 0 σ B () s ω)

/-- Discounted exercise liability less the liquidation value of the seller's funded hedge. -/
noncomputable def callGridLoss (Q : Measure Ω) (hBm : ∀ u, Measurable (B u))
    (K r σ S₀ : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  let M := market Q hBm S₀ r r σ
  let A : SimpleStrategy M.𝓕 ℝ := uniformCallStrategy hBm K r σ S₀ T n
  (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u))
      (scenarioAt M.asset ω) -
    portfolioValue M (fun _ ↦ A.shares) (A.bankUnits (M.price Q (europeanCall K T))) T ω /
      M.numeraire T ω

/-- The risk-neutral market discounts its stock to the rate-zero Black–Scholes path. -/
theorem deflated_market_riskNeutral (hBm : ∀ u, Measurable (B u)) (S₀ r σ : ℝ)
    (u : ℝ≥0) (ω : Ω) :
    (market Q hBm S₀ r r σ).deflated () u ω = pathAssets S₀ 0 σ B () u ω := by
  rw [deflated_market]
  simp [pathAssets]

variable [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
/-- The grid loss is the sum of the marked-price increments less the stock gains on
each cell, with the final mark given by the contract payoff. -/
theorem callGridLoss_ae_eq_sum_cells (hB : IsPreBrownianReal B Q)
    (hBm : ∀ u, Measurable (B u)) (hT : 0 < (T : ℝ)) (hn : 0 < n) :
    callGridLoss Q hBm K r σ S₀ T n =ᵐ[Q]
      fun ω ↦ ∑ k : Fin n, callCellLoss K r σ S₀ T B
        (unifPart T n k) (unifPart T n (k + 1 : ℕ)) ω := by
  let M := market Q hBm S₀ r r σ
  let A : SimpleStrategy M.𝓕 ℝ := uniformCallStrategy hBm K r σ S₀ T n
  have hprice : M.price Q (europeanCall K T) = bsCallPrice K r σ S₀ T :=
    (price_market Q hBm S₀ r r σ Q _).trans (value_europeanCall_pathAssets hB hT)
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
  change (europeanCall K T).pathPV (fun u ↦ Real.exp (-r * u)) (scenarioAt M.asset ω) -
      portfolioValue M (fun _ ↦ A.shares) (A.bankUnits (M.price Q (europeanCall K T))) T ω /
        M.numeraire T ω = _
  rw [A.terminalValue_eq_martingaleTransform (unifPart_le_T (j := n) le_rfl),
    ← A.gains_eq_martingaleTransform, hprice]
  let C (t : ℝ≥0) := Real.exp (-r * t) * bsCallPrice K r σ (pathAssets S₀ r σ B () t ω) (T - t)
  have hC0 : C 0 = bsCallPrice K r σ S₀ T := by simp [C, pathAssets, hω]
  have hCT : C T = (europeanCall K T).pathPV (fun t ↦ Real.exp (-r * t))
      (scenarioAt M.asset ω) :=
    exp_neg_mul_bsCallPrice_maturity K r σ T (pathAssets S₀ r σ B) ω
  have hstep : ∑ i : Fin n, (C (unifPart T n (i + 1 : ℕ)) - C (unifPart T n i))
      = C T - C 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ C (unifPart T n (k + 1)) - C (unifPart T n k))]
    simpa only [Function.comp_apply, unifPart_self T hn.ne', unifPart_zero] using
      Finset.sum_range_sub (C ∘ unifPart T n) n
  simp only [callCellLoss]
  rw [Finset.sum_sub_distrib]
  change _ = (∑ i : Fin n, (C (unifPart T n (i + 1 : ℕ)) - C (unifPart T n i))) - _
  rw [hstep, hC0, hCT, sub_sub]
  congr 1
  unfold SimpleStrategy.gains
  refine congrArg (bsCallPrice K r σ S₀ T + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  change inner ℝ (hedgeDelta K r σ T (pathAssets S₀ r σ B ()) (unifPart T n i) ω)
    ((market Q hBm S₀ r r σ).deflated () (unifPart T n (i + 1 : ℕ)) ω -
      (market Q hBm S₀ r r σ).deflated () (unifPart T n i) ω) = _
  simp [RCLike.inner_apply, deflated_market_riskNeutral, mul_comm]

/-- The continuous delta diffusion minus the frozen-delta diffusion, restricted to
the time band of the cell. -/
noncomputable def callCellLossLp (hB : IsPreBrownianReal B Q)
    (hBm : ∀ u, Measurable (B u)) (hBc : ∀ ω, Continuous fun u ↦ B u ω)
    (K r σ S₀ : ℝ) (T s u : ℝ≥0) :
    Lp ℝ 2 (trimMeasureT (μ := Q) T (natFiltration hBm)) :=
  let Δ := hedgeDelta K r σ T (pathAssets S₀ r σ B ()) s
  have hΔ : StronglyMeasurable[natFiltration hBm s] Δ :=
    stronglyMeasurable_hedgeDelta (measurable_pathAssets_natFiltration hBm S₀ r σ () s)
  bandRestrict T s u (deltaHedgeLp hB hBm hBc T K r σ S₀) -
    smulAdapted T s Δ hΔ.measurable 1
      (norm_hedgeDelta_le_one s)
      (bandRestrict T s u (stockVol hB hBm hBc T S₀ σ))

/-- The delta of the call along the risk-neutral stock. -/
local notation "δ" => hedgeDelta K r σ T (pathAssets S₀ r σ B ())

/-- On the cell the integrand is `(Δ_t − Δ_s) σ S̃_t`, and outside the cell it is zero. -/
theorem callCellLossLp_ae_eq (hB : IsPreBrownianReal B Q)
    (hBm : ∀ u, Measurable (B u)) (hBc : ∀ ω, Continuous fun u ↦ B u ω) (hsu : s ≤ u) :
    ⇑(callCellLossLp hB hBm hBc K r σ S₀ T s u)
      =ᵐ[trimMeasureT (μ := Q) T (natFiltration hBm)]
      fun z ↦ (Ioc s u).indicator
        (fun t ↦ (δ t z.2 - δ s z.2) * (σ * pathAssets S₀ 0 σ B () t z.2)) z.1 := by
  let Δ := δ s
  let φ := stockVol hB hBm hBc T S₀ σ
  let ψ := deltaHedgeLp hB hBm hBc T K r σ S₀
  have hΔ : Measurable[natFiltration hBm s] Δ :=
    (stronglyMeasurable_hedgeDelta (measurable_pathAssets_natFiltration hBm S₀ r σ () s)).measurable
  have hbd (ω : Ω) : |Δ ω| ≤ 1 := norm_hedgeDelta_le_one s ω
  let F := bandRestrict T s u φ
  have hφ := stockVol_ae_eq hB hBm hBc T S₀ σ
  have hψ := deltaHedgeLp_ae_eq hB hBm hBc T K r σ S₀
  unfold callCellLossLp
  filter_upwards [Lp.coeFn_sub (bandRestrict T s u ψ) (smulAdapted T s Δ hΔ 1 hbd F),
    coeFn_bandRestrict T s u hsu ψ, coeFn_bandRestrict T s u hsu φ,
    coeFn_smulAdapted T s Δ hΔ 1 hbd F (bandRestrict_eq_zero_of_le T s u hsu φ),
    hφ, hψ] with z hsub hψband hφband hsmul hφz hψz
  change (⇑(bandRestrict T s u ψ - smulAdapted T s Δ hΔ 1 hbd F)) z = _
  rw [hsub, Pi.sub_apply, hψband, hsmul, show (F : ℝ≥0 × Ω → ℝ) z = _ from hφband]
  by_cases hz : z.1 ∈ Ioc s u
  · simp only [indicator_of_mem hz, one_mul]
    change φ z = σ * pathAssets S₀ 0 σ B () z.1 z.2 at hφz
    change ψ z = δ z.1 z.2 * (σ * pathAssets S₀ 0 σ B () z.1 z.2) at hψz
    rw [hφz, hψz]
    exact (sub_mul _ _ _).symm
  · simp [hz]

/-- The cell loss is the Itô integral of the actual delta difference against the discounted
stock diffusion. This includes a cell ending at expiry. -/
theorem callCellLoss_ae_eq_integral (hB : IsPreBrownianReal B Q)
    (hBm : ∀ u, Measurable (B u)) (hBc : ∀ ω, Continuous fun u ↦ B u ω)
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hsu : s ≤ u) (hu : u ≤ T) :
    callCellLoss K r σ S₀ T B s u =ᵐ[Q]
      ⇑(itoIntegralCLM (hB.isFilteredPreBrownian hBm) T
        (callCellLossLp hB hBm hBc K r σ S₀ T s u)) := by
  let Δ := δ s
  let φ := stockVol hB hBm hBc T S₀ σ
  let ψ := deltaHedgeLp hB hBm hBc T K r σ S₀
  let F := bandRestrict T s u φ
  have hΔ : Measurable[natFiltration hBm s] Δ :=
    (stronglyMeasurable_hedgeDelta (measurable_pathAssets_natFiltration hBm S₀ r σ () s)).measurable
  have hbd (ω : Ω) : |Δ ω| ≤ 1 := norm_hedgeDelta_le_one s ω
  have hgain (v : ℝ≥0) (hv : v ≤ T) : (fun ω ↦ pathAssets S₀ 0 σ B () v ω) =ᵐ[Q]
      fun ω ↦ S₀ + itoProcessCLM (hB.isFilteredPreBrownian hBm) T v φ ω :=
    (pricePath_stockVol_ae_eq hB hBm hBc T S₀ σ hv).symm
  have hs := discounted_bsCallPrice_ae_eq (r := r) hB hBm hBc hT hS hK hσ (hsu.trans hu)
  have hu' := discounted_bsCallPrice_ae_eq (r := r) hB hBm hBc hT hS hK hσ hu
  unfold callCellLossLp
  rw [map_sub, itoIntegralCLM_bandRestrict _ T ψ (hsu.trans hu) hu]
  filter_upwards [Lp.coeFn_sub
      (itoProcessCLM (hB.isFilteredPreBrownian hBm) T u ψ - itoProcessCLM
        (hB.isFilteredPreBrownian hBm) T s ψ)
      (itoIntegralCLM (hB.isFilteredPreBrownian hBm) T (smulAdapted T s Δ hΔ 1 hbd F)),
    Lp.coeFn_sub (itoProcessCLM (hB.isFilteredPreBrownian hBm) T u ψ)
      (itoProcessCLM (hB.isFilteredPreBrownian hBm) T s ψ),
    itoIntegralCLM_smulAdapted (hB := hB.isFilteredPreBrownian hBm) T s Δ hΔ 1 hbd F
      (bandRestrict_eq_zero_of_le T s u hsu φ), hs, hu', hgain s (hsu.trans hu), hgain u hu,
    Lp.coeFn_sub (itoProcessCLM (hB.isFilteredPreBrownian hBm) T u φ)
      (itoProcessCLM (hB.isFilteredPreBrownian hBm) T s φ)]
    with ω hsub hψ hsmul hcs hcu hgs hgu hφ
  change callCellLoss K r σ S₀ T B s u ω =
    (⇑(itoProcessCLM (hB.isFilteredPreBrownian hBm) T u ψ - itoProcessCLM
    (hB.isFilteredPreBrownian hBm) T s ψ -
      itoIntegralCLM (hB.isFilteredPreBrownian hBm) T (smulAdapted T s Δ hΔ 1 hbd F))) ω
  rw [hsub, Pi.sub_apply, hψ, Pi.sub_apply, hsmul, show F = _ from rfl,
    itoIntegralCLM_bandRestrict _ T φ (hsu.trans hu) hu, hφ, Pi.sub_apply]
  unfold callCellLoss
  rw [show Real.exp (-r * s) * bsCallPrice K r σ (pathAssets S₀ r σ B () s ω) (T - s) = _ from hcs,
    show Real.exp (-r * u) * bsCallPrice K r σ (pathAssets S₀ r σ B () u ω) (T - u) = _ from hcu,
    show pathAssets S₀ 0 σ B () s ω = _ from hgs, show pathAssets S₀ 0 σ B () u ω = _ from hgu]
  ring

end MathFinLib.Contracts.BlackScholes
