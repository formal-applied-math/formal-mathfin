/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Completeness
public import MathFinLib.Pricing.FundedHedge
import MathFinLib.Models.Jumps.JumpDiffusionBrownian
import MathFinLib.Models.BlackScholes.DeltaHedge
import BrownianMotion.Gaussian.StochasticProcesses

/-!
# The Black–Scholes price process in the physical market

The conditional Gaussian formulas under the Girsanov measure determine
`Market.priceAt` under every pricing measure, at each fixed date before
maturity. The deflator in the market uses time zero. A single cash flow at
maturity therefore introduces a factor of the time-`t` deflator, which
cancels when converting its conditional value back to price.

The hedge is an admissible limit of gains in the physical market, with
no upper bound on the payoff. Its value under every pricing measure is
the discounted call price.

## Main results

* `priceAt_europeanCall_of_isPricingMeasure` and `priceAt_europeanPut_of_isPricingMeasure`
  evaluate the contracts at the current spot and remaining maturity.
* `exists_admissibleGain_europeanCall` finances the call from its Black–Scholes value.
* `exists_admissibleGain_callStrip` finances a finite strip of calls with different payment
  dates: at each date the account is the payments made plus the value of the calls still alive.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II*][ShreveSCFII]
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

Black–Scholes, conditional expectation, self-financing, European option, JEL G13, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open MathFinLib MathFinLib.Market MathFinLib.ItoIntegralL2
open MathFinLib.ItoIntegralProcessContinuousModification

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hW : IsPreBrownianReal W μ)
    (hWmeas : ∀ t, Measurable (W t)) (hWcont : ∀ ω, Continuous fun t ↦ W t ω)
    {S_0 K m r σ : ℝ} {t T : ℝ≥0} {Q : Measure Ω}

include hW hWcont

/-- Transfer a conditional formula for a single payment under a Brownian
pricing law to the physical market under an arbitrary pricing measure. -/
lemma priceAt_eq_of_condExp (hS₀ : 0 < S_0) (hσ : 0 < σ) (ht : t ≤ T)
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q)
    {c : Contract Unit} (hfix : c.FixedDated) (hobs : ∀ p ∈ c.obsList, p.2 ≤ T)
    (hd : ∀ s ∈ c.dates, s ≤ T) (f v : ℝ → ℝ) (hv : Measurable v)
    (hc : ∀ D s, c.pathPV D s = D T * f (s () T))
    (hval : ∀ (G : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsFilteredPreBrownian B (natFiltration hWmeas) G →
      G[fun ω ↦ Real.exp (-r * (T - t : ℝ≥0)) * f (pathAssets S_0 r σ B () T ω) |
        natFiltration hWmeas t] =ᵐ[G] fun ω ↦ v (pathAssets S_0 r σ B () t ω)) :
    let M := market μ hWmeas S_0 m r σ
    M.priceAt Q t c =ᵐ[Q] fun ω ↦ v (M.asset () t ω) := by
  let M := market μ hWmeas S_0 m r σ
  let θ := (m - r) / σ
  let G := constGirsanovMeasure hW hWmeas θ T
  let B := girsanovDriver W θ T
  let Y (ω) := Real.exp (-r * (T - t : ℝ≥0)) * f (pathAssets S_0 r σ B () T ω)
  let F (ω) := c.pathPV (fun u ↦ M.deflator u ω) (scenarioAt M.asset ω)
  have := hQ.isProb
  have : IsProbabilityMeasure G := constGirsanovMeasure_isProbabilityMeasure hW hWmeas θ T
  have hB : IsFilteredPreBrownian B M.𝓕 G := isFilteredPreBrownian_girsanovDriver hW hWmeas θ T
  have hpath {u} (hu : u ≤ T) : M.asset () u =ᵐ[G] pathAssets S_0 r σ B () u :=
    ae_of_all _ (pathAssets_eq_girsanovDriver (W := W) (S_0 := S_0) (m := m) (r := r) hσ.ne' hu)
  have hF : F =ᵐ[G] Real.exp (-r * t) • Y := by
    filter_upwards [hpath le_rfl] with ω hw
    dsimp only [F, Y, Pi.smul_apply, smul_eq_mul]
    rw [hc, show M.deflator T ω = _ from deflator_market μ hWmeas S_0 m r σ T ω]
    change Real.exp _ * f (M.asset () T ω) = _
    rw [hw, ← mul_assoc, ← Real.exp_add, NNReal.coe_sub ht]
    ring_nf
  have he : G[F | M.𝓕 t] =ᵐ[G] Real.exp (-r * t) • G[Y | M.𝓕 t] :=
    (condExp_congr_ae hF).trans (condExp_smul _ _ _)
  have hp : M.priceAt G t c =ᵐ[G] fun ω ↦ v (M.asset () t ω) := by
    have hy : G[Y | M.𝓕 t] =ᵐ[G] fun ω ↦ v (pathAssets S_0 r σ B () t ω) := hval G B hB
    filter_upwards [he, hy, hpath ht] with ω h₁ h₂ hw
    change G[F | M.𝓕 t] ω / M.deflator t ω = _
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, hw,
      show M.deflator t ω = _ from deflator_market μ hWmeas S_0 m r σ t ω]
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  have h : Q.trim (M.𝓕.le T) = G.trim (M.𝓕.le T) :=
    trim_eq_of_isPricingMeasure hW hWmeas hWcont hS₀.ne' hσ.ne' le_rfl hQ
  refine (M.priceAt_contract_eq_of_trim_eq hfix hobs hd ht h.symm).symm.trans ?_
  refine ae_eq_of_ae_eq_trim (hm := M.𝓕.le T) ?_
  rw [h]
  exact ae_eq_trim_of_measurable _ ((M.measurable_priceAt G t c).mono (M.𝓕.mono ht) le_rfl)
    (hv.comp ((M.asset_adapted () t).mono (M.𝓕.mono ht)).measurable) hp

/-- **Conditional call price.** The current spot and time remaining give
the price at every fixed date before maturity, under every pricing measure. -/
theorem priceAt_europeanCall_of_isPricingMeasure (hS₀ : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (ht : t < T)
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    let M := market μ hWmeas S_0 m r σ
    M.priceAt Q t (europeanCall K T) =ᵐ[Q]
      fun ω ↦ bsCallFormula K r σ (M.asset () t ω) (T - t : ℝ≥0) := by
  refine priceAt_eq_of_condExp hW hWmeas hWcont hS₀ hσ ht.le hQ ?_ ?_ ?_
    (fun s ↦ max (s - K) 0) _ (measurable_bsCallFormula_spot K r σ _)
    (fun D s ↦ pathPV_europeanCall D s K T) ?_
  · simp [europeanCall, Contract.FixedDated]
  · simp [obsList_europeanCall]
  · simp [europeanCall, Contract.dates]
  · intro G B hB
    exact IsFilteredPreBrownian.condExp_call_eq_bsCallFormula (P := G) (𝓕 := natFiltration hWmeas)
      (B := B) (r := r) hS₀ hK hσ ht

/-- **Conditional put price** at the current spot and time remaining. -/
theorem priceAt_europeanPut_of_isPricingMeasure (hS₀ : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (ht : t < T)
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) :
    let M := market μ hWmeas S_0 m r σ
    M.priceAt Q t (europeanPut K T) =ᵐ[Q]
      fun ω ↦ bsPutFormula K r σ (M.asset () t ω) (T - t : ℝ≥0) := by
  refine priceAt_eq_of_condExp hW hWmeas hWcont hS₀ hσ ht.le hQ ?_ ?_ ?_
    (fun s ↦ max (K - s) 0) _ (measurable_bsPutFormula_spot K r σ _) ?_ ?_
  · simp [europeanPut, Contract.FixedDated]
  · simp [europeanPut, europeanPutPayoff, Contract.obsList, Payoff.obsList]
  · simp [europeanPut, Contract.dates]
  · intro D s
    simp [europeanPut, europeanPutPayoff, Contract.pathPV_pay, Payoff.eval]
  · intro G B hB
    exact (IsFilteredPreBrownian.condExp_put_eq_bsPut (P := G) (𝓕 := natFiltration hWmeas)
      (B := B) (r := r) hS₀ hK hσ ht).trans (ae_of_all _ fun _ ↦ by
        simp only [pathAssets, bsPutFormula, neg_mul])

omit hW [IsProbabilityMeasure μ] in
/-- The call formula is continuous in the time remaining along every
physical price path before maturity. -/
lemma continuous_discounted_call (hS₀ : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (ω : Ω) :
    Continuous fun t : Iio T ↦ Real.exp (-r * t.val) *
      bsCallFormula K r σ ((market μ hWmeas S_0 m r σ).asset () t ω) (T - t.val : ℝ≥0) := by
  let g (t : Iio T) := (market μ hWmeas S_0 m r σ).asset () t ω
  let τ (t : Iio T) := ((T - t.val : ℝ≥0) : ℝ)
  have hg : Continuous g := by
    have hw := hWcont ω
    simp only [g, market, pathAssets]
    fun_prop
  have hτ : Continuous τ := by
    unfold τ
    fun_prop
  have hd := continuous_bsd1_comp (r := r) hK hσ hg
    (fun _ ↦ mul_pos hS₀ (Real.exp_pos _)) hτ fun x ↦ NNReal.coe_pos.mpr
      (tsub_pos_of_lt x.property)
  change Continuous fun t : Iio T ↦ Real.exp (-r * t.val) * bsCallFormula K r σ (g t) (τ t)
  have hd' : Continuous fun t ↦ bsd2 (g t) K r σ (τ t) :=
    hd.sub (continuous_const.mul (Real.continuous_sqrt.comp hτ))
  exact Continuous.mul (by fun_prop) ((hg.mul (continuous_Phi.comp hd)).sub
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hτ).neg)).mul
      (continuous_Phi.comp hd')))

/-- **The Black–Scholes call hedge in the physical market.** The initial price
plus a gain with bounded losses delivers the discounted payoff. Outside one
null event it follows the discounted formula at every date before expiry.
Under each pricing measure this wealth process is a martingale. -/
theorem exists_admissibleGain_europeanCall (hS₀ : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < (T : ℝ)) :
    let M := market μ hWmeas S_0 m r σ
    let a := bsCallPrice K r σ S_0 T
    ∃ X, IsAdmissibleGain (M.intervalFiltration T) μ (M.continuousGains T) X ∧
      (∀ᵐ ω ∂μ, a + X ⊤ ω = Real.exp (-r * T) * max (M.asset () T ω - K) 0 ∧
        ∀ t : Icc 0 T, t.val < T → a + X t ω =
          Real.exp (-r * t.val) * bsCallFormula K r σ (M.asset () t ω) (T - t.val : ℝ≥0)) ∧
      ∀ R, M.IsPricingMeasure T R →
        Martingale (fun t ω ↦ a + X t ω) (M.intervalFiltration T) R := by
  let M := market μ hWmeas S_0 m r σ
  let a := bsCallPrice K r σ S_0 T
  let G := constGirsanovMeasure hW hWmeas ((m - r) / σ) T
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  have hG : M.IsPricingMeasure T G := isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' le_rfl
  have hg : IsEquivProbMeasure μ G := isEquivProbMeasure_constGirsanovMeasure hW hWmeas _ _
  have hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T) :=
    continuousOn_deflated_market hWmeas hWcont
  have hN (ω) : M.numeraire 0 ω = 1 := by simp [M, market]
  obtain ⟨X, hx, he, hv⟩ := hG.replicates_europeanCall hc
    (existsUnique_pricingLaw hW hWmeas hWcont hS₀.ne' hσ.ne') hN hK.le
  have hprice : M.price G (europeanCall K T) = a :=
    price_europeanCall_eq_bsCallPrice_of_isPricingMeasure hW hWmeas hWcont hS₀ hσ hT hG
  rw [hprice] at he hv
  let e (t : Iio T) : Icc 0 T := ⟨t, zero_le, t.property.le⟩
  let V (t : Iio T) (ω) := a + X (e t) ω
  let F (t : Iio T) (ω) := Real.exp (-r * t.val) *
    bsCallFormula K r σ (M.asset () t ω) (T - t.val : ℝ≥0)
  have hmod (t : Iio T) : V t =ᵐ[μ] F t := by
    apply hg.ac'.ae_eq
    filter_upwards [(hv G hG).2 (e t),
      priceAt_europeanCall_of_isPricingMeasure hW hWmeas hWcont hS₀ hK hσ t.property hG]
      with ω h₁ h₂
    change M.deflator t ω * M.priceAt G t (europeanCall K T) ω = V t ω at h₁
    rw [← h₁, h₂, show M.deflator t ω = _ from deflator_market μ hWmeas S_0 m r σ t ω]
  have hpath := hx.continuous (isStableProcessSpace_localizedGains
    (M.stronglyAdapted_interval T) fun i ω ↦ continuousOn_iff_continuous_domRestrict.mp (hc i ω))
  have hV : ∀ᵐ ω ∂μ, Continuous fun t ↦ V t ω :=
    hpath.mono fun _ hw ↦ continuous_const.add (hw.comp
      (continuous_subtype_val.subtype_mk (fun t ↦ (e t).property)))
  have hF : ∀ᵐ ω ∂μ, Continuous fun t ↦ F t ω :=
    ae_of_all _ (continuous_discounted_call hWmeas hWcont hS₀ hK hσ)
  refine ⟨X, hx, ?_, fun R hR ↦ (hv R hR).1⟩
  filter_upwards [he, indistinguishable_of_modification hV hF hmod] with ω he' hω
  refine ⟨?_, fun t ht ↦ hω ⟨t, ht⟩⟩
  rw [he', add_sub_cancel, show M.deflator T ω = _ from deflator_market μ hWmeas S_0 m r σ T ω]

/-- **The funded hedge of a strip of calls.** For calls with positive strikes paying at positive
dates up to `T`, the sum of their Black–Scholes values plus one admissible gain delivers the
discounted payoffs. Under each pricing measure and at each date, the ex-dividend price of the
strip is the Black–Scholes value of the calls not yet paid, and the account is the discounted
payments made plus the discounted value of those calls. -/
theorem exists_admissibleGain_callStrip (hS₀ : 0 < S_0) (hσ : 0 < σ) (strike : ℕ → ℝ)
    (date : ℕ → ℝ≥0) (n : ℕ) (hK : ∀ i < n, 0 < strike i) (hd₀ : ∀ i < n, 0 < date i)
    (hdT : ∀ i < n, date i ≤ T) :
    let M := market μ hWmeas S_0 m r σ
    let c := payFlows date (fun i ↦ europeanCallPayoff (strike i) (date i)) n
    let a := ∑ i ∈ Finset.range n, bsCallPrice (strike i) r σ S_0 (date i)
    ∃ X, IsAdmissibleGain (M.intervalFiltration T) μ (M.continuousGains T) X ∧
      X ⊤ =ᵐ[μ] (fun ω ↦ M.cashflowPV c ω - a) ∧
      ∀ R, M.IsPricingMeasure T R → ∀ t : Icc 0 T,
        let C := fun ω ↦ ∑ i ∈ (Finset.range n).filter (fun i ↦ t.val < date i),
          bsCallFormula (strike i) r σ (M.asset () t ω) (date i - t.val : ℝ≥0)
        M.exDividendPriceAt R t c =ᵐ[R] C ∧
          (fun ω ↦ a + X t ω) =ᵐ[R] fun ω ↦ M.paidPV t c ω + Real.exp (-r * t.val) * C ω := by
  intro M c a
  have : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure μ)
  let G := constGirsanovMeasure hW hWmeas ((m - r) / σ) T
  have hG : M.IsPricingMeasure T G := isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' le_rfl
  have hN (ω) : M.numeraire 0 ω = 1 := by simp [M, market]
  have heval (i : ℕ) (ω : Ω) :
      (europeanCallPayoff (strike i) (date i)).eval (scenarioAt M.asset ω)
        = max (M.asset () (date i) ω - strike i) 0 := by
    simp [europeanCallPayoff, Payoff.eval, scenarioAt]
  have hint (R : Measure Ω) (hR : M.IsPricingMeasure T R) (i : ℕ) (hi : i < n) :
      Integrable (fun ω ↦ M.deflator (date i) ω *
        (europeanCallPayoff (strike i) (date i)).eval (scenarioAt M.asset ω)) R := by
    simp only [heval]
    exact (hR.mono (hdT i hi)).integrable_deflator_mul_call hN (hK i hi).le ()
  have hobs (i : ℕ) (hi : i < n) :
      ∀ p ∈ (europeanCallPayoff (strike i) (date i)).obsList, p.2 ≤ date i := by
    simp [europeanCallPayoff, Payoff.obsList]
  have hsum : M.cashflowPV c = fun ω ↦ ∑ i ∈ Finset.range n, M.deflator (date i) ω *
      (europeanCallPayoff (strike i) (date i)).eval (scenarioAt M.asset ω) := by
    funext ω
    rw [Market.cashflowPV, HasCashflows.pathPV_contract, pathPV_payFlows]
  have hprice : M.price G c = a := by
    rw [Market.price_eq_integral_cashflowPV, hsum,
      integral_finsetSum _ fun i hi ↦ hint G hG i (Finset.mem_range.mp hi)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := Finset.mem_range.mp hi
    rw [← price_europeanCall_eq_bsCallPrice hW hWmeas (m := m) (hdT i hi) hσ.ne'
      (NNReal.coe_pos.mpr (hd₀ i hi)), Market.price_eq_integral_cashflowPV]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Market.cashflowPV, HasCashflows.pathPV_contract, europeanCall, Contract.pathPV_pay]
    rfl
  obtain ⟨X, hx, he, h⟩ := hG.exists_admissibleGain_deflatedGains
    (continuousOn_deflated_market hWmeas hWcont)
    (existsUnique_pricingLaw hW hWmeas hWcont hS₀.ne' hσ.ne')
    (c := c) (b := 0) (payFlows_fixedDated _ _ _)
    (obsList_payFlows_le _ _ _ fun i hi p hp ↦ (hobs i hi p hp).trans (hdT i hi))
    (dates_payFlows_le _ _ _ hdT)
    (ae_of_all _ fun ω ↦ by
      rw [hsum]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (M.deflator_pos _ _).le ?_
      rw [heval]
      exact le_max_right _ _)
    (by
      rw [hsum]
      exact integrable_finsetSum _ fun i hi ↦ hint G hG i (Finset.mem_range.mp hi))
  rw [hprice] at he h
  refine ⟨X, hx, he, fun R hR t ↦ ?_⟩
  intro C
  have := hR.isProb
  have hI : M.CashflowValueInputs R c :=
    Market.CashflowValueInputs.payFlows M date _ n hobs (hint R hR)
  have hex : M.exDividendPriceAt R t c =ᵐ[R] C := by
    have hone : ∀ᵐ ω ∂R, ∀ i ∈ (Finset.range n).filter (fun i ↦ t.val < date i),
        R[fun v ↦ M.deflator (date i) v *
            (europeanCallPayoff (strike i) (date i)).eval (scenarioAt M.asset v) | M.𝓕 t] ω
          = M.deflator t ω * bsCallFormula (strike i) r σ (M.asset () t ω)
              (date i - t.val : ℝ≥0) := by
      refine (Finset.eventually_all _).2 fun i hi ↦ ?_
      obtain ⟨hin, hti⟩ := Finset.mem_filter.mp hi
      have hin := Finset.mem_range.mp hin
      have hcall : M.cashflowPV (europeanCall (strike i) (date i)) = fun v ↦
          M.deflator (date i) v *
            (europeanCallPayoff (strike i) (date i)).eval (scenarioAt M.asset v) := by
        funext v
        simp only [Market.cashflowPV, HasCashflows.pathPV_contract, europeanCall,
          Contract.pathPV_pay]
      filter_upwards [priceAt_europeanCall_of_isPricingMeasure hW hWmeas hWcont hS₀ (hK i hin) hσ
        hti (hR.mono (hdT i hin))] with ω hω
      rw [← hcall, ← hω, M.deflator_mul_priceAt]
      rfl
    filter_upwards [Market.exDividendPriceAt_payFlows M date
      (fun i ↦ europeanCallPayoff (strike i) (date i)) n (hint R hR) t, hone] with ω h₁ h₂
    rw [h₁, Finset.sum_congr rfl h₂, ← Finset.mul_sum,
      mul_div_cancel_left₀ _ (M.deflator_pos t ω).ne']
  refine ⟨hex, ?_⟩
  filter_upwards [(h R hR hI t).1, hex] with ω h₁ h₂
  rw [h₁, Market.deflatedGains, Pi.add_apply, h₂,
    show M.deflator t ω = _ from deflator_market μ hWmeas S_0 m r σ t ω]

end MathFinLib.Contracts.BlackScholes
