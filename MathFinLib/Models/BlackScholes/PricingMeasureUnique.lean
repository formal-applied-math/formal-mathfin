/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Probability.Brownian.MartingaleMeasureUniqueness
public import MathFinLib.Probability.Brownian.Ito.ItoFormulaGBM
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralBrownian
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralRiemannBridgeAdapted

/-!
# Black–Scholes pricing measures with a square-integrable or bounded density

The Girsanov measure `Q*` of the market price of risk `θ = (m − r)/σ` is a pricing measure of the
Black–Scholes market (`isPricingMeasure_constGirsanovMeasure`). Every pricing measure whose
density with respect to `Q*` is square-integrable agrees with `Q*` on `𝓕_T`. The measures
therefore agree on expectations of integrable discounted payoffs measurable at maturity.
For positive spot, strike, volatility and maturity the call price is `S₀ Φ(d₁) − K e^{−rT} Φ(d₂)`.

## The argument

Under `Q*` the process `W*_u = W_u + θ min(u, H)` is a pre-Brownian motion with the same natural
filtration as `W` (`isPreBrownianReal_girsanovDriver`, `natFiltration_girsanovDriver`): it agrees
for each `u` almost surely with `B^θ`, which is Brownian under `Q*`. On `[0, T]`, `T ≤ H`, the
deflated asset is pointwise `S₀ exp(σ W*_u − σ²u/2)` (`deflated_market_eq_girsanovDriver`), the
discounted geometric Brownian motion of the driver `W*`, whose increment is the Itô integral of
`σ S̃` (`discountedGBM_eq_itoIntegral`). The abstract uniqueness theorem
`trim_eq_of_martingale_withDensity` for martingale measures on a Brownian filtration then applies.

## Main definitions

* `BlackScholes.girsanovDriver`: the driver `W_u + θ min(u, H)`, a pre-Brownian motion under the
  Girsanov measure.

## Main results

* `BlackScholes.trim_eq_of_isPricingMeasure_withDensity`: a pricing measure `Q = D·Q*` of the
  market with `D ∈ L²(Q*)` agrees with `Q*` on `𝓕_T`.
* `BlackScholes.price_europeanCall_of_isPricingMeasure_withDensity`: it prices the European call at
  the Black–Scholes formula.
* `BlackScholes.exists_memLp_two_density_of_bdd`: a bounded density `D` against the physical
  measure is a square-integrable density `D/Z_H` against `Q*`, since `1/Z_H` is integrable
  (`integrable_inv_ZTpred_const`: `1/Z_H(θ) = exp(θ²H)·Z_H(−θ)`).
* `BlackScholes.price_europeanCall_of_isPricingMeasure_bdd`: a pricing measure `D·μ` with
  `0 ≤ D ≤ C` prices the European call at the Black–Scholes formula.

The later module `MathFinLib.Models.BlackScholes.Completeness` removes the density restrictions
using the bounded-change test. The Brownian motion has continuous paths, with `σ > 0` and
`S₀ > 0`.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 5.4
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.4
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.8

## Tags

Black–Scholes market, uniqueness of the risk-neutral measure, pricing measure, Girsanov theorem,
martingale representation, European call, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
open MathFinLib ItoIntegralL2 ItoIntegralProcessContinuousModification

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- **The driver of the Girsanov measure**: `W*_u = W_u + θ min(u, H)`. Under the Girsanov measure
`Q*` of the constant price of risk `θ` at the horizon `H` it is a Brownian motion; the drift stops
at the horizon, where `Z_H` stops. -/
def girsanovDriver (W : ℝ≥0 → Ω → ℝ) (θ : ℝ) (H : ℝ≥0) (u : ℝ≥0) (ω : Ω) : ℝ :=
  W u ω + θ * (min u H : ℝ≥0)

lemma measurable_girsanovDriver (hWmeas : ∀ t, Measurable (W t)) (θ : ℝ) (H u : ℝ≥0) :
    Measurable (girsanovDriver W θ H u) :=
  (hWmeas u).add_const _

omit mΩ in
lemma continuous_girsanovDriver (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) (θ : ℝ) (H : ℝ≥0)
    (ω : Ω) : Continuous fun u ↦ girsanovDriver W θ H u ω :=
  (hWcont ω).add (continuous_const.mul (NNReal.continuous_coe.comp (continuous_id.min
    continuous_const)))

/-- The driver and `W` generate the same filtration: it is a deterministic shift at each time. -/
lemma natFiltration_girsanovDriver (hWmeas : ∀ t, Measurable (W t)) (θ : ℝ) (H : ℝ≥0) :
    natFiltration (measurable_girsanovDriver hWmeas θ H) = natFiltration hWmeas := by
  refine le_antisymm (fun t ↦ ?_) fun t ↦ ?_
  · refine iSup₂_le fun j hj ↦ Measurable.comap_le ?_
    exact ((stronglyAdapted_natFiltration hWmeas j).mono
      ((natFiltration hWmeas).mono hj)).measurable.add_const _
  · refine iSup₂_le fun j hj ↦ Measurable.comap_le ?_
    have := ((stronglyAdapted_natFiltration (measurable_girsanovDriver hWmeas θ H) j).mono
      ((natFiltration (measurable_girsanovDriver hWmeas θ H)).mono hj)).measurable.sub_const
      (θ * (min j H : ℝ≥0))
    simpa [girsanovDriver] using this

variable (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))

/-- `B^θ` is, at every date, the driver: for `u ≤ H` by `constBtheta_drift_ae`, and past `H` the
drift of `B^θ` is frozen (`driftContinuousMod_of_ge`) at its value at `H`. -/
lemma constBtheta_ae_eq_girsanovDriver (θ : ℝ) (H u : ℝ≥0) :
    constBtheta (μ := μ) hWmeas θ H u =ᵐ[μ] girsanovDriver W θ H u := by
  rcases le_total u H with huH | hHu
  · filter_upwards [constBtheta_drift_ae (μ := μ) hWmeas θ H huH] with ω hω
    rw [hω, girsanovDriver, min_eq_left huH]
  · filter_upwards [constBtheta_drift_ae (μ := μ) hWmeas θ H le_rfl] with ω hω
    have hfrozen := driftContinuousMod_of_ge H hWmeas
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
        (fun _ _ ↦ le_rfl)) hHu ω
    simp only [constBtheta, BthetaPred] at hω ⊢
    rw [hfrozen, girsanovDriver, min_eq_right hHu]
    linarith

include hW in
/-- **The driver is a pre-Brownian motion under the Girsanov measure.** -/
theorem isPreBrownianReal_girsanovDriver (θ : ℝ) (H : ℝ≥0) :
    IsPreBrownianReal (girsanovDriver W θ H) (constGirsanovMeasure hW hWmeas θ H) :=
  (isPreBrownianReal_constBtheta hW hWmeas θ H).congr fun u ↦
    (withDensity_absolutelyContinuous _ _).ae_le
      (constBtheta_ae_eq_girsanovDriver (μ := μ) hWmeas θ H u)

/-- The Doléans density `Z_H(θ)` of the constant integrand `θ` at the horizon `H` (`ZTpred` for
`θ`), the density of the Girsanov measure `constGirsanovMeasure`. -/
noncomputable abbrev ZTconst (θ : ℝ) (H : ℝ≥0) : Ω → ℝ :=
  ZTpred hW H hWmeas (isStronglyPredictable_const hWmeas θ) (fun _ _ ↦ le_rfl)

variable {S_0 m r σ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- On `[0, H]` the deflated asset is `S₀ exp(σ W*_u − σ²u/2)`, the discounted geometric Brownian
motion of the driver: the drift `m − r` is `σθ`. -/
lemma deflated_market_eq_girsanovDriver (hσ : σ ≠ 0) {H u : ℝ≥0} (hu : u ≤ H) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).deflated () u ω
      = S_0 * Real.exp (-(σ ^ 2 / 2) * u + σ * girsanovDriver W ((m - r) / σ) H u ω) := by
  rw [deflated_market, girsanovDriver, min_eq_left hu]
  congr 2
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- Up to the Girsanov horizon, the physical stock agrees pointwise with the
risk-neutral stock driven by the shifted Brownian motion. -/
theorem market_asset_eq_girsanovDriver (hσ : σ ≠ 0) {H t : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    (market μ hWmeas S_0 m r σ).asset () t ω =
      pathAssets S_0 r σ (girsanovDriver W ((m - r) / σ) H) () t ω := by
  simp only [market, pathAssets, girsanovDriver, min_eq_left ht]
  congr 2
  field_simp [hσ]
  ring

include hW in
/-- **Uniqueness of the pricing measure with a square-integrable density.** A pricing measure `Q`
of the Black–Scholes market up to `T ≤ H` whose density with respect to the Girsanov measure
`Q*` of `θ = (m − r)/σ` is a nonnegative `D ∈ L²(Q*)` agrees with `Q*` on `𝓕_T`.

The deflated asset is the discounted geometric Brownian motion of the Brownian driver `W*` of
`Q*`, so `trim_eq_of_martingale_withDensity` applies. The unrestricted conclusion is
`trim_eq_of_isPricingMeasure` in `MathFinLib.Models.BlackScholes.Completeness`. -/
theorem trim_eq_of_isPricingMeasure_withDensity
    (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) (hS₀ : 0 < S_0) (hσ : 0 < σ) {T H : ℝ≥0}
    (hTH : T ≤ H) {Q : Measure Ω} (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q)
    (D : Lp ℝ 2 (constGirsanovMeasure hW hWmeas ((m - r) / σ) H))
    (hD : ∀ᵐ ω ∂(constGirsanovMeasure hW hWmeas ((m - r) / σ) H), 0 ≤ D ω)
    (hQD : Q = (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).withDensity
      fun ω ↦ ENNReal.ofReal (D ω)) :
    Q.trim ((market μ hWmeas S_0 m r σ).𝓕.le T)
      = (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).trim
          ((market μ hWmeas S_0 m r σ).𝓕.le T) := by
  have : IsProbabilityMeasure (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) :=
    constGirsanovMeasure_isProbabilityMeasure hW hWmeas _ H
  have : IsProbabilityMeasure Q := hQ.isProb
  have hmeas := measurable_girsanovDriver hWmeas ((m - r) / σ) H
  have hWs := isPreBrownianReal_girsanovDriver hW hWmeas ((m - r) / σ) H
  have hfil := natFiltration_girsanovDriver hWmeas ((m - r) / σ) H
  set M := market μ hWmeas S_0 m r σ with hM
  let X : ℝ≥0 → Ω → ℝ := fun t ↦ M.deflated () (min t T)
  have hXQs : Martingale X (natFiltration hmeas)
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) := by
    rw [hfil]
    exact (isPricingMeasure_constGirsanovMeasure hW hWmeas hσ.ne' hTH).martingale ()
  have hXQ : Martingale (fun t ↦ X (min t T)) (natFiltration hmeas) Q := by
    have h : Martingale (fun t ↦ M.deflated () (min t T)) (natFiltration hWmeas) Q :=
      hQ.martingale ()
    rw [hfil]
    simpa [X, min_assoc] using h
  obtain ⟨ψ, hψname, hψ⟩ := discountedGBM_eq_itoIntegral hWs hmeas
    (continuous_girsanovDriver hWcont ((m - r) / σ) H) T S_0 σ
  have hXT (ω : Ω) : X T ω
      = S_0 * Real.exp (-(σ ^ 2 / 2) * T + σ * girsanovDriver W ((m - r) / σ) H T ω) := by
    simp only [X, min_self]
    exact deflated_market_eq_girsanovDriver hWmeas hσ.ne' hTH ω
  have hX0 (ω : Ω) : X 0 ω = S_0 * Real.exp (σ * girsanovDriver W ((m - r) / σ) H 0 ω) := by
    have h := deflated_market_eq_girsanovDriver (μ := μ) (S_0 := S_0) (m := m) (r := r) hWmeas
      hσ.ne' (show (0 : ℝ≥0) ≤ H from bot_le) ω
    simpa [X] using h
  have hψ' : (fun ω ↦ X T ω - X 0 ω) =ᵐ[constGirsanovMeasure hW hWmeas ((m - r) / σ) H]
      ItoIntegralCLM.itoIntegralCLM hWs T hmeas ψ := by
    filter_upwards [hψ] with ω h
    rw [hXT, hX0]
    exact h
  have hψ0 : ∀ᵐ z ∂(trimMeasureT
      (μ := constGirsanovMeasure hW hWmeas ((m - r) / σ) H) T (natFiltration hmeas)), ψ z ≠ 0 := by
    filter_upwards [hψname] with z hz
    rw [hz]
    exact (mul_pos hσ (mul_pos hS₀ (Real.exp_pos _))).ne'
  have hX0L2 : MemLp (X 0) 2 (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) := by
    refine (memLp_const S_0).ae_eq ?_
    filter_upwards [hWs.eval_zero_ae_eq_zero] with ω h
    rw [hX0, h]
    simp
  have key := trim_eq_of_martingale_withDensity hWs hmeas
    (continuous_girsanovDriver hWcont ((m - r) / σ) H)
    T hXQs ψ hψ' hψ0 hX0L2 D hD hQD hXQ
  have hgen : ∀ F : Filtration ℝ≥0 mΩ, F = natFiltration hmeas →
      Q.trim (F.le T) = (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).trim (F.le T) := by
    rintro F rfl
    exact key
  exact hgen _ hfil.symm

include hW in
/-- A pricing measure with a square-integrable density relative to the Girsanov measure
gives the same Black–Scholes call price. The discounted payoff is measurable at maturity,
where the two measures agree. -/
theorem price_europeanCall_eq_bsCallPrice_of_isPricingMeasure_withDensity
    (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) {Q : Measure Ω}
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q)
    (D : Lp ℝ 2 (constGirsanovMeasure hW hWmeas ((m - r) / σ) H))
    (hD : ∀ᵐ ω ∂(constGirsanovMeasure hW hWmeas ((m - r) / σ) H), 0 ≤ D ω)
    (hQD : Q = (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).withDensity
      fun ω ↦ ENNReal.ofReal (D ω)) :
    (market μ hWmeas S_0 m r σ).price Q (europeanCall K T) = bsCallPrice K r σ S_0 T := by
  have htrim : Q.trim ((natFiltration hWmeas).le T)
      = (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).trim ((natFiltration hWmeas).le T) :=
    trim_eq_of_isPricingMeasure_withDensity hW hWmeas hWcont hS₀ hσ hTH hQ D hD hQD
  set F : ℝ → ℝ := fun x ↦
    Real.exp (-r * T) * max (S_0 * Real.exp ((m - σ ^ 2 / 2) * T + σ * x) - K) 0 with hF
  have hprice (P : Measure Ω) :
      (market μ hWmeas S_0 m r σ).price P (europeanCall K T) = ∫ ω, F (W T ω) ∂P := by
    rw [price_market]
    simp [europeanCall, europeanCallPayoff, Contract.value_pay, Payoff.eval,
      scenarioAt, pathAssets, hF]
  have hFm : StronglyMeasurable[natFiltration hWmeas T] fun ω ↦ F (W T ω) :=
    (by fun_prop : Continuous F).comp_stronglyMeasurable (stronglyAdapted_natFiltration hWmeas T)
  rw [hprice, integral_trim ((natFiltration hWmeas).le T) hFm, htrim,
    ← integral_trim ((natFiltration hWmeas).le T) hFm, ← hprice]
  exact price_europeanCall_eq_bsCallPrice hW hWmeas hTH hσ.ne' hT

include hW in
/-- With positive spot, strike, volatility and maturity, a pricing measure whose density
relative to the Girsanov measure is square-integrable gives the closed-form call price. -/
theorem price_europeanCall_of_isPricingMeasure_withDensity
    (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) {Q : Measure Ω}
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q)
    (D : Lp ℝ 2 (constGirsanovMeasure hW hWmeas ((m - r) / σ) H))
    (hD : ∀ᵐ ω ∂(constGirsanovMeasure hW hWmeas ((m - r) / σ) H), 0 ≤ D ω)
    (hQD : Q = (constGirsanovMeasure hW hWmeas ((m - r) / σ) H).withDensity
      fun ω ↦ ENNReal.ofReal (D ω)) :
    (market μ hWmeas S_0 m r σ).price Q (europeanCall K T)
      = S_0 * Phi (bsd1 S_0 K r σ T) - K * Real.exp (-r * T) * Phi (bsd2 S_0 K r σ T) := by
  rw [price_europeanCall_eq_bsCallPrice_of_isPricingMeasure_withDensity hW hWmeas hWcont hTH
    hS₀ hσ hT hQ D hD hQD, bsCallPrice_eq_formula hS₀ hK hσ hT, bsCallFormula, neg_mul]

/-! ### Bounded densities against the physical measure -/

section Bounded

open ItoIntegralCLM in
/-- The sliced integral of the squared constant integrand is `c²H`, on almost every path. -/
lemma ae_integral_sq_processToLpPredictable_const (c : ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∫ s in Set.Ioc (0 : ℝ≥0) H,
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas c)
        (fun _ _ ↦ le_rfl) (s, ω)) ^ 2 ∂ItoIntegralL2.timeMeasure = c ^ 2 * H := by
  filter_upwards [processToLpPredictable_ae_slice (μ := μ) H hWmeas
    (isStronglyPredictable_const hWmeas c) (fun _ _ ↦ le_rfl)] with ω h
  have h3 : ∀ᵐ s ∂(ItoIntegralL2.timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) H)),
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas c)
        (fun _ _ ↦ le_rfl) (s, ω)) ^ 2 = c ^ 2 := h.mono fun s hs ↦ by rw [hs]
  rw [integral_congr_ae h3, setIntegral_const, smul_eq_mul, measureReal_def,
    ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal (by simp), NNReal.coe_zero, sub_zero]
  ring

include hW in
/-- **The Itô integral of a constant is `θ·(W_H − W_0)`.** The uniform-partition Riemann–Itô sums
of a constant integrand telescope to `θ(W_H − W_0)` for every `n`, and they converge to the CLM
value (`itoIntegralCLM_of_bdd_adapted_cont`); the continuous and the predictable realization of
the constant integrand are the same `L²` class. No path continuity of `W` is used. -/
lemma itoIntegralCLM_processToLpPredictable_const_ae (θ : ℝ) (H : ℝ≥0) :
    ⇑(ItoIntegralCLM.itoIntegralCLM hW H hWmeas
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
        (fun _ _ ↦ le_rfl)))
      =ᵐ[μ] fun ω ↦ θ * (W H ω - W 0 ω) := by
  have hadap : ∀ t, StronglyMeasurable[(natFiltration hWmeas t : MeasurableSpace Ω)]
      (fun _ : Ω ↦ θ) := fun _ ↦ stronglyMeasurable_const
  have hcont : ∀ _ : Ω, Continuous fun _ : ℝ≥0 ↦ θ := fun _ ↦ continuous_const
  have hlim := ItoIntegralRiemannBridge.itoIntegralCLM_of_bdd_adapted_cont hW hWmeas hadap
    (θ := fun _ _ ↦ θ) hcont (C := |θ|) (fun _ _ ↦ le_rfl) H
  have hmem : MemLp (fun ω ↦ θ * (W H ω - W 0 ω)) 2 μ :=
    ((ItoIntegralBrownian.memLp_eval hW H).sub (ItoIntegralBrownian.memLp_eval hW 0)).const_mul θ
  have heq (n : ℕ) (hn : n ≠ 0) : (ItoIntegralRiemannBridge.memLp_riemannσ hW hWmeas hadap
      (θ := fun _ _ ↦ θ) (fun _ _ ↦ le_rfl) H n).toLp
        (ItoIntegralRiemannBridge.riemannσ (B := W) (fun _ _ ↦ θ) H n) = hmem.toLp _ := by
    refine (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [ItoIntegralRiemannBridge.riemannσ]
    rw [← Finset.mul_sum]
    rw [Finset.sum_range_sub (fun k ↦ W (unifPart H n k) ω), unifPart_self H hn, unifPart_zero]
  have hP : processToLp (μ := μ) H hWmeas hadap hcont (fun _ _ ↦ le_rfl)
      = processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
        (fun _ _ ↦ le_rfl) :=
    Lp.ext ((processToLp_coeFn (μ := μ) H hWmeas hadap hcont (fun _ _ ↦ le_rfl)).trans
      (processToLpPredictable_coeFn (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
        (fun _ _ ↦ le_rfl)).symm)
  rw [← hP, tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ (heq n (by omega)).symm⟩))]
  exact hmem.coeFn_toLp

include hW in
/-- **The constant Doléans density is the Wald density.** `Z_H(θ) = exp(−θW_H − ½θ²H)` almost
surely: the Itô integral of a constant is `θW_H` and its bracket is `θ²H`. -/
lemma ae_ZTconst_eq_wald (θ : ℝ) (H : ℝ≥0) :
    ZTconst hW hWmeas θ H =ᵐ[μ] fun ω ↦ Real.exp (-θ * W H ω - θ ^ 2 * (H : ℝ) / 2) := by
  filter_upwards [itoIntegralCLM_processToLpPredictable_const_ae hW hWmeas θ H,
    ae_integral_sq_processToLpPredictable_const (μ := μ) hWmeas θ H,
    hW.eval_zero_ae_eq_zero] with ω h1 h2 h0
  simp only [ZTconst, ZTpred, contDoleansExp, itoIntPred]
  rw [h1, h2, h0]
  congr 1
  ring

include hW in
/-- **One constant-`θ` Girsanov measure.** `constGirsanovMeasure` is `μ.withDensity` of the Wald
density `exp(−θW_H − ½θ²H)`, the measure of `Btheta_isBrownianOn`. -/
lemma constGirsanovMeasure_eq_withDensity_wald (θ : ℝ) (H : ℝ≥0) :
    constGirsanovMeasure hW hWmeas θ H
      = μ.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-θ * W H ω - θ ^ 2 * (H : ℝ) / 2)) :=
  withDensity_congr_ae ((ae_ZTconst_eq_wald hW hWmeas θ H).mono fun _ h ↦ congrArg ENNReal.ofReal h)

include hW in
/-- **The Doléans densities of `θ` and `−θ` multiply to a constant.** For the constant integrand
the Itô integral is odd and the bracket is `θ²H`, so `Z_H(θ)·Z_H(−θ) = exp(−θ²H)` almost surely. -/
lemma ae_mul_ZTpred_const_neg (θ : ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ZTconst hW hWmeas θ H ω * ZTconst hW hWmeas (-θ) H ω = Real.exp (-(θ ^ 2 * H)) := by
  have hP := processToLpPredictable_neg (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
    (isStronglyPredictable_const hWmeas (-θ)) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) fun _ _ ↦ rfl
  filter_upwards [ae_integral_sq_processToLpPredictable_const (μ := μ) hWmeas θ H,
    ae_integral_sq_processToLpPredictable_const (μ := μ) hWmeas (-θ) H,
    Lp.coeFn_neg (ItoIntegralCLM.itoIntegralCLM hW H hWmeas
      (processToLpPredictable (μ := μ) H hWmeas (isStronglyPredictable_const hWmeas θ)
        (fun _ _ ↦ le_rfl)))] with ω h1 h2 h3
  simp only [ZTconst, ZTpred, contDoleansExp, itoIntPred]
  rw [h1, h2, ← Real.exp_add, hP, map_neg, h3]
  congr 1
  simp only [Pi.neg_apply]
  ring

include hW in
/-- **The inverse Doléans density is integrable.** `1/Z_H(θ) = exp(θ²H)·Z_H(−θ)` almost surely
(`ae_mul_ZTpred_const_neg`), and `Z_H(−θ)` is integrable. -/
lemma integrable_inv_ZTpred_const (θ : ℝ) (H : ℝ≥0) :
    Integrable (fun ω ↦ (ZTconst hW hWmeas θ H ω)⁻¹) μ := by
  obtain ⟨V, hV⟩ := exists_approxSeq (μ := μ) hWmeas H
    (isStronglyPredictable_const hWmeas (-θ)) (fun _ _ ↦ le_rfl)
  have h := (memLp_ZTpred_one hW hWmeas H (isStronglyPredictable_const hWmeas (-θ))
    (fun _ _ ↦ le_rfl) V hV).integrable le_rfl
  refine (h.const_mul (Real.exp (θ ^ 2 * H))).congr ?_
  filter_upwards [ae_mul_ZTpred_const_neg hW hWmeas θ H] with ω hω
  exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc, mul_comm _ (ZTconst hW hWmeas θ H ω), hω,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero])

include hW in
/-- **A bounded density against the physical measure is a square-integrable density against the
Girsanov measure.** If `Q = D·μ` with `0 ≤ D ≤ C`, then `Q = D'·Q*` with `D' = D/Z_H`, and
`𝔼_{Q*}[D'²] = 𝔼_μ[D²/Z_H] ≤ C² 𝔼_μ[1/Z_H] < ∞` (`integrable_inv_ZTpred_const`): the instance
`exists_memLp_two_withDensity_of_bdd` at `Z = Z_H(θ)`. -/
lemma exists_memLp_two_density_of_bdd (θ : ℝ) (H : ℝ≥0) {D : Ω → ℝ} (hDm : Measurable D)
    (hD0 : ∀ ω, 0 ≤ D ω) {C : ℝ} (hDC : ∀ ω, D ω ≤ C)
    {Q : Measure Ω} (hQD : Q = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω)) :
    ∃ D' : Lp ℝ 2 (constGirsanovMeasure hW hWmeas θ H),
      (∀ᵐ ω ∂(constGirsanovMeasure hW hWmeas θ H), 0 ≤ D' ω) ∧
      Q = (constGirsanovMeasure hW hWmeas θ H).withDensity fun ω ↦ ENNReal.ofReal (D' ω) := by
  have hZ := aestronglyMeasurable_ZTpred hW hWmeas (isStronglyPredictable_const hWmeas θ)
    (fun _ _ ↦ le_rfl) H
  exact exists_memLp_two_withDensity_of_bdd
    ((hZ.stronglyMeasurable_mk.mono ((natFiltration hWmeas).le H)).aestronglyMeasurable.congr
      hZ.ae_eq_mk.symm) (fun _ ↦ contDoleansExp_pos _ _ _ _)
    (integrable_inv_ZTpred_const hW hWmeas θ H) hDm hD0 hDC hQD

include hW in
/-- **Every pricing measure with a bounded density against the physical measure prices the
European call at the Black–Scholes formula.** A pricing measure `Q = D·μ` of the Black–Scholes
market up to `T ≤ H`, with `0 ≤ D ≤ C`, prices the call at `S₀ Φ(d₁) − K e^{−rT} Φ(d₂)`: its
density against the Girsanov measure is square-integrable
(`exists_memLp_two_density_of_bdd`), so
`price_europeanCall_of_isPricingMeasure_withDensity` applies. -/
theorem price_europeanCall_of_isPricingMeasure_bdd
    (hWcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω) {K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H)
    (hS₀ : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < (T : ℝ)) {Q : Measure Ω}
    (hQ : (market μ hWmeas S_0 m r σ).IsPricingMeasure T Q) {D : Ω → ℝ} (hDm : Measurable D)
    (hD0 : ∀ ω, 0 ≤ D ω) {C : ℝ} (hDC : ∀ ω, D ω ≤ C)
    (hQD : Q = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω)) :
    (market μ hWmeas S_0 m r σ).price Q (europeanCall K T)
      = S_0 * Phi (bsd1 S_0 K r σ T) - K * Real.exp (-r * T) * Phi (bsd2 S_0 K r σ T) :=
  let ⟨_, hD', hQD'⟩ := exists_memLp_two_density_of_bdd hW hWmeas ((m - r) / σ) H hDm hD0 hDC hQD
  price_europeanCall_of_isPricingMeasure_withDensity hW hWmeas hWcont hTH hS₀ hK hσ hT hQ _ hD'
    hQD'

end Bounded

end MathFinLib.Contracts.BlackScholes
