/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFin.Probability.Gaussian.StandardGaussianMGF
public import MathFin.Probability.Laws.MonteCarlo
public import MathFin.Models.BlackScholes.Put
public import MathFin.Models.BlackScholes.PutGreeks
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-!
# Monte Carlo pricing of the European put

The estimator theorem every desk prices by. For a standard-normal ensemble
`Z : ℕ → Ω → ℝ` and the discounted European put payoff

  `payoff z = e^{-rT} · max(K − S_T(z), 0)`,   `S_T z = bsTerminal S₀ r σ T z`,

this module proves, end to end:

* **Consistency (strong law).** the sample-mean estimator converges almost surely to
  `𝔼[payoff]` — which, by `bs_put_formula`, is exactly the Black–Scholes put price
  `K·e^{-rT}·Φ(−d₂) − S₀·Φ(−d₁)`. The law used is Mathlib's Etemadi strong law
  (`strong_law_ae_real`): only **pairwise** independence is hypothesised
  (`consistency`); full independence gives the familiar specialization
  (`consistency_iid`). Antithetic pairs `Z (2k+1) = −Z (2k)` are not pairwise
  independent, so they are not covered.
* **Error bars (CLT).** `√n · (estimator n − P) ⇒ 𝓝(0, σ_H²)` in distribution via
  Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum_sub` (`clt`, library form
  `clt_library`), with the limit variance **identified in closed form** (`variance`):
  `σ_H² = e^{-2rT}·M₂ − P²`, where

    `M₂ = K²·Φ(−d₂) − 2·K·S₀·e^{μ+ν²/2}·Φ(−d₁) + S₀²·e^{2μ+2ν²}·Φ(−d₁−ν)`,

  with `μ = (r − σ²/2)T`, `ν = σ√T` — the truncated second moment of the lognormal
  (`secondMoment_payoff`, computed from `integral_exp_mul_gaussianPDFReal_Iic`, the
  same completing-the-square atom `Put.lean` prices with), discounted (`secondMoment`).
* **The BS bridge.** the mean of one sampled payoff is the put price itself
  (`mean_eq_bsPut`), and the payoff is bounded (`0 ≤ payoff ≤ e^{-rT}·K`,
  `payoff_le`). The `L¹` and `L²` results (`integrable_payoff`, `memLp2_payoff`)
  provide the strong-law and CLT hypotheses.

Scope: the general theorems take the ensemble as a hypothesis — `consistency` takes
pairwise independence (`∀ i j, i ≠ j → Z i ⟂ᵢ[μ] Z j`) plus identical standard-normal
laws, `consistency_iid`/`clt` take the i.i.d. bundle `iIndepFun Z μ`. The last section
discharges these hypotheses on a canonical space: under Mathlib's countable product
`Measure.infinitePi` of standard normals on `ℕ → ℝ` (`canonicalEnsemble`) the coordinates
are i.i.d. `N(0, 1)`, and there, with no ensemble hypothesis, the put and call estimators
converge almost surely to the closed forms `bsPutFormula` and `bsCallFormula`
(`consistency_canonical`,
`mc_call_consistency_canonical`) and the call estimator satisfies the CLT centred at `bsCallFormula`
(`mc_call_clt_canonical`). The multi-dimensional seed below
still hypothesizes its draws, `Measure.pi` giving only the law of one draw. Variance reduction
lives in the sibling `MonteCarloVarianceReduction.lean`; multi-dimensional closed forms are a
future layer.

## Main definitions

* `payoff`: the discounted European put payoff `e^{−rT} · max(K − S_T(z), 0)` as a function of the
  standard-normal draw `z`.
* `estimator`: the Monte Carlo estimator, the sample mean (`MathFin.MonteCarlo.sampleMean`, of
  `Probability/Laws/MonteCarlo.lean`) of `n` discounted put payoffs.
* `mcCallPayoff`: the discounted European call payoff `e^{−rT} · max(S_T(z) − K, 0)`.
* `mcCallMean`: the Monte Carlo estimator for the call, the sample mean of `n` discounted call
  payoffs.
* `multiGauss`: the `d`-dimensional standard Gaussian, the product of `d` standard normals on
  `Fin d → ℝ`.
* `canonicalEnsemble`: the canonical sample space of sequences `ℕ → ℝ` under the product of
  countably many standard normals.

## Main results

Public API (all in `namespace MathFin.MonteCarlo`):

* `payoff_le` — the discounted-strike pointwise bound `payoff ≤ e^{-rT}·K`;
* `integrable_payoff`, `memLp2_payoff` — the strong-law (`L¹`) and CLT (`L²`)
  integrability of the sampled payoff;
* `mean_eq_bsPut` — the bridge: `𝔼[payoff] = K·e^{-rT}·Φ(−d₂) − S₀·Φ(−d₁)`;
* `consistency` — a.s. convergence of the estimator to the Black–Scholes put price
  under **pairwise** independence (Etemadi's strong law);
* `consistency_iid` — the full-independence specialization;
* `clt_library` — the library-form CLT `(√n)⁻¹·(∑_{i<n} payoff − n·P) ⇒ 𝓝(0, σ_H²)`;
  `clt` — the desk form `√n·(estimator n − P) ⇒ 𝓝(0, σ_H²)`;
* `secondMoment_payoff` — the truncated second moment of the lognormal payoff in
  closed form; `secondMoment` — the discounted second moment `𝔼[payoff²]`;
* `variance` — the CLT limit variance in closed form:
  `σ_H² = e^{-2rT}·M₂ − P²`.

Call layer (the unbounded case `C(z) = e^{-rT}·max(S_T(z) − K, 0)`, where the put's
constant bound is unavailable: both `L¹` and `L²` follow from stability under the positive part):

* `integrable_discountedTerminal` — integrability of the discounted terminal;
* `integrable_mcCallPayoff` and `memLp2_mcCallPayoff` — the sampled call's `L¹` and `L²`
  integrability, using the positive part of the strike difference;
* `mean_mcCallPayoff_eq_bsCall` — the call bridge
  `𝔼[C] = S₀·Φ(d₁) − K·e^{-rT}·Φ(d₂)`;
* `mc_call_consistency` — a.s. convergence of the call estimator to the
  Black–Scholes call price under **pairwise** independence;
  `mc_call_consistency_iid` — the full-independence specialization;
* `mc_call_clt_library` — the library-form CLT for the call; `mc_call_clt` — the
  desk form `√n·(mcCallMean n − C) ⇒ 𝓝(0, σ_C²)`;
* `secondMoment_callPayoff` — the call-side truncated second moment of the lognormal
  in closed form (the `Ioi` mirror of `secondMoment_payoff`);
  `secondMoment_mcCallPayoff` — the discounted second moment `𝔼[C²]`;
  `mc_call_variance` — the call's CLT limit variance in closed form.

Multi-dimensional seed:

* `multiGauss_hasLaw_joint` — the joint bridge: the joint vector of `d` independent
  standard normals has the product law `multiGauss d` (Mathlib's `iIndepFun.hasLaw_pi`);
* `multiD_consistency` — the Etemadi strong law for pairwise-independent vector draws
  with law `multiGauss d` and any measurable integrable payoff of the whole vector;
  `multiD_consistency_iid` — the full-independence specialization;
* `multiD_integrable_of_bounded` — the bounded-payoff instance of the seed's
  integrability hypothesis.

Canonical ensemble:

* `canonicalEnsemble` — `ℕ → ℝ` under `Measure.infinitePi` of standard normals;
  `hasLaw_canonical`, `iIndepFun_canonical` — its coordinates are i.i.d. `N(0, 1)`;
* `consistency_canonical`, `mc_call_consistency_canonical` — a.s. convergence of the put and
  call estimators to `bsPutFormula K r σ S₀ T` and `bsCallFormula K r σ S₀ T`;
* `mc_call_clt_canonical` — `√n·(mcCallMean n − bsCallFormula) ⇒ 𝓝(0, Var(C))` on that space.

The call and put second moments come from the same Gaussian integral of `(K − S_T)²` over their
respective exercise regions. The strong law and CLT themselves are the payoff- and draw-generic
`MathFin.MonteCarlo.sampleMean_tendsto_ae`, `sampleMean_clt_library` and `sampleMean_clt`
(`Probability/Laws/MonteCarlo.lean`); this module reads them at the standard normal draw
(`HasLaw.identDistrib` supplies the identical distribution).

## References

* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], §1.1; §1.1.2

## Tags

Monte Carlo, European put, law of large numbers, estimator consistency, simulation pricing,
standard normal sample, MSC 91G60, MSC 65C05, JEL C63
-/

@[expose] public section

namespace MathFin.MonteCarlo

open MeasureTheory ProbabilityTheory Real MathFin Filter Function
open scoped NNReal ENNReal Topology

/-- The discounted European put payoff as a function of the standard-normal draw:
`H(z) = e^{-rT} · max(K − S_T(z), 0)` with the MathFin terminal map
`S_T(z) = S₀ · exp((r − σ²/2)T + σ√T·z)`. -/
noncomputable def payoff (S_0 K r σ T z : ℝ) : ℝ :=
  Real.exp (-r * T) * max (K - bsTerminal S_0 r σ T z) 0

/-- The terminal map is nonnegative (it is `S₀ · exp(·)`). -/
private lemma terminal_nonneg {S_0 : ℝ} (hS_0 : 0 ≤ S_0) (r σ T z : ℝ) :
    0 ≤ bsTerminal S_0 r σ T z := by
  unfold bsTerminal
  exact mul_nonneg hS_0 (Real.exp_pos _).le

/-- **The put payoff is bounded above** by the discounted strike: `H ≤ e^{-rT}·K`. -/
theorem payoff_le {S_0 K : ℝ} (hS_0 : 0 < S_0) (hK : 0 ≤ K) (r σ T z : ℝ) :
    payoff S_0 K r σ T z ≤ Real.exp (-r * T) * K := by
  unfold payoff
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine max_le ?_ hK
  exact (sub_le_self_iff K).2 (terminal_nonneg hS_0.le r σ T z)

/-- The payoff is a measurable (indeed continuous) function of the draw. -/
private lemma measurable_payoff (S_0 K r σ T : ℝ) : Measurable (payoff S_0 K r σ T) := by
  unfold payoff bsTerminal
  fun_prop

section Ensemble
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S_0 K r σ T : ℝ}

/-- The sampled put payoff is integrable. -/
theorem integrable_payoff {Z : Ω → ℝ} (h : BSCallHyp μ S_0 K r σ T Z) :
    Integrable (fun ω ↦ payoff S_0 K r σ T (Z ω)) μ :=
  integrable_bsPut_payoff h.Z_law S_0 K r σ T

/-- The sampled put payoff is in `L²`, since the strike difference is in `L²` and both
the positive part and discounting preserve this property. -/
theorem memLp2_payoff {Z : Ω → ℝ} (h : BSCallHyp μ S_0 K r σ T Z) :
    MemLp (fun ω ↦ payoff S_0 K r σ T (Z ω)) 2 μ := by
  have hK : MemLp (fun _ : Ω ↦ K) 2 μ := memLp_const K
  simpa only [payoff, Pi.sub_apply] using
    ((hK.sub (memLp_two_bsTerminal h.Z_law S_0 r σ T)).pos_part.const_mul (Real.exp (-r * T)))

/-- The mean of one sampled payoff is the Black–Scholes put price: this is MathFin's
`bs_put_formula` — the discounted expectation IS the closed form. -/
theorem mean_eq_bsPut {Z : Ω → ℝ} (h : BSCallHyp μ S_0 K r σ T Z) :
    ∫ ω, payoff S_0 K r σ T (Z ω) ∂μ
      = K * Real.exp (-r * T) * Phi (-(bsd2 S_0 K r σ T))
        - S_0 * Phi (-(bsd1 S_0 K r σ T)) := by
  simpa only [payoff] using bs_put_formula h

/-! ### The ensemble: independence and identical distribution transfer -/

variable {Z : ℕ → Ω → ℝ}

/-- The Monte Carlo estimator: the sample mean of `n` discounted put payoffs. -/
noncomputable def estimator (S_0 K r σ T : ℝ) {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  sampleMean (payoff S_0 K r σ T) Z n ω

/-! ### Consistency (strong law, Etemadi pairwise form) -/

/-- **Monte Carlo consistency for the put.**

Under only **pairwise** independence of the standard-normal ensemble (Etemadi's
strong law; antithetic pairs, being dependent, are not covered) and the risk-neutral
lognormal model, the sample-mean estimator
converges almost surely to the Black–Scholes put price
`K·e^{-rT}·Φ(−d₂) − S₀·Φ(−d₁)`. -/
theorem consistency (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ estimator S_0 K r σ T Z n ω) atTop
      (𝓝 (K * Real.exp (-r * T) * Phi (-(bsd2 S_0 K r σ T))
        - S_0 * Phi (-(bsd1 S_0 K r σ T)))) := by
  simpa only [estimator, mean_eq_bsPut h] using
    sampleMean_tendsto_ae (measurable_payoff S_0 K r σ T)
      (integrable_payoff h) (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hindep

/-- The i.i.d. specialization: full independence gives the pairwise hypothesis. -/
theorem consistency_iid (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ estimator S_0 K r σ T Z n ω) atTop
      (𝓝 (K * Real.exp (-r * T) * Phi (-(bsd2 S_0 K r σ T))
        - S_0 * Phi (-(bsd1 S_0 K r σ T)))) := by
  refine consistency h hlaw ?_
  intro i j hij
  exact hindep.indepFun hij

/-! ### Error bars (CLT) -/

/-- **Monte Carlo error bars** — the library-form CLT:
`(√n)⁻¹ · (∑_{i<n} H(Z i) − n·P) ⇒ 𝓝(0, σ_H²)` in distribution, where the limit
variance `σ_H² = Var(H)` is identified by the theorem itself (the closed form is
`variance` below). The Mathlib CLT consumed here hypothesizes full independence;
unlike the strong law it does not weaken to pairwise in general, so variance-reduction
schemes with dependent draws need a CLT of their own. -/
theorem clt_library (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y
      (gaussianReal 0 (Var[fun ω ↦ payoff S_0 K r σ T (Z 0 ω); μ]).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (Real.sqrt (n : ℝ))⁻¹ *
        (∑ i ∈ Finset.range n, payoff S_0 K r σ T (Z i ω)
          - (n : ℝ) * ∫ ω', payoff S_0 K r σ T (Z 0 ω') ∂μ))
      atTop Y (fun _ ↦ μ) μ' :=
  sampleMean_clt_library (measurable_payoff S_0 K r σ T) (memLp2_payoff h)
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hindep hY

/-- **Monte Carlo error bars, desk form**: `√n · (estimator n − P) ⇒ 𝓝(0, σ_H²)` in
distribution, against the 𝓝(0, σ_H²) limit — the law is
`gaussianReal 0 (Var[payoff ∘ Z 0; μ]).toNNReal`, not the standard normal. -/
theorem clt (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) *
        (estimator S_0 K r σ T Z n ω - ∫ ω', payoff S_0 K r σ T (Z 0 ω') ∂μ))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (Var[fun ω ↦ payoff S_0 K r σ T (Z 0 ω); μ]).toNNReal) :=
  sampleMean_clt (measurable_payoff S_0 K r σ T) (memLp2_payoff h)
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hindep

end Ensemble

/-! ### The variance, in closed form

The single-draw section: `Z : Ω → ℝ` is one standard-normal sample. -/

section Moments
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S_0 K r σ T : ℝ} {Z : Ω → ℝ}

/-- A general three-term linearity lemma for set integrals —
the workhorse of the truncated-second-moment computation. -/
lemma setIntegral_const_mul_sub_const_mul_add_const_mul {s : Set ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : IntegrableOn f₁ s volume) (h₂ : IntegrableOn f₂ s volume)
    (h₃ : IntegrableOn f₃ s volume) (b₁ b₂ b₃ : ℝ) :
    ∫ z in s, (b₁ * f₁ z - b₂ * f₂ z + b₃ * f₃ z)
      = b₁ * (∫ i in s, f₁ i) - b₂ * (∫ i in s, f₂ i) + b₃ * (∫ i in s, f₃ i) := by
  have hadd := integral_add ((h₁.const_mul b₁).sub (h₂.const_mul b₂)) (h₃.const_mul b₃)
  simp only [Pi.sub_apply] at hadd
  rw [hadd, integral_sub (h₁.const_mul b₁) (h₂.const_mul b₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The Gaussian second moment of the strike difference on any measurable exercise region. -/
private theorem integral_sq_sub_lognormal_on {s : Set ℝ} (hs : MeasurableSet s) (K S m v : ℝ) :
    ∫ z in s, (K - S * Real.exp (m + v * z)) ^ 2 ∂(gaussianReal 0 1) =
      K ^ 2 * (∫ z in s, gaussianPDFReal 0 1 z)
      - (2 * K * (S * Real.exp m)) * (∫ z in s, Real.exp (v * z) * gaussianPDFReal 0 1 z)
      + (S ^ 2 * Real.exp (2 * m)) * (∫ z in s, Real.exp (2 * v * z) * gaussianPDFReal 0 1 z) := by
  calc
    _ = ∫ z, gaussianPDFReal 0 1 z • s.indicator
        (fun x ↦ (K - S * Real.exp (m + v * x)) ^ 2) z := by
      rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul
        (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    _ = ∫ z in s, gaussianPDFReal 0 1 z * (K - S * Real.exp (m + v * z)) ^ 2 := by
      rw [← integral_indicator hs]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      beta_reduce
      rw [smul_eq_mul, Set.indicator_mul_right]
    _ = _ := by
      have hexp (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
        rw [two_mul, Real.exp_add, pow_two]
      rw [setIntegral_congr_fun hs (fun z _ ↦ ?_)]
      · exact setIntegral_const_mul_sub_const_mul_add_const_mul
          (integrable_gaussianPDFReal 0 1).integrableOn
          (integrable_exp_mul_gaussianPDFReal v).integrableOn
          (integrable_exp_mul_gaussianPDFReal (2 * v)).integrableOn _ _ _
      · rw [Real.exp_add, hexp m, mul_assoc 2 v z, hexp (v * z)]
        ring

omit [IsProbabilityMeasure μ] in
private theorem integral_exercise_payoff_sq {f : ℝ → ℝ} {s : Set ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) μ) (hs : MeasurableSet s)
    (hf : ∀ z, f z = s.indicator (fun x ↦ (K - bsTerminal S_0 r σ T x) ^ 2) z) :
    ∫ ω, f (Z ω) ∂μ = ∫ z in s, (K - bsTerminal S_0 r σ T z) ^ 2 ∂(gaussianReal 0 1) := by
  have hmeas : Measurable (fun z ↦ (K - bsTerminal S_0 r σ T z) ^ 2) := by
    unfold bsTerminal
    fun_prop
  rw [show (fun ω ↦ f (Z ω)) = (s.indicator
      (fun z ↦ (K - bsTerminal S_0 r σ T z) ^ 2)) ∘ Z from funext fun ω ↦ hf (Z ω),
    hZ.integral_comp (hmeas.indicator hs).aestronglyMeasurable, integral_indicator hs]

omit [IsProbabilityMeasure μ] in
private theorem integral_discounted_sq (f : Ω → ℝ) (r T : ℝ) :
    ∫ ω, (Real.exp (-r * T) * f ω) ^ 2 ∂μ =
      Real.exp (-2 * r * T) * ∫ ω, (f ω) ^ 2 ∂μ := by
  have hdiscount : Real.exp (-r * T) ^ 2 = Real.exp (-2 * r * T) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [mul_pow, hdiscount, integral_const_mul]

/-- **Truncated second moment of the lognormal** (the put's second moment):

  `𝔼[(K − S_T)⁺²] = K²·Φ(−d₂) − 2·K·S₀·e^{μ + ν²/2}·Φ(−d₁)
                    + S₀²·e^{2μ + 2ν²}·Φ(−d₁ − ν)`,

with `μ = (r − σ²/2)T`, `ν = σ√T`, computed from MathFin's completing-the-square
primitive `integral_exp_mul_gaussianPDFReal_Iic` — the same atom `Put.lean` prices
with. -/
theorem secondMoment_payoff (h : BSCallHyp μ S_0 K r σ T Z) :
    ∫ ω, (max (K - bsTerminal S_0 r σ T (Z ω)) 0) ^ 2 ∂μ
      = K ^ 2 * Phi (-(bsd2 S_0 K r σ T))
        - 2 * K * (S_0 * Real.exp ((r - σ^2 / 2) * T + (σ * Real.sqrt T)^2 / 2))
            * Phi (-(bsd1 S_0 K r σ T))
        + S_0 ^ 2 * Real.exp (2 * (r - σ^2 / 2) * T + 2 * (σ * Real.sqrt T)^2)
            * Phi (-(bsd1 S_0 K r σ T) - σ * Real.sqrt T) := by
  let d₂ := bsd2 S_0 K r σ T
  let v := σ * Real.sqrt T
  rw [integral_exercise_payoff_sq (f := fun z ↦ (max (K - bsTerminal S_0 r σ T z) 0) ^ 2)
    h.Z_law (s := Set.Iic (-d₂)) measurableSet_Iic]
  · simp only [bsTerminal]
    rw [integral_sq_sub_lognormal_on (s := Set.Iic (-d₂)) measurableSet_Iic
        K S_0 ((r - σ ^ 2 / 2) * T) v,
      show ∫ z in Set.Iic (-d₂), gaussianPDFReal 0 1 z = Phi (-d₂) from by
      rw [setIntegral_gaussianPDFReal_eq_toReal measurableSet_Iic (0 : ℝ)]; rfl,
      integral_exp_mul_gaussianPDFReal_Iic, integral_exp_mul_gaussianPDFReal_Iic]
    have hd₁ : -d₂ - v = -bsd1 S_0 K r σ T := by dsimp [d₂, v, bsd2]; ring
    have hd₂ : -d₂ - 2 * v = -bsd1 S_0 K r σ T - v := by rw [← hd₁]; ring
    rw [hd₁, hd₂, show (2 * v) ^ 2 / 2 = 2 * v ^ 2 by ring]
    dsimp only [d₂, v]
    simp only [Real.exp_add, mul_assoc]
  · intro z
    have hcut := bsTerminal_gt_K_iff (r := r) h.S_0_pos h.K_pos h.σ_pos h.T_pos z
    by_cases hz : z ≤ -d₂
    · have hspot := le_of_not_gt (fun hgt ↦ not_lt_of_ge hz (hcut.mp hgt))
      simp [Set.indicator_of_mem (show z ∈ Set.Iic (-d₂) from hz),
        max_eq_left (sub_nonneg.mpr hspot)]
    · have hspot := (hcut.mpr (lt_of_not_ge hz)).le
      simp [Set.indicator_of_notMem (show z ∉ Set.Iic (-d₂) from hz),
        max_eq_right (sub_nonpos.mpr hspot)]

/-- **Discounted second moment** of the sampled put payoff: `𝔼[H²] = e^{-2rT}·M₂`
with `M₂` the truncated second moment above. -/
theorem secondMoment (h : BSCallHyp μ S_0 K r σ T Z) :
    ∫ ω, (payoff S_0 K r σ T (Z ω)) ^ 2 ∂μ
      = Real.exp (-2 * r * T) *
          (K ^ 2 * Phi (-(bsd2 S_0 K r σ T))
            - 2 * K * (S_0 * Real.exp ((r - σ^2 / 2) * T + (σ * Real.sqrt T)^2 / 2))
                * Phi (-(bsd1 S_0 K r σ T))
            + S_0 ^ 2 * Real.exp (2 * (r - σ^2 / 2) * T + 2 * (σ * Real.sqrt T)^2)
                * Phi (-(bsd1 S_0 K r σ T) - σ * Real.sqrt T)) := by
  simp only [payoff, integral_discounted_sq, secondMoment_payoff h]

/-- **The CLT limit variance in closed form** —
`σ_H² = e^{-2rT}·(truncated second moment) − P²`: the variance of the discounted
put payoff, composed from `secondMoment` (the truncated second moment) and
`mean_eq_bsPut` (the price `P`). -/
theorem variance (h : BSCallHyp μ S_0 K r σ T Z) :
    Var[fun ω ↦ payoff S_0 K r σ T (Z ω); μ]
      = Real.exp (-2 * r * T) *
          (K ^ 2 * Phi (-(bsd2 S_0 K r σ T))
            - 2 * K * (S_0 * Real.exp ((r - σ^2 / 2) * T + (σ * Real.sqrt T)^2 / 2))
                * Phi (-(bsd1 S_0 K r σ T))
            + S_0 ^ 2 * Real.exp (2 * (r - σ^2 / 2) * T + 2 * (σ * Real.sqrt T)^2)
                * Phi (-(bsd1 S_0 K r σ T) - σ * Real.sqrt T))
        - (K * Real.exp (-r * T) * Phi (-(bsd2 S_0 K r σ T))
            - S_0 * Phi (-(bsd1 S_0 K r σ T))) ^ 2 := by
  rw [variance_eq_sub (memLp2_payoff h)]
  change ∫ ω, payoff S_0 K r σ T (Z ω) ^ 2 ∂μ
      - (∫ ω, payoff S_0 K r σ T (Z ω) ∂μ) ^ 2 = _
  rw [secondMoment h, mean_eq_bsPut h]

end Moments

/-! ### The call variants

The call payoff `C(z) = e^{-rT}·max(S_T(z) − K, 0)` is unbounded.

* **Integrability**: `C` is the positive part of the integrable `e^{-rT}·(S_T − K)`
  (`integrable_bsCall_payoff`, in `Call`).
* **L² membership** follows from `memLp_two_bsTerminal` and Mathlib's stability under
  subtraction, the positive part, and discounting by a constant.
* **Price bridge**: MathFin's `bs_call_formula` (the expectation-form call price,
  the exact sibling of `bs_put_formula` consumed by the put half).
* **Second moment**: the exercise region is `{z > −d₂}`, so the completing-the-square
  atom is the `Ioi` sibling `integral_exp_mul_gaussianPDFReal_Ioi`, with
  `gaussianReal_Ioi_toReal` for the strike piece. -/

/-- The discounted European call payoff as a function of the standard-normal draw:
`C(z) = e^{-rT} · max(S_T(z) − K, 0)`. -/
noncomputable def mcCallPayoff (S_0 K r σ T z : ℝ) : ℝ :=
  Real.exp (-r * T) * max (bsTerminal S_0 r σ T z - K) 0

/-- The discounted call payoff is nonnegative. -/
private lemma mcCallPayoff_nonneg (S_0 K r σ T z : ℝ) :
    0 ≤ mcCallPayoff S_0 K r σ T z := by
  unfold mcCallPayoff
  exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

/-- **The call payoff is dominated by the discounted terminal**: `C ≤ e^{-rT}·S_T`.
The unbounded-but-integrable envelope that replaces the put's constant bound. -/
private lemma mcCallPayoff_le_terminal {S_0 K : ℝ} (hS_0 : 0 < S_0) (hK : 0 ≤ K)
    (r σ T z : ℝ) :
    mcCallPayoff S_0 K r σ T z ≤ Real.exp (-r * T) * bsTerminal S_0 r σ T z := by
  unfold mcCallPayoff
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact max_le (sub_le_self _ hK) (terminal_nonneg hS_0.le r σ T z)

/-- The call payoff is a measurable (indeed continuous) function of the draw. -/
private lemma measurable_mcCallPayoff (S_0 K r σ T : ℝ) :
    Measurable (mcCallPayoff S_0 K r σ T) := by
  unfold mcCallPayoff bsTerminal
  fun_prop

section CallDraw
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S_0 K r σ T : ℝ} {Z : Ω → ℝ}

/-- **Integrability of the discounted terminal** — the domination envelope
`e^{-rT}·S_T` for the call payoff (the put used the constant `e^{-rT}·K`; the call's
envelope is genuinely unbounded). -/
theorem integrable_discountedTerminal (h : BSCallHyp μ S_0 K r σ T Z) :
    Integrable (fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z ω)) μ :=
  (integrable_bsTerminal h.Z_law S_0 r σ T).const_mul _

/-- **Call integrability**: the sampled call payoff is integrable (`integrable_bsCall_payoff`) —
the honest case, where boundedness fails. -/
theorem integrable_mcCallPayoff (h : BSCallHyp μ S_0 K r σ T Z) :
    Integrable (fun ω ↦ mcCallPayoff S_0 K r σ T (Z ω)) μ :=
  integrable_bsCall_payoff h.Z_law S_0 K r σ T

/-- The sampled call payoff is in `L²`: the strike difference of the terminal asset is in
`L²`, a property preserved by taking its positive part and multiplying by the discount. -/
theorem memLp2_mcCallPayoff (h : BSCallHyp μ S_0 K r σ T Z) :
    MemLp (fun ω ↦ mcCallPayoff S_0 K r σ T (Z ω)) 2 μ := by
  have hK : MemLp (fun _ : Ω ↦ K) 2 μ := memLp_const K
  simpa only [mcCallPayoff, Pi.sub_apply] using
    (((memLp_two_bsTerminal h.Z_law S_0 r σ T).sub hK).pos_part.const_mul (Real.exp (-r * T)))

/-- The mean of one sampled call payoff is the Black–Scholes call price: MathFin's
`bs_call_formula` — the expectation-form bridge, sibling of the put's. -/
theorem mean_mcCallPayoff_eq_bsCall (h : BSCallHyp μ S_0 K r σ T Z) :
    ∫ ω, mcCallPayoff S_0 K r σ T (Z ω) ∂μ
      = S_0 * Phi (bsd1 S_0 K r σ T)
        - K * Real.exp (-r * T) * Phi (bsd2 S_0 K r σ T) := by
  simpa only [mcCallPayoff] using bs_call_formula h

end CallDraw

/-! ### The call ensemble: consistency (strong law) and error bars (CLT) -/

section CallEnsemble
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S_0 K r σ T : ℝ} {Z : ℕ → Ω → ℝ}

/-- The Monte Carlo estimator for the call: the sample mean of `n` discounted call
payoffs. -/
noncomputable def mcCallMean (S_0 K r σ T : ℝ) {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  sampleMean (mcCallPayoff S_0 K r σ T) Z n ω

/-- **Monte Carlo consistency for the call.**

Under only **pairwise** independence of the standard-normal ensemble (Etemadi's
strong law; antithetic pairs, being dependent, are not covered) and the risk-neutral
lognormal model, the sample-mean estimator converges almost surely to the
Black–Scholes call price `S₀·Φ(d₁) − K·e^{-rT}·Φ(d₂)`. -/
theorem mc_call_consistency (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ mcCallMean S_0 K r σ T Z n ω) atTop
      (𝓝 (S_0 * Phi (bsd1 S_0 K r σ T)
        - K * Real.exp (-r * T) * Phi (bsd2 S_0 K r σ T))) := by
  simpa only [mcCallMean, mean_mcCallPayoff_eq_bsCall h] using
    sampleMean_tendsto_ae (measurable_mcCallPayoff S_0 K r σ T)
      (integrable_mcCallPayoff h) (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hindep

/-- The i.i.d. specialization for the call: full independence gives the pairwise
hypothesis. -/
theorem mc_call_consistency_iid (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ mcCallMean S_0 K r σ T Z n ω) atTop
      (𝓝 (S_0 * Phi (bsd1 S_0 K r σ T)
        - K * Real.exp (-r * T) * Phi (bsd2 S_0 K r σ T))) := by
  refine mc_call_consistency h hlaw ?_
  intro i j hij
  exact hindep.indepFun hij

/-- **Monte Carlo error bars for the call** — the library-form CLT:
`(√n)⁻¹ · (∑_{i<n} C(Z i) − n·C_BS) ⇒ 𝓝(0, σ_C²)` in distribution, with the limit
variance identified as `Var(C)` (closed form: `mc_call_variance` below). The Mathlib
CLT consumed here hypothesizes full independence, as for the put. -/
theorem mc_call_clt_library (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y
      (gaussianReal 0 (Var[fun ω ↦ mcCallPayoff S_0 K r σ T (Z 0 ω); μ]).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (Real.sqrt (n : ℝ))⁻¹ *
        (∑ i ∈ Finset.range n, mcCallPayoff S_0 K r σ T (Z i ω)
          - (n : ℝ) * ∫ ω', mcCallPayoff S_0 K r σ T (Z 0 ω') ∂μ))
      atTop Y (fun _ ↦ μ) μ' :=
  sampleMean_clt_library (measurable_mcCallPayoff S_0 K r σ T) (memLp2_mcCallPayoff h)
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hindep hY

/-- **Monte Carlo error bars for the call, desk form**:
`√n · (mcCallMean n − C_BS) ⇒ 𝓝(0, σ_C²)` in distribution, against the
`𝓝(0, σ_C²)` limit with `σ_C² = Var(C)`. -/
theorem mc_call_clt (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) *
        (mcCallMean S_0 K r σ T Z n ω - ∫ ω', mcCallPayoff S_0 K r σ T (Z 0 ω') ∂μ))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (Var[fun ω ↦ mcCallPayoff S_0 K r σ T (Z 0 ω); μ]).toNNReal) :=
  sampleMean_clt (measurable_mcCallPayoff S_0 K r σ T) (memLp2_mcCallPayoff h)
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hindep

end CallEnsemble

/-! ### The call's variance, in closed form

Single-draw section: `Z : Ω → ℝ` is one standard-normal sample; the exercise
region is `{z > −d₂}` (the `Ioi` mirror of the put's `Iic` computation). -/

section CallMoments
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S_0 K r σ T : ℝ} {Z : Ω → ℝ}

/-- **Truncated second moment of the lognormal, call side**:

  `𝔼[(S_T − K)⁺²] = S₀²·e^{2μ + 2ν²}·Φ(d₁ + ν) − 2·K·S₀·e^{μ + ν²/2}·Φ(d₁)
                    + K²·Φ(d₂)`,

with `μ = (r − σ²/2)T`, `ν = σ√T`, computed from the `Ioi` completing-the-square
primitive `integral_exp_mul_gaussianPDFReal_Ioi` (the call's exercise region
`{z > −d₂}` is a right tail) and `gaussianReal_Ioi_toReal` for the strike piece. -/
theorem secondMoment_callPayoff (h : BSCallHyp μ S_0 K r σ T Z) :
    ∫ ω, (max (bsTerminal S_0 r σ T (Z ω) - K) 0) ^ 2 ∂μ
      = S_0 ^ 2 * Real.exp (2 * (r - σ^2 / 2) * T + 2 * (σ * Real.sqrt T)^2)
          * Phi (bsd1 S_0 K r σ T + σ * Real.sqrt T)
        - 2 * K * (S_0 * Real.exp ((r - σ^2 / 2) * T + (σ * Real.sqrt T)^2 / 2))
            * Phi (bsd1 S_0 K r σ T)
        + K ^ 2 * Phi (bsd2 S_0 K r σ T) := by
  let d₂ := bsd2 S_0 K r σ T
  let v := σ * Real.sqrt T
  rw [integral_exercise_payoff_sq (f := fun z ↦ (max (bsTerminal S_0 r σ T z - K) 0) ^ 2)
    h.Z_law (s := Set.Ioi (-d₂)) measurableSet_Ioi]
  · simp only [bsTerminal]
    rw [integral_sq_sub_lognormal_on (s := Set.Ioi (-d₂)) measurableSet_Ioi
        K S_0 ((r - σ ^ 2 / 2) * T) v,
      show ∫ z in Set.Ioi (-d₂), gaussianPDFReal 0 1 z = Phi d₂ from by
      rw [setIntegral_gaussianPDFReal_eq_toReal measurableSet_Ioi (0 : ℝ),
        gaussianReal_Ioi_toReal, neg_neg],
      integral_exp_mul_gaussianPDFReal_Ioi, integral_exp_mul_gaussianPDFReal_Ioi]
    have hd₁ : v - (-d₂) = bsd1 S_0 K r σ T := by dsimp [d₂, v, bsd2]; ring
    have hd₂ : 2 * v - (-d₂) = bsd1 S_0 K r σ T + v := by rw [← hd₁]; ring
    rw [hd₁, hd₂, show (2 * v) ^ 2 / 2 = 2 * v ^ 2 by ring]
    dsimp only [d₂, v]
    simp only [Real.exp_add, mul_assoc]
    ring
  · intro z
    have hcut := bsTerminal_gt_K_iff (r := r) h.S_0_pos h.K_pos h.σ_pos h.T_pos z
    by_cases hz : -d₂ < z
    · rw [Set.indicator_of_mem (show z ∈ Set.Ioi (-d₂) from hz),
        max_eq_left (sub_nonneg.mpr (hcut.mpr hz).le)]
      ring
    · have hspot := le_of_not_gt (fun hgt ↦ hz (hcut.mp hgt))
      simp [Set.indicator_of_notMem (show z ∉ Set.Ioi (-d₂) from hz),
        max_eq_right (sub_nonpos.mpr hspot)]

/-- **Discounted second moment** of the sampled call payoff: `𝔼[C²] = e^{-2rT}·M₂`
with `M₂` the call-side truncated second moment above. -/
theorem secondMoment_mcCallPayoff (h : BSCallHyp μ S_0 K r σ T Z) :
    ∫ ω, (mcCallPayoff S_0 K r σ T (Z ω)) ^ 2 ∂μ
      = Real.exp (-2 * r * T) *
          (S_0 ^ 2 * Real.exp (2 * (r - σ^2 / 2) * T + 2 * (σ * Real.sqrt T)^2)
              * Phi (bsd1 S_0 K r σ T + σ * Real.sqrt T)
            - 2 * K * (S_0 * Real.exp ((r - σ^2 / 2) * T + (σ * Real.sqrt T)^2 / 2))
                * Phi (bsd1 S_0 K r σ T)
            + K ^ 2 * Phi (bsd2 S_0 K r σ T)) := by
  simp only [mcCallPayoff, integral_discounted_sq, secondMoment_callPayoff h]

/-- **The CLT limit variance in closed form for the call**:
`σ_C² = e^{-2rT}·(call-side truncated second moment) − C_BS²`, composed from
`secondMoment_mcCallPayoff` (the truncated second moment) and `bs_call_formula`
(the price `C_BS`). -/
theorem mc_call_variance (h : BSCallHyp μ S_0 K r σ T Z) :
    Var[fun ω ↦ mcCallPayoff S_0 K r σ T (Z ω); μ]
      = Real.exp (-2 * r * T) *
          (S_0 ^ 2 * Real.exp (2 * (r - σ^2 / 2) * T + 2 * (σ * Real.sqrt T)^2)
              * Phi (bsd1 S_0 K r σ T + σ * Real.sqrt T)
            - 2 * K * (S_0 * Real.exp ((r - σ^2 / 2) * T + (σ * Real.sqrt T)^2 / 2))
                * Phi (bsd1 S_0 K r σ T)
            + K ^ 2 * Phi (bsd2 S_0 K r σ T))
        - (S_0 * Phi (bsd1 S_0 K r σ T)
            - K * Real.exp (-r * T) * Phi (bsd2 S_0 K r σ T)) ^ 2 := by
  rw [variance_eq_sub (memLp2_mcCallPayoff h)]
  change ∫ ω, mcCallPayoff S_0 K r σ T (Z ω) ^ 2 ∂μ
      - (∫ ω, mcCallPayoff S_0 K r σ T (Z ω) ∂μ) ^ 2 = _
  rw [secondMoment_mcCallPayoff h, mean_mcCallPayoff_eq_bsCall h]

end CallMoments

/-! ### The multi-dimensional seed

Mathlib's own product-measure layer carries the joint-vector bridge:
`Measure.pi` (finite products, `Mathlib/MeasureTheory/Constructions/Pi.lean`) and
`iIndepFun.hasLaw_pi` (`Mathlib/Probability/HasLaw.lean`): **the joint vector of d
independent scalars has the product law**. The seed theorem is the multi-D consistency
statement: pairwise-independent vector draws with law `multiGauss d`, any measurable
integrable payoff `H` of the whole vector, Etemadi strong law to `∫ H ∂(multiGauss d)`.
What it deliberately does NOT do: a closed-form multi-D price (the 1-D closed forms are
Gaussian-∫ specials; a multi-D closed form needs the multivariate-normal layer, which is
not bridged to `multiGauss` here) and a CLT for the multi-D estimator (for a scalar
payoff the 1-D CLT applies to `H ∘ W i` as in `clt_library`, not yet stated; a
vector-valued CLT would need the Cramér–Wold device, not coordinatewise limits). -/

/-- The `d`-dimensional standard Gaussian: the product of `d` standard normals on
`Fin d → ℝ` — the law of the joint vector of `d` independent standard normals
(`multiGauss_hasLaw_joint`). -/
noncomputable def multiGauss (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance multiGauss_instIsProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (multiGauss d) := by
  unfold multiGauss
  infer_instance

section MultiD
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ}

omit [IsProbabilityMeasure μ] in
/-- **The joint bridge**: the joint vector `(Z 0, …, Z (d−1))` of `d` independent
standard normals has the product law `multiGauss d` (Mathlib's `iIndepFun.hasLaw_pi`). -/
theorem multiGauss_hasLaw_joint {Z : Fin d → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (Z j) (gaussianReal 0 1) μ) (hindep : iIndepFun Z μ) :
    HasLaw (fun ω j ↦ Z j ω) (multiGauss d) μ :=
  hindep.hasLaw_pi hlaw

omit [IsProbabilityMeasure μ] in
/-- **Multi-D consistency seed**: pairwise-independent draws `W i` with law
`multiGauss d` and any measurable integrable payoff `H` of the whole vector —
the sample mean converges almost surely to `∫ H ∂(multiGauss d)`.

This is the same Etemadi route as the 1-D theorems, applied to the composed
variables `H ∘ W i`: integrability transfers through the law
(`integrable_map_measure`), pairwise independence through payoff measurability
(`IndepFun.comp`). The precise hypotheses for a full multi-D pricer: `H`
measurable + integrable against the product law (closed-form `∫ H` is a
multivariate-Gaussian computation, out of scope here), and independence in the
vector sense — `iIndepFun.hasLaw_pi`/`iIndepFun_iff_hasLaw_pi_pi` convert between
"d independent coordinates" and "one vector draw with product law". -/
theorem multiD_consistency {W : ℕ → Ω → (Fin d → ℝ)} {H : (Fin d → ℝ) → ℝ}
    (hHmeas : Measurable H) (hint : Integrable H (multiGauss d))
    (hlaw : ∀ i : ℕ, HasLaw (W i) (multiGauss d) μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on W)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, H (W i ω)) / (n : ℝ)) atTop
      (𝓝 (∫ w, H w ∂(multiGauss d))) := by
  have hint0 : Integrable (fun ω ↦ H (W 0 ω)) μ := by
    have hl0 := hlaw 0
    have hmap : Integrable H (μ.map (W 0)) := by
      rw [hl0.map_eq]
      exact hint
    exact (integrable_map_measure hmap.aestronglyMeasurable hl0.aemeasurable).mp hmap
  have heq : ∫ ω, H (W 0 ω) ∂μ = ∫ w, H w ∂(multiGauss d) := by
    have hAESM : AEStronglyMeasurable H (μ.map (W 0)) := by
      rw [(hlaw 0).map_eq]
      exact hint.aestronglyMeasurable
    rw [← integral_map (hlaw 0).aemeasurable hAESM, (hlaw 0).map_eq]
  filter_upwards [sampleMean_tendsto_ae hHmeas hint0
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hindep] with ω hω
  rw [← heq]
  exact hω

omit [IsProbabilityMeasure μ] in
/-- The i.i.d. specialization of the multi-D seed. -/
theorem multiD_consistency_iid {W : ℕ → Ω → (Fin d → ℝ)} {H : (Fin d → ℝ) → ℝ}
    (hHmeas : Measurable H) (hint : Integrable H (multiGauss d))
    (hlaw : ∀ i : ℕ, HasLaw (W i) (multiGauss d) μ)
    (hindep : iIndepFun W μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, H (W i ω)) / (n : ℝ)) atTop
      (𝓝 (∫ w, H w ∂(multiGauss d))) := by
  refine multiD_consistency hHmeas hint hlaw ?_
  intro i j hij
  exact hindep.indepFun hij

/-- The bounded-payoff instance of the seed's integrability hypothesis: any
a.e.-strongly-measurable payoff bounded by a constant (a **capped** claim — the
standard variance-reduction-friendly truncation of an unbounded payoff) is
integrable against the product law. -/
theorem multiD_integrable_of_bounded {H : (Fin d → ℝ) → ℝ}
    (hH : AEStronglyMeasurable H (multiGauss d)) (C : ℝ)
    (hb : ∀ w : Fin d → ℝ, ‖H w‖ ≤ C) : Integrable H (multiGauss d) :=
  memLp_one_iff_integrable.1 (MemLp.of_bound hH C (Filter.Eventually.of_forall hb))

end MultiD

/-! ### The canonical ensemble

The ensemble theorems above hypothesize their draws. On the sequence space `ℕ → ℝ` under
Mathlib's countable product `Measure.infinitePi` of standard normals, the coordinate maps have
law `N(0, 1)` (`Measure.infinitePi_map_eval`) and are mutually independent
(`iIndepFun_infinitePi`), so every hypothesis is discharged. -/

section Canonical

/-- The canonical Monte Carlo sample space: sequences `ω : ℕ → ℝ` under the product of
countably many standard normals (Mathlib's `Measure.infinitePi`); draw `i` is `ω i`. -/
noncomputable def canonicalEnsemble : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

instance canonicalEnsemble_isProbabilityMeasure : IsProbabilityMeasure canonicalEnsemble := by
  unfold canonicalEnsemble
  infer_instance

/-- Each canonical draw `ω ↦ ω i` is standard normal. -/
theorem hasLaw_canonical (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i) (gaussianReal 0 1) canonicalEnsemble :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

/-- The canonical draws are mutually independent. -/
theorem iIndepFun_canonical :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) canonicalEnsemble :=
  iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id

variable {S_0 K r σ T : ℝ}

/-- **Monte Carlo consistency for the put, on the canonical ensemble.** For `S₀, K, σ, T > 0`,
almost every sequence of i.i.d. standard-normal draws makes the sample mean of discounted put
payoffs converge to the Black–Scholes put `bsPutFormula K r σ S₀ T`. -/
theorem consistency_canonical (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    ∀ᵐ ω ∂canonicalEnsemble,
      Tendsto (fun n ↦ estimator S_0 K r σ T (fun i ω ↦ ω i) n ω) atTop
        (𝓝 (bsPutFormula K r σ S_0 T)) := by
  simpa only [bsPutFormula, neg_mul] using consistency_iid (μ := canonicalEnsemble)
    (Z := fun i ω ↦ ω i) ⟨⟨hS_0, hσ, hT, hasLaw_canonical 0⟩, hK⟩ hasLaw_canonical
    iIndepFun_canonical

/-- **Monte Carlo consistency for the call, on the canonical ensemble.** For `S₀, K, σ, T > 0`,
almost every sequence of i.i.d. standard-normal draws makes the sample mean of discounted call
payoffs converge to the Black–Scholes call `bsCallFormula K r σ S₀ T`. -/
theorem mc_call_consistency_canonical (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) :
    ∀ᵐ ω ∂canonicalEnsemble,
      Tendsto (fun n ↦ mcCallMean S_0 K r σ T (fun i ω ↦ ω i) n ω) atTop
        (𝓝 (bsCallFormula K r σ S_0 T)) := by
  simpa only [bsCallFormula, neg_mul] using mc_call_consistency_iid (μ := canonicalEnsemble)
    (Z := fun i ω ↦ ω i) ⟨⟨hS_0, hσ, hT, hasLaw_canonical 0⟩, hK⟩ hasLaw_canonical
    iIndepFun_canonical

/-- **Monte Carlo error bars for the call, on the canonical ensemble.** For `S₀, K, σ, T > 0`,
`√n·(mcCallMean n − bsCallFormula K r σ S₀ T) ⇒ 𝓝(0, Var(C))` in distribution, `C` the discounted
call
payoff of one draw; `mc_call_variance` gives `Var(C)` in closed form. -/
theorem mc_call_clt_canonical (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ Real.sqrt (n : ℝ) *
        (mcCallMean S_0 K r σ T (fun i ω ↦ ω i) n ω - bsCallFormula K r σ S_0 T))
      atTop (id : ℝ → ℝ) (fun _ ↦ canonicalEnsemble)
      (gaussianReal 0
        (Var[fun ω ↦ mcCallPayoff S_0 K r σ T (ω 0); canonicalEnsemble]).toNNReal) := by
  have h : BSCallHyp canonicalEnsemble S_0 K r σ T (fun ω ↦ ω 0) :=
    ⟨⟨hS_0, hσ, hT, hasLaw_canonical 0⟩, hK⟩
  have hclt :=
      mc_call_clt (Z := fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) h hasLaw_canonical iIndepFun_canonical
  rw [mean_mcCallPayoff_eq_bsCall h] at hclt
  rw [bsCallFormula, ← neg_mul]
  exact hclt

end Canonical

end MathFin.MonteCarlo
