/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.BlackScholes.GaussianSmoothing
public import MathFinLib.Models.Jumps.JumpDiffusionLevy
public import MathFinLib.Models.Jumps.JumpDiffusionOptionPrices
public import MathFinLib.Models.Jumps.MertonJumpDiffusion
public import MathFinLib.Pricing.Fourier.FourierCallPrice

/-!
# Merton's formula from the general jump-diffusion

Merton (1976) priced the call of a jump-diffusion with lognormal jumps as a Poisson series of
Black–Scholes prices (`mertonCallFormula`): given `n` jumps the log-return is Gaussian, so the call
is the Black–Scholes call at the jump-adjusted spot `S₀e^{−kΛ}(1 + k)ⁿ` and the volatility
`√(σ² + nδ²/T)`. This file derives it from the general jump-diffusion (`JumpDiffusionHyp`). With
log-jumps `N(log(1 + k) − δ²/2, δ²)`, whose multipliers `e^{Jᵢ}` have mean `1 + k`, Merton's
formula for a general jump law
(`JumpDiffusionHyp.call_poisson_mixture`) averages the Black–Scholes price over the sum of `n`
log-jumps, which is `N(n(log(1 + k) − δ²/2), nδ²)`. Gaussian smoothing
(`integral_bsCallFormula_mul_exp_gaussianReal_of_sq`) turns each average into the `n`-th term of the
series. The put is the same chain with the Black–Scholes put
(`JumpDiffusionHyp.put_poisson_mixture`, `integral_bsPutFormula_mul_exp_gaussianReal_of_sq`), so
Merton's
put–call parity is a corollary of the two formulas and not their input.

The same computation prices the call in the price process. At the compensated drift the call
price function is the call of the canonical model (`jumpDiffusionCallPrice_eq_canonical`). With
Gaussian jumps it is therefore Merton's series, and the conditional value of the call at every
date before maturity is Merton's 1976 formula at the current price and the remaining maturity.

The series is one of two formulas for the same price. The transform of the terminal price is
explicit for every jump law (`complexMGF_jumpDiffusionIncrementLaw`), so the Carr–Madan formula
(`fourierCallPrice`) prices the call by one integral over a frequency, for every jump law with a
moment `∫ e^{(1+a)x} dν < ∞`, `a > 0`, at any drift, and without a Gaussian part. At the compensated
drift and with `σ > 0` the series and the Fourier price agree.

## Main results

* `JumpDiffusionHyp.call_eq_mertonCallFormula`: with Gaussian log-jumps and the compensator `kΛ`,
  the call is `mertonCallFormula`.
* `JumpDiffusionHyp.put_eq_mertonPutFormula`: the put is `mertonPutFormula`, from the put mixing
  formula (`JumpDiffusionHyp.put_poisson_mixture`) and Gaussian smoothing of the Black–Scholes put
  (`integral_bsPutFormula_mul_exp_gaussianReal_of_sq`), the put's own chain and not put–call parity.
* `merton_put_call_parity`: `C − P = S₀ − Ke^{−rT}` for the two series, derived from the two
  formulas above and the parity of discounted payoffs on the canonical model.
* `JumpDiffusionHyp.discounted_terminal_merton`: with the compensator `kΛ` the discounted
  terminal price has mean `S₀`.
* Merton's model exists: `jumpDiffusionHyp_canonical` at Merton's jump law
  `N(log(1 + k) − δ²/2, δ²)`.
* `jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula`: with Gaussian jumps and the compensated
  drift `b = r − σ²/2 − Λk`, the call price function over `τ` is `mertonCallFormula` at the expected
  jump count `Λτ`.
* `JumpDiffusionProcess.condExp_call_eq_mertonCallFormula`: for `t < T`, the conditional value of
  the call given `𝓕_t` is `mertonCallFormula` at `S_t`, `T − t` and `Λ(T − t)`.
* `jumpDiffusionPutPrice_gaussian_eq_mertonPutFormula` and
  `JumpDiffusionProcess.condExp_put_eq_mertonPutFormula`: the same for `mertonPutFormula`,
  through the two put–call parities.
* `jumpDiffusionCallPrice_eq_fourierCallPrice`: the call price function by Fourier inversion, for
  a general jump law.
* `integral_bsCallFormula_poisson_eq_fourierCallPrice`: the series price and the Fourier price
  agree, for a general jump law; `mertonCallFormula_eq_fourierCallPrice`: the same for
  `mertonCallFormula`, with the transform in closed form.

## References

* [P. Carr and D. Madan, *Option valuation using the fast Fourier transform*][CarrMadan1999]
* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

Merton jump-diffusion, Poisson series, lognormal jumps, jump-adjusted volatility,
option pricing with jumps, Carr–Madan formula, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- Merton's log-jump law `N(log(1 + k) − δ²/2, δ²)` has `𝔼[e^J] = 1 + k`: the jump multipliers
have mean `1 + k` (the lognormal mean, `integral_exp_gaussianReal`). -/
lemma integral_exp_mertonJump {k : ℝ} (hk : -1 < k) (δ : ℝ) :
    ∫ x, rexp x ∂(gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) = 1 + k := by
  rw [integral_exp_gaussianReal, Real.coe_toNNReal _ (sq_nonneg δ), sub_add_cancel,
    Real.exp_log (show (0 : ℝ) < 1 + k by linarith)]

/-- With Merton's log-jumps the compensated drift `r − σ²/2 − Λ(𝔼[e^J] − 1)` is
`r − σ²/2 − Λk`. -/
lemma mertonJump_compensated {k : ℝ} (hk : -1 < k) (δ : ℝ) {r b σ : ℝ} {Λ : ℝ≥0}
    (hb : b = r - σ ^ 2 / 2 - Λ * k) :
    b = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x
      ∂(gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) - 1) := by
  rw [integral_exp_mertonJump hk δ, hb]
  ring

/-- **Put–call parity for discounted payoffs.** For an integrable terminal price `S` under a
probability measure, the discounted put payoff `D(K − S)⁺` has expectation
`𝔼[D(S − K)⁺] − 𝔼[D·S] + D·K`: pointwise the put payoff is the call payoff minus the forward plus
the strike (`max_zero_sub_max_neg_zero_eq_self`). -/
lemma integral_discounted_put_payoff {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {S : Ω → ℝ} (hS : Integrable S Q) (D K : ℝ) :
    ∫ ω, D * max (K - S ω) 0 ∂Q
      = ∫ ω, D * max (S ω - K) 0 ∂Q - ∫ ω, D * S ω ∂Q + D * K := by
  have hcall : Integrable (fun ω ↦ D * max (S ω - K) 0) Q :=
    ((hS.sub' (integrable_const K)).pos_part).const_mul D
  have hfwd : Integrable (fun ω ↦ D * S ω) Q := hS.const_mul D
  have hpar (ω : Ω) : D * max (K - S ω) 0
      = D * max (S ω - K) 0 - (D * S ω - D * K) := by
    have hx := max_zero_sub_max_neg_zero_eq_self (S ω - K)
    rw [neg_sub] at hx
    linear_combination -D * hx
  have hfwd' : Integrable (fun ω ↦ D * S ω - D * K) Q := hfwd.sub (integrable_const _)
  rw [integral_congr_ae (ae_of_all _ hpar), integral_sub hcall hfwd',
    integral_sub hfwd (integrable_const (D * K)), integral_const, probReal_univ, one_smul]
  ring

namespace JumpDiffusionHyp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {Λ : ℝ≥0} {Z : Ω → ℝ}
  {N : Ω → ℕ} {J : ℕ → Ω → ℝ}

/-- **Merton's formula from the general jump-diffusion.** With log-jumps
`Jᵢ ∼ N(log(1 + k) − δ²/2, δ²)` and the compensator `κ = kΛ`, the call is Merton's series
`mertonCallFormula`. With `n` jumps the jump part is `N(n(log(1 + k) − δ²/2), nδ²)`, and Gaussian
smoothing of the Black–Scholes price gives the `n`-th term
(`integral_bsCallFormula_mul_exp_gaussianReal_of_sq`). -/
theorem call_eq_mertonCallFormula (h : JumpDiffusionHyp Q Λ Z N J) {k δ : ℝ} (hk : -1 < k)
    (hJ : HasLaw (J 0) (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) Q)
    {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    ∫ ω, rexp (-r * T) * max (jumpDiffusionTerminal S_0 r σ T (k * Λ) (Z ω) (N ω)
        (fun i ↦ J i ω) - K) 0 ∂Q
      = mertonCallFormula S_0 K r σ T k δ Λ := by
  have hJexp : Integrable (fun ω ↦ rexp (J 0 ω)) Q := by
    simpa only [one_mul] using hJ.integrable_fun_comp (integrable_exp_mul_gaussianReal 1)
  have h1k : (0 : ℝ) < 1 + k := by linarith
  rw [h.call_poisson_mixture hJexp hS_0 hK hσ hT (k * Λ), mertonCallFormula]
  refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
  -- with `n` jumps the jump part is Gaussian
  have hsum : HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, J i ω)
      (gaussianReal (n * (Real.log (1 + k) - δ ^ 2 / 2)) (n * (δ ^ 2).toNNReal)) Q :=
    (hasLaw_sum_range_gaussianReal (fun i ↦ (h.J_ident i).symm.hasLaw hJ) h.J_indep n).congr
      (ae_of_all _ fun ω ↦ (Finset.sum_apply ω _ _).symm)
  have hvar : mertonVol σ δ T n ^ 2 * T = σ ^ 2 * T + ((n * (δ ^ 2).toNNReal : ℝ≥0) : ℝ) := by
    rw [mertonVol_sq_mul σ δ hT n, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (sq_nonneg δ)]
  have hbs : Measurable fun x ↦ bsCallFormula K r σ (S_0 * rexp (-(k * Λ)) * rexp x) T :=
    (measurable_bsCallFormula_spot K r σ T).comp (by fun_prop)
  calc ∫ ω, bsCallFormula K r σ (S_0 * rexp (-(k * Λ) + ∑ i ∈ Finset.range n, J i ω)) T ∂Q
      = ∫ ω, bsCallFormula K r σ (S_0 * rexp (-(k * Λ)) * rexp (∑ i ∈ Finset.range n, J i ω)) T ∂Q
        := by
        simp only [Real.exp_add, mul_assoc]
    _ = ∫ x, bsCallFormula K r σ (S_0 * rexp (-(k * Λ)) * rexp x) T
          ∂(gaussianReal (n * (Real.log (1 + k) - δ ^ 2 / 2)) (n * (δ ^ 2).toNNReal)) :=
        hsum.integral_comp hbs.aestronglyMeasurable
    _ = bsCallFormula K r (mertonVol σ δ T n) (S_0 * rexp (-(k * Λ))
          * rexp (n * (Real.log (1 + k) - δ ^ 2 / 2) + ((n * (δ ^ 2).toNNReal : ℝ≥0) : ℝ) / 2))
          T :=
        integral_bsCallFormula_mul_exp_gaussianReal_of_sq (mul_pos hS_0 (Real.exp_pos _)) hK hσ
          (mertonVol_pos hσ hT n) hT _ hvar
    _ = mertonCallTerm S_0 K r σ T k δ Λ n := by
        rw [mertonCallTerm_eq_bsCallFormula, mertonSpot, NNReal.coe_mul, NNReal.coe_natCast,
          Real.coe_toNNReal _ (sq_nonneg δ),
          show (n : ℝ) * (Real.log (1 + k) - δ ^ 2 / 2) + n * δ ^ 2 / 2 = n * Real.log (1 + k)
            by ring,
          Real.exp_nat_mul, Real.exp_log h1k]

/-- The discounted terminal price at the compensator `kΛ`, with Merton's Gaussian log-jumps, has
mean `S₀`: `𝔼[e^J] = 1 + k` (`integral_exp_mertonJump`), so the compensator of
`discounted_terminal_eq_iff` is `Λ(𝔼[e^J] − 1) = kΛ`. -/
theorem discounted_terminal_merton (h : JumpDiffusionHyp Q Λ Z N J) {k δ : ℝ} (hk : -1 < k)
    (hJ : HasLaw (J 0) (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) Q)
    (S_0 r σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, rexp (-r * T) * jumpDiffusionTerminal S_0 r σ T (k * Λ) (Z ω) (N ω)
        (fun i ↦ J i ω) ∂Q = S_0 := by
  have hJexp : Integrable (fun ω ↦ rexp (J 0 ω)) Q := by
    simpa only [one_mul] using hJ.integrable_fun_comp (integrable_exp_mul_gaussianReal 1)
  have hmean : ∫ ω, rexp (J 0 ω) ∂Q = 1 + k :=
    (hJ.integral_comp (f := rexp) measurable_exp.aestronglyMeasurable).trans
      (integral_exp_mertonJump hk δ)
  rw [h.discounted_terminal hJexp S_0 r σ hT (k * Λ), hmean,
    show -(k * (Λ : ℝ)) + Λ * (1 + k - 1) = 0 by ring, Real.exp_zero, mul_one]

/-- The `n`-jump conditional put value is the Black–Scholes put price function at the
jump-adjusted spot and volatility. -/
lemma mertonPutTerm_eq_bsPutFormula (S_0 K r σ T k δ : ℝ) (Λ : ℝ≥0) (n : ℕ) :
    mertonPutTerm S_0 K r σ T k δ Λ n
      = bsPutFormula K r (mertonVol σ δ T n) (mertonSpot S_0 k Λ n) T := by
  unfold mertonPutTerm bsPutFormula
  simp only [neg_mul]

/-- **Merton's put formula from the general jump-diffusion.** With log-jumps
`Jᵢ ∼ N(log(1 + k) − δ²/2, δ²)` and the compensator `κ = kΛ`, the put is Merton's series
`mertonPutFormula`. The same chain as for the call (`call_eq_mertonCallFormula`) with the
Black–Scholes put: the put mixing formula (`put_poisson_mixture`) averages `P_BS` over the sum of
`n` log-jumps, which is `N(n(log(1 + k) − δ²/2), nδ²)`, and Gaussian smoothing of the put
(`integral_bsPutFormula_mul_exp_gaussianReal_of_sq`) gives the `n`-th term. Put–call parity is not
used. -/
theorem put_eq_mertonPutFormula (h : JumpDiffusionHyp Q Λ Z N J) {k δ : ℝ} (hk : -1 < k)
    (hJ : HasLaw (J 0) (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) Q)
    {S_0 K r σ T : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) :
    ∫ ω, rexp (-r * T) * max (K - jumpDiffusionTerminal S_0 r σ T (k * Λ) (Z ω) (N ω)
        (fun i ↦ J i ω)) 0 ∂Q
      = mertonPutFormula S_0 K r σ T k δ Λ := by
  have hJexp : Integrable (fun ω ↦ rexp (J 0 ω)) Q := by
    simpa only [one_mul] using hJ.integrable_fun_comp (integrable_exp_mul_gaussianReal 1)
  have h1k : (0 : ℝ) < 1 + k := by linarith
  rw [h.put_poisson_mixture hJexp hS_0 hK hσ hT (k * Λ), mertonPutFormula]
  refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
  -- with `n` jumps the jump part is Gaussian
  have hsum : HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, J i ω)
      (gaussianReal (n * (Real.log (1 + k) - δ ^ 2 / 2)) (n * (δ ^ 2).toNNReal)) Q :=
    (hasLaw_sum_range_gaussianReal (fun i ↦ (h.J_ident i).symm.hasLaw hJ) h.J_indep n).congr
      (ae_of_all _ fun ω ↦ (Finset.sum_apply ω _ _).symm)
  have hvar : mertonVol σ δ T n ^ 2 * T = σ ^ 2 * T + ((n * (δ ^ 2).toNNReal : ℝ≥0) : ℝ) := by
    rw [mertonVol_sq_mul σ δ hT n, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (sq_nonneg δ)]
  have hbs : Measurable fun x ↦ bsPutFormula K r σ (S_0 * rexp (-(k * Λ)) * rexp x) T :=
    (measurable_bsPutFormula_spot K r σ T).comp (by fun_prop)
  calc ∫ ω, bsPutFormula K r σ (S_0 * rexp (-(k * Λ) + ∑ i ∈ Finset.range n, J i ω)) T ∂Q
      = ∫ ω, bsPutFormula K r σ (S_0 * rexp (-(k * Λ)) * rexp (∑ i ∈ Finset.range n, J i ω)) T ∂Q :=
        by
        simp only [Real.exp_add, mul_assoc]
    _ = ∫ x, bsPutFormula K r σ (S_0 * rexp (-(k * Λ)) * rexp x) T
          ∂(gaussianReal (n * (Real.log (1 + k) - δ ^ 2 / 2)) (n * (δ ^ 2).toNNReal)) :=
        hsum.integral_comp hbs.aestronglyMeasurable
    _ = bsPutFormula K r (mertonVol σ δ T n) (S_0 * rexp (-(k * Λ))
          * rexp (n * (Real.log (1 + k) - δ ^ 2 / 2) + ((n * (δ ^ 2).toNNReal : ℝ≥0) : ℝ) / 2))
          T :=
        integral_bsPutFormula_mul_exp_gaussianReal_of_sq (mul_pos hS_0 (Real.exp_pos _)) hK hσ
          (mertonVol_pos hσ hT n) hT _ hvar
    _ = mertonPutTerm S_0 K r σ T k δ Λ n := by
        rw [mertonPutTerm_eq_bsPutFormula, mertonSpot, NNReal.coe_mul, NNReal.coe_natCast,
          Real.coe_toNNReal _ (sq_nonneg δ),
          show (n : ℝ) * (Real.log (1 + k) - δ ^ 2 / 2) + n * δ ^ 2 / 2 = n * Real.log (1 + k)
            by ring,
          Real.exp_nat_mul, Real.exp_log h1k]

end JumpDiffusionHyp

/-- **Merton put–call parity**: `C − P = S₀ − Ke^{−rT}` for Merton's two series. On the canonical
model with Merton's jump law, the call and the put are the two series
(`call_eq_mertonCallFormula`, `put_eq_mertonPutFormula`), and the discounted put payoff is the call
payoff minus the forward plus the strike (`integral_discounted_put_payoff`), the forward being
worth `S₀` at the compensator (`discounted_terminal_merton`). Parity survives jump risk because of
the compensation, and is a theorem about the two payoffs, not an input to the put formula. -/
theorem merton_put_call_parity {S_0 K r σ T k : ℝ} (δ : ℝ) (Λ : ℝ≥0)
    (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T) (hk : -1 < k) :
    mertonCallFormula S_0 K r σ T k δ Λ - mertonPutFormula S_0 K r σ T k δ Λ
      = S_0 - K * rexp (-r * T) := by
  obtain ⟨h, hJ⟩ := jumpDiffusionHyp_canonical Λ
    (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal)
  have hJexp : Integrable (fun ω : ℝ × ℕ × (ℕ → ℝ) ↦ rexp (ω.2.2 0))
      (jumpDiffusionMeasure Λ
        (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal)) := by
    simpa only [one_mul] using (hJ 0).integrable_fun_comp (integrable_exp_mul_gaussianReal 1)
  rw [← h.call_eq_mertonCallFormula hk (hJ 0) hS_0 hK hσ hT (r := r),
    ← h.put_eq_mertonPutFormula hk (hJ 0) hS_0 hK hσ hT (r := r),
    integral_discounted_put_payoff (h.integrable_terminal hJexp S_0 r σ T (k * Λ)),
    h.discounted_terminal_merton hk (hJ 0) S_0 r σ hT.le]
  ring

/-- **Merton's 1976 formula for the call price function.** With log-jumps
`N(log(1 + k) − δ²/2, δ²)` and the compensated drift `b = r − σ²/2 − Λk`, the call price
function over a time `τ > 0` is Merton's series `mertonCallFormula` at the expected jump count
`Λτ`: the price function is the call of the canonical model with that expected jump count
(`jumpDiffusionCallPrice_eq_canonical`), with `𝔼[e^J] = 1 + k`
(`integral_exp_mertonJump`). -/
theorem jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula {S K r b σ k δ : ℝ} (hS : 0 < S)
    (hK : 0 < K) (hσ : 0 < σ) (hk : -1 < k) {Λ : ℝ≥0} (hb : b = r - σ ^ 2 / 2 - Λ * k)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    jumpDiffusionCallPrice S K r b σ Λ
        (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) τ
      = mertonCallFormula S K r σ τ k δ (Λ * τ) := by
  obtain ⟨h, hJ⟩ := jumpDiffusionHyp_canonical (Λ * τ)
    (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal)
  rw [jumpDiffusionCallPrice_eq_canonical S K (mertonJump_compensated hk δ hb) τ,
    integral_exp_mertonJump hk δ,
    show (Λ : ℝ) * τ * (1 + k - 1) = k * (Λ * τ : ℝ≥0) by push_cast; ring]
  exact h.call_eq_mertonCallFormula hk (hJ 0) hS hK hσ (NNReal.coe_pos.2 hτ)

/-- **Merton's 1976 put formula for the put price function.** With log-jumps
`N(log(1 + k) − δ²/2, δ²)` and the compensated drift `b = r − σ²/2 − Λk`, the put price function
over a time `τ > 0` is Merton's put series `mertonPutFormula` at the expected jump count `Λτ`: both
satisfy put–call parity with the same right side `S − Ke^{−rτ}`
(`jumpDiffusionCallPrice_eq_of_compensated`, `merton_put_call_parity`), and the calls agree. -/
theorem jumpDiffusionPutPrice_gaussian_eq_mertonPutFormula {S K r b σ k δ : ℝ} (hS : 0 < S)
    (hK : 0 < K) (hσ : 0 < σ) (hk : -1 < k) {Λ : ℝ≥0} (hb : b = r - σ ^ 2 / 2 - Λ * k)
    {τ : ℝ≥0} (hτ : 0 < τ) :
    jumpDiffusionPutPrice S K r b σ Λ
        (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal) τ
      = mertonPutFormula S K r σ τ k δ (Λ * τ) := by
  have hpar := jumpDiffusionCallPrice_eq_of_compensated (S := S) (K := K)
    (integrable_exp_gaussianReal _ _) (mertonJump_compensated hk δ hb) τ
  rw [jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula hS hK hσ hk hb hτ] at hpar
  linarith [merton_put_call_parity (r := r) δ (Λ * τ) hS hK hσ (NNReal.coe_pos.2 hτ) hk]

/-! ### The Fourier price -/

/-- **The jump-diffusion call price by Fourier inversion.** If the jump law has an exponential
moment `∫ e^{(1+a)x} dν < ∞` for some `a > 0`, then for `S, K > 0` the call price function over `τ`
is the discounted Carr–Madan integral (`fourierCallPrice`) of the transform
`z ↦ exp(z log S + τ(bz + σ²z²/2 + Λ(∫ e^{zx} dν − 1)))`. The drift, the volatility and the
maturity are unrestricted: with `σ = 0`, or at `τ = 0`, the log-return has atoms and the formula
still holds. -/
theorem jumpDiffusionCallPrice_eq_fourierCallPrice {S K : ℝ} (hS : 0 < S) (hK : 0 < K)
    (r b σ : ℝ) (Λ : ℝ≥0) {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℝ} (ha : 0 < a)
    (hν : Integrable (fun x ↦ rexp ((1 + a) * x)) ν) (τ : ℝ≥0) :
    jumpDiffusionCallPrice S K r b σ Λ ν τ = rexp (-r * τ) * fourierCallPrice
      (fun z ↦ Complex.exp (z * Real.log S + τ * (b * z + σ ^ 2 * z ^ 2 / 2
        + Λ * (complexMGF id ν z - 1)))) a (Real.log K) := by
  have hexp (y : ℝ) : rexp (Real.log S + y) = S * rexp y := by rw [Real.exp_add, Real.exp_log hS]
  have hX : Integrable (fun y ↦ rexp ((1 + a) * (Real.log S + y)))
      (jumpDiffusionIncrementLaw b σ Λ ν τ) := by
    simpa only [mul_add, Real.exp_add] using
      (integrable_exp_mul_jumpDiffusionIncrementLaw b σ Λ hν τ).const_mul _
  have h := integral_max_exp_sub_exp_eq_fourierCallPrice ha hX (Real.log K)
  simp only [hexp, Real.exp_log hK] at h
  rw [jumpDiffusionCallPrice_eq_integral, integral_const_mul, h]
  refine congrArg _ (fourierCallPrice_congr (fun v ↦ ?_) _)
  rw [Complex.exp_add, ← complexMGF_jumpDiffusionIncrementLaw b σ Λ ν (by simpa using hν) τ]
  simp only [complexMGF, id_eq, Complex.ofReal_add, mul_add, Complex.exp_add, integral_const_mul]

/-- **The series price and the Fourier price of the jump diffusion agree.** At the compensated
drift `b = r − σ²/2 − Λ(𝔼[e^J] − 1)`, with `σ, τ > 0` and `∫ e^{(1+a)x} dν < ∞` for some `a > 0`,
Merton's `Poisson(Λτ)` mixture of Black–Scholes prices equals the discounted Carr–Madan integral of
the transform of the terminal price. Both are the call price function
(`jumpDiffusionCallPrice_eq_merton`, `jumpDiffusionCallPrice_eq_fourierCallPrice`). -/
theorem integral_bsCallFormula_poisson_eq_fourierCallPrice {S K r b σ : ℝ} (hS : 0 < S)
    (hK : 0 < K) (hσ : 0 < σ) {Λ : ℝ≥0} {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℝ}
    (ha : 0 < a) (hν : Integrable (fun x ↦ rexp ((1 + a) * x)) ν)
    (hb : b = r - σ ^ 2 / 2 - Λ * (∫ x, rexp x ∂ν - 1)) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∫ n, ∫ j, bsCallFormula K r σ (S * rexp (-(Λ * τ * (∫ x, rexp x ∂ν - 1))
        + ∑ i ∈ Finset.range n, j i)) τ
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν) ∂(poissonMeasure (Λ * τ))
      = rexp (-r * τ) * fourierCallPrice (fun z ↦ Complex.exp (z * Real.log S
          + τ * (b * z + σ ^ 2 * z ^ 2 / 2 + Λ * (complexMGF id ν z - 1)))) a (Real.log K) := by
  have hν1 : Integrable rexp ν := by
    simpa only [one_mul, id_eq] using integrable_exp_mul_of_nonneg_of_le (X := id) hν zero_le_one
      (by linarith : (1 : ℝ) ≤ 1 + a)
  rw [← jumpDiffusionCallPrice_eq_merton hS hK hσ hν1 hb hτ,
    jumpDiffusionCallPrice_eq_fourierCallPrice hS hK r b σ Λ ha hν τ]

/-- **Merton's series by Fourier inversion.** With log-jumps `N(log(1 + k) − δ²/2, δ²)` and the
compensated drift `b = r − σ²/2 − Λk`, Merton's series over `τ > 0` equals the discounted
Carr–Madan integral of
`z ↦ exp(z log S + τ(bz + σ²z²/2 + Λ(exp(z(log(1 + k) − δ²/2) + δ²z²/2) − 1)))`, for every damping
`a > 0`: the Gaussian jumps have all exponential moments. -/
theorem mertonCallFormula_eq_fourierCallPrice {S K r b σ k δ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hk : -1 < k) {Λ : ℝ≥0} (hb : b = r - σ ^ 2 / 2 - Λ * k) {τ : ℝ≥0} (hτ : 0 < τ)
    {a : ℝ} (ha : 0 < a) :
    mertonCallFormula S K r σ τ k δ (Λ * τ) = rexp (-r * τ) * fourierCallPrice
      (fun z ↦ Complex.exp (z * Real.log S + τ * (b * z + σ ^ 2 * z ^ 2 / 2
        + Λ * (Complex.exp (z * (Real.log (1 + k) - δ ^ 2 / 2 : ℝ) + δ ^ 2 * z ^ 2 / 2) - 1))))
      a (Real.log K) := by
  rw [← jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula hS hK hσ hk hb hτ,
    jumpDiffusionCallPrice_eq_fourierCallPrice hS hK r b σ Λ ha (integrable_exp_mul_gaussianReal _)]
  simp only [complexMGF_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg δ), Complex.ofReal_pow]

namespace JumpDiffusionProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ} {b σ : ℝ} {Λ : ℝ≥0}

/-- **Merton's 1976 formula at every date before maturity.** In a jump-diffusion with log-jumps
`N(log(1 + k) − δ²/2, δ²)` at the compensated drift `b = r − σ²/2 − Λk`, for `t < T` the
conditional value of the call given `𝓕_t` is Merton's series `mertonCallFormula` at the current
price `S_t = S₀e^{X_t}`, the remaining maturity `T − t` and the expected number of jumps
`Λ(T − t)` (`condExp_call`, `jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula`). -/
theorem condExp_call_eq_mertonCallFormula {k δ : ℝ}
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ
      (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal))
    (hk : -1 < k) {r : ℝ} (hb : b = r - σ ^ 2 / 2 - Λ * k)
    {S_0 K : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) {t T : ℝ≥0} (htT : t < T) :
    P[fun ω ↦ rexp (-r * (T - t : ℝ≥0)) * max (S_0 * rexp (X T ω) - K) 0 | 𝓕 t]
      =ᵐ[P] fun ω ↦ mertonCallFormula (S_0 * rexp (X t ω)) K r σ (T - t : ℝ≥0) k δ
        (Λ * (T - t)) :=
  (h.condExp_call (integrable_exp_gaussianReal _ _) S_0 K r htT.le).trans <|
    ae_of_all _ fun _ ↦ jumpDiffusionCallPrice_gaussian_eq_mertonCallFormula
      (mul_pos hS_0 (Real.exp_pos _)) hK hσ hk hb (tsub_pos_of_lt htT)

/-- **Merton's 1976 put formula at every date before maturity.** Under the hypotheses of
`condExp_call_eq_mertonCallFormula`, the conditional value of the put given `𝓕_t` is Merton's put
series `mertonPutFormula` at `S_t`, `T − t` and `Λ(T − t)` (`condExp_put`,
`jumpDiffusionPutPrice_gaussian_eq_mertonPutFormula`). -/
theorem condExp_put_eq_mertonPutFormula {k δ : ℝ}
    (h : JumpDiffusionProcess P 𝓕 X b σ Λ
      (gaussianReal (Real.log (1 + k) - δ ^ 2 / 2) (δ ^ 2).toNNReal))
    (hk : -1 < k) {r : ℝ} (hb : b = r - σ ^ 2 / 2 - Λ * k)
    {S_0 K : ℝ} (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) {t T : ℝ≥0} (htT : t < T) :
    P[fun ω ↦ rexp (-r * (T - t : ℝ≥0)) * max (K - S_0 * rexp (X T ω)) 0 | 𝓕 t]
      =ᵐ[P] fun ω ↦ mertonPutFormula (S_0 * rexp (X t ω)) K r σ (T - t : ℝ≥0) k δ
        (Λ * (T - t)) :=
  have := h.isProbabilityMeasure
  (h.condExp_put hS_0.le K r htT.le).trans <|
    ae_of_all _ fun _ ↦ jumpDiffusionPutPrice_gaussian_eq_mertonPutFormula
      (mul_pos hS_0 (Real.exp_pos _)) hK hσ hk hb (tsub_pos_of_lt htT)

end JumpDiffusionProcess

end MathFinLib
