/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Risk.GaussianValueAtRisk
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The ARCH(m), GARCH(1,1) and EWMA variance recursions

The variance-recursion family of volatility forecasting: the exponentially weighted moving
average (EWMA, Hull's equation 23.7) and GARCH(1,1) (Hull's equations 23.8 and 23.9,
Bollerslev's 1986 model), with ARCH(m) (Hull's equation 23.5), the Gaussian log-likelihood of
GARCH(1,1) and the EWMA covariance matrix. Each recursion is a
deterministic function of its supplied inputs.

## Main definitions

* `ewmaVar`: the EWMA recursion `σ²ₜ = λ σ²ₜ₋₁ + (1 − λ) r²ₜ₋₁` from the initial variance `σ₀²`.
* `garchVar`: the GARCH(1,1) recursion `σ²ₜ = ω + α r²ₜ₋₁ + β σ²ₜ₋₁`.
* `garchForecast`: the multi-step forecast recursion `fₙ₊₁ = ω + (α + β) fₙ`,
  after replacing the future squared return with the forecast itself.
* `archVar`: the ARCH(m) recursion `σ²ₜ₊₁ = ω + Σᵢ αᵢ r²ₜ₋ᵢ`.
* `garchLogLik`: the Gaussian log-likelihood of a return window under GARCH(1,1).
* `ewmaCov`: the EWMA covariance recursion `Σₜ₊₁ = λ Σₜ + (1 − λ) Sₜ`.

## Main results

* `ewmaVar_valueAtRisk`: the value-at-risk of a standard Gaussian loss scaled by the EWMA
  volatility is the exponentially weighted squared-return sum under the square root times the
  normal quantile, `VaR_α(√σ²ₜ · X) = √((1−λ) Σₖ λᵏ r²ₜ₋₁₋ₖ + λᵗ σ₀²) Φ⁻¹(α)` — the weight-decay
  identity of the EWMA recursion in the volatility slot of the Gaussian value-at-risk.
* `garchVar_valueAtRisk`: the same closed form for GARCH(1,1), whose recursion unrolls to
  `σ²ₜ = βᵗ σ₀² + ω Σₖ βᵏ + α Σₖ βᵏ r²ₜ₋₁₋ₖ` (geometric in β, the return sequence entering
  directly).
* `garchForecast_valueAtRisk_tendsto`: the Gaussian value-at-risk at the `n`-step forecast
  variance converges, as `n → ∞`, to the value-at-risk at the long-run variance
  `ω/(1 − α − β)`, for `α, β ≥ 0` with `α + β < 1`.
* `archVar_valueAtRisk`: the value-at-risk one day ahead under ARCH(m);
  `archVar_one_eq_garchVar`: ARCH(1) is GARCH(1,1) at `β = 0`.
* `exp_garchLogLik`: the exponential of the log-likelihood is the product of the conditional
  Gaussian densities, when the variances on the window are positive.
* `dotProduct_ewmaCov_mulVec`: the portfolio variance under the EWMA covariance matrix is the
  scalar EWMA of the squared portfolio returns.
* `posSemidef_ewmaCov`: with one weight `λ ∈ [0, 1]` for the whole matrix the recursion stays
  positive semidefinite; `exists_entrywise_ewma_not_posSemidef`: with a separate weight for each
  entry it can fail to.

The long-run variance, the deviation identity `fₙ = ω/(1−α−β) + (α+β)ⁿ (f₀ − ω/(1−α−β))` and the
weight-decay identities are the private lemmas the first three statements stand on; the half-life
`ln(1/2)/ln(α+β)` is the algebraic inverse of the persistence power and is not stated separately.
Maximising the likelihood, and a law of the returns under which `garchLogLik` is their joint
log-density, are out of scope.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 23, equations 23.5,
  23.7, 23.8, 23.9, table 23.1 (the likelihood objective) and the section on correlations
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques
  and Tools*][McNeilFreyEmbrechts], §4.2
* [T. Bollerslev, *Generalized autoregressive conditional heteroskedasticity*][Bollerslev1986]
* [K. Sheppard, *arch: the EWMAVariance and GARCH volatility-process documentation*][ArchSheppard]

The slide text of Hull's chapter carries the equation numbers and the facts that the weights
sum to one (`γ + α + β = 1` with `ω = γV_L`) and that the EWMA weights decline exponentially,
but the formulas themselves are images; the printed recursions were verified against the
documentation of the `arch` volatility-process library (Sheppard: the EWMA recursion
`σ²ₜ = λσ²ₜ₋₁ + (1−λ)ε²ₜ₋₁` and the GARCH power form) and the GARCH(p,q) specification in
Bollerslev's notation, whose case `p = 0` is the ARCH form. The closed
forms proved here are derived from the recursions.

## Tags

EWMA variance, EWMA covariance, ARCH(m), GARCH(1,1), log-likelihood, variance recursion,
volatility forecasting, long-run variance,
exponentially weighted moving average, value-at-risk scaling, MSC 62M10, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Real Filter Matrix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {α : ℝ}

namespace GarchEwma

/-- The EWMA (exponentially weighted moving average) variance recursion, Hull's equation 23.7:
`σ²ₜ = λ σ²ₜ₋₁ + (1 − λ) r²ₜ₋₁` from the initial variance `σ₀²`, on the squared-return sequence
`r2`. A number produced by the recurrence; no stochastic reading is claimed. For `0 < λ < 1`
with nonnegative inputs the output is a weighted average with exponentially declining weights;
outside that range the recursion still defines a number, but the weights need not be those
of a volatility average. -/
noncomputable def ewmaVar (r2 : ℕ → ℝ) (lam s0 : ℝ) : ℕ → ℝ
  | 0 => s0
  | t + 1 => lam * ewmaVar r2 lam s0 t + (1 - lam) * r2 t

/-- The GARCH(1,1) variance recursion, Hull's equations 23.8–23.9 and Bollerslev's model:
`σ²ₜ = ω + α r²ₜ₋₁ + β σ²ₜ₋₁` from the initial variance `v0`, on the squared-return sequence
`r2`. A number produced by the recurrence; no stochastic reading is claimed, and on a constant
return sequence `c` the recursion settles to `(ω + α c)/(1 − β)` when `|β| < 1` — in general
not the long-run variance, though the two coincide when the returns already sit at
`ω/(1 − α − β)`. -/
noncomputable def garchVar (r2 : ℕ → ℝ) (om al be v0 : ℝ) : ℕ → ℝ
  | 0 => v0
  | t + 1 => om + al * r2 t + be * garchVar r2 om al be v0 t

/-- The GARCH(1,1) multi-step variance forecast from the current variance `v`: the one-step
recursion with the unknown future squared return replaced by the forecast itself,
`fₙ₊₁ = ω + (α + β) fₙ`. The recurrence supplies `fₙ` as a deterministic forecast.
For `α + β ≠ 1` its fixed point is `ω/(1 − α − β)`, which the forecast approaches when
`α, β ≥ 0` with `α + β < 1`, and which in that window is a variance when also `ω ≥ 0`. -/
noncomputable def garchForecast (om al be v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => om + (al + be) * garchForecast om al be v n

/-- The GARCH(1,1) recursion unrolls geometrically in `β`: the initial variance carries weight
`βᵗ`, the constant `ω` is multiplied by the truncated geometric series, and the squared return
of `k` steps ago enters with weight `α βᵏ` — the recency form of Hull's weight sequence. -/
private lemma garchVar_eq_unrolled (r2 : ℕ → ℝ) (om al be v0 : ℝ) (t : ℕ) :
    garchVar r2 om al be v0 t
        = be ^ t * v0 + om * ∑ k ∈ Finset.range t, be ^ k
          + al * ∑ k ∈ Finset.range t, be ^ k * r2 (t - 1 - k) := by
  induction t with
  | zero => simp [garchVar]
  | succ t ih =>
    rw [garchVar, ih, Finset.sum_range_succ', Finset.sum_range_succ']
    have h1 : be * ∑ k ∈ Finset.range t, be ^ k
        = ∑ k ∈ Finset.range t, be ^ (k + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    have hsum : ∑ k ∈ Finset.range t, be ^ (k + 1) * r2 (t + 1 - 1 - (k + 1))
        = be * ∑ k ∈ Finset.range t, be ^ k * r2 (t - 1 - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [pow_succ, show (t + 1 : ℕ) - 1 - (k + 1) = t - 1 - k from by omega]
        ring
    rw [show (t + 1 : ℕ) - 1 - 0 = t from by omega, pow_zero, one_mul, ← h1, hsum]
    ring

/-- EWMA is the zero-intercept GARCH recurrence with weights `1 − λ` and `λ`. -/
private lemma ewmaVar_eq_garchVar (r2 : ℕ → ℝ) (lam s0 : ℝ) (t : ℕ) :
    ewmaVar r2 lam s0 t = garchVar r2 0 (1 - lam) lam s0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [ewmaVar, garchVar, ih, zero_add]
    ring

/-- Unroll the EWMA recursion by specializing the geometric GARCH weights. -/
private lemma ewmaVar_eq_weightedSum (r2 : ℕ → ℝ) (lam s0 : ℝ) (t : ℕ) :
    ewmaVar r2 lam s0 t
        = (1 - lam) * ∑ k ∈ Finset.range t, lam ^ k * r2 (t - 1 - k) + lam ^ t * s0 := by
  rw [ewmaVar_eq_garchVar, garchVar_eq_unrolled, zero_mul, add_zero, add_comm]

/-- The forecast recursion is affine with multiplier `α + β`: its `n`-th value is the fixed
point `ω/(1 − α − β)` plus the initial deviation scaled by the `n`-th persistence power. -/
private lemma garchForecast_eq (om al be v : ℝ) (hp1 : al + be ≠ 1) (n : ℕ) :
    garchForecast om al be v n
        = om / (1 - (al + be)) + (al + be) ^ n * (v - om / (1 - (al + be))) := by
  induction n with
  | zero => simp [garchForecast]
  | succ n ih =>
    rw [garchForecast, ih, pow_succ, mul_add]
    have key : om + (al + be) * (om / (1 - (al + be))) = om / (1 - (al + be)) := by
      field_simp
      ring
    rw [← add_assoc, key]
    ring

/-- The forecast tends to `ω/(1 − α − β)` when `α, β ≥ 0` and `α + β < 1`, the persistence
power decaying to zero — the long-run variance when also `ω ≥ 0`. -/
private lemma garchForecast_tendsto (om al be v : ℝ) (hal : 0 ≤ al) (hbe : 0 ≤ be)
    (hlt : al + be < 1) :
    Tendsto (garchForecast om al be v) atTop (nhds (om / (1 - (al + be)))) := by
  have hform : garchForecast om al be v
      = fun n => om / (1 - (al + be)) + (al + be) ^ n * (v - om / (1 - (al + be))) :=
    funext fun n => garchForecast_eq om al be v (by linarith) n
  rw [hform]
  simpa using Tendsto.add tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (add_nonneg hal hbe) hlt).mul tendsto_const_nhds)

/-- The value-at-risk of a standard Gaussian loss scaled by `√s`: the Gaussian scaling
theorem `valueAtRisk_affine_of_hasGaussianLaw` with the standard parameters substituted;
for `s < 0` the square root is the junk `0`. -/
private theorem valueAtRisk_gaussian_scale (hX : HasGaussianLaw X P) (hμ : P[X] = 0)
    (hVar : Var[X; P] = 1) (hα : α ∈ Ioo 0 1) (s : ℝ) :
    valueAtRisk (fun ω ↦ √s * X ω) P α = √s * PhiInv α := by
  simpa only [add_zero, hμ, hVar, Real.sqrt_one, one_mul, zero_add] using
    valueAtRisk_affine_of_hasGaussianLaw hX hα (Real.sqrt_nonneg s) 0

/-- **The EWMA value-at-risk**, Hull's equation 23.7 read through the Gaussian value-at-risk
closed form: for a standard Gaussian loss `X` (mean zero, variance one), the value-at-risk of
the loss scaled by the EWMA volatility `√σ²ₜ` is the exponentially weighted squared-return sum
under the square root times the normal quantile,
`VaR_α(√σ²ₜ · X) = √((1−λ) Σₖ λᵏ r²ₜ₋₁₋ₖ + λᵗ σ₀²) Φ⁻¹(α)`, with `σ²ₜ` the EWMA recursion's
output. The identity is algebraic: for `λ` outside `(0, 1)` or negative inputs the quantity
under the square root need not be a variance, and the recursion output is then not a
volatility average. -/
theorem ewmaVar_valueAtRisk (hX : HasGaussianLaw X P) (hμ : P[X] = 0) (hVar : Var[X; P] = 1)
    (hα : α ∈ Ioo 0 1) (r2 : ℕ → ℝ) (lam s0 : ℝ) (t : ℕ) :
    valueAtRisk (fun ω ↦ √(ewmaVar r2 lam s0 t) * X ω) P α
        = √((1 - lam) * ∑ k ∈ Finset.range t, lam ^ k * r2 (t - 1 - k) + lam ^ t * s0)
          * PhiInv α := by
  rw [valueAtRisk_gaussian_scale hX hμ hVar hα, ewmaVar_eq_weightedSum]

/-- **The GARCH(1,1) value-at-risk**: for a standard Gaussian loss `X` (mean zero, variance
one), the value-at-risk of the loss scaled by the GARCH(1,1) volatility `√σ²ₜ` carries the
unrolled recursion in the volatility slot,
`VaR_α(√σ²ₜ · X) = √(βᵗ σ₀² + ω Σₖ βᵏ + α Σₖ βᵏ r²ₜ₋₁₋ₖ) Φ⁻¹(α)` — the weight α inside the
last sum is Hull's GARCH return weight `al`, distinct from the value-at-risk level α of
`VaR_α` and `Φ⁻¹(α)`. The identity is algebraic: for `ω < 0`, a negative weight `al` or `be`,
negative inputs, or a squared-return sequence with negative entries the quantity under the
square root need not be a variance. -/
theorem garchVar_valueAtRisk (hX : HasGaussianLaw X P) (hμ : P[X] = 0) (hVar : Var[X; P] = 1)
    (hα : α ∈ Ioo 0 1) (r2 : ℕ → ℝ) (om al be v0 : ℝ) (t : ℕ) :
    valueAtRisk (fun ω ↦ √(garchVar r2 om al be v0 t) * X ω) P α
        = √(be ^ t * v0 + om * ∑ k ∈ Finset.range t, be ^ k
            + al * ∑ k ∈ Finset.range t, be ^ k * r2 (t - 1 - k))
          * PhiInv α := by
  rw [valueAtRisk_gaussian_scale hX hμ hVar hα, garchVar_eq_unrolled]

/-- **The long-run Gaussian value-at-risk**: for a standard Gaussian loss `X` (mean zero,
variance one), the value-at-risk of the loss scaled by the `n`-step GARCH(1,1) forecast
volatility converges, as `n → ∞`, to the value-at-risk at the long-run volatility
`√(ω/(1 − α − β))` — the value-at-risk of the long-run variance. The persistence power in the
forecast deviation decays to zero when `α, β ≥ 0` and `α + β < 1`. For `ω < 0` the limit is the
junk value of the square root at a negative long-run variance. -/
theorem garchForecast_valueAtRisk_tendsto (hX : HasGaussianLaw X P) (hμ : P[X] = 0)
    (hVar : Var[X; P] = 1) (hα : α ∈ Ioo 0 1) (om al be v : ℝ) (hal : 0 ≤ al) (hbe : 0 ≤ be)
    (hlt : al + be < 1) :
    Tendsto
      (fun n : ℕ => valueAtRisk (fun ω ↦ √(garchForecast om al be v n) * X ω) P α)
      atTop (nhds (√(om / (1 - (al + be))) * PhiInv α)) := by
  have heq : (fun n : ℕ => √(garchForecast om al be v n) * PhiInv α)
      =ᶠ[atTop] (fun n : ℕ => valueAtRisk (fun ω ↦ √(garchForecast om al be v n) * X ω) P α) :=
    Eventually.of_forall fun n =>
      (valueAtRisk_gaussian_scale hX hμ hVar hα (garchForecast om al be v n)).symm
  exact Tendsto.congr' heq
    ((garchForecast_tendsto om al be v hal hbe hlt).sqrt.mul tendsto_const_nhds)

/-! ## ARCH(m) -/

/-- The ARCH(m) variance recursion `σ²ₜ₊₁ = ω + Σᵢ₌₀^(m−1) αᵢ r²ₜ₋ᵢ` from the initial variance
`v0`, on the squared-return sequence `r2` with lag weights `al`. This is Hull's equation 23.5
with `ω = γV_L`; the weights need not sum to one with `γ`. For `t < i` the index `t - i` is `0`,
so the lags that reach before the first return repeat `r2 0`; the textbook sum needs
`m ≤ t + 1`. -/
noncomputable def archVar (r2 : ℕ → ℝ) (om : ℝ) (m : ℕ) (al : ℕ → ℝ) (v0 : ℝ) : ℕ → ℝ
  | 0 => v0
  | t + 1 => om + ∑ i ∈ Finset.range m, al i * r2 (t - i)

/-- **ARCH(1) is GARCH(1,1) at `β = 0`.** -/
theorem archVar_one_eq_garchVar (r2 : ℕ → ℝ) (om al v0 : ℝ) (t : ℕ) :
    archVar r2 om 1 (fun _ ↦ al) v0 t = garchVar r2 om al 0 v0 t := by
  cases t <;> simp [archVar, garchVar]

/-- **The ARCH(m) value-at-risk**: for a standard Gaussian loss `X`, the value-at-risk of the loss
scaled by the ARCH(m) volatility of day `t + 1` is `√(ω + Σᵢ₌₀^(m−1) αᵢ r²ₜ₋ᵢ) Φ⁻¹(α)`. If the
sum is negative the square root is the junk `0` and the scale is not a volatility. -/
theorem archVar_valueAtRisk (hX : HasGaussianLaw X P) (hμ : P[X] = 0) (hVar : Var[X; P] = 1)
    (hα : α ∈ Ioo 0 1) (r2 : ℕ → ℝ) (om : ℝ) (m : ℕ) (al : ℕ → ℝ) (v0 : ℝ) (t : ℕ) :
    valueAtRisk (fun ω ↦ √(archVar r2 om m al v0 (t + 1)) * X ω) P α
        = √(om + ∑ i ∈ Finset.range m, al i * r2 (t - i)) * PhiInv α :=
  valueAtRisk_gaussian_scale hX hμ hVar hα _

/-! ## The likelihood of a return window -/

/-- The GARCH(1,1) log-likelihood of the returns `r₁, …, rₙ`, given the day-`0` return and
variance: the sum over the days of `−½ ln(2πσ²ₖ) − r²ₖ/(2σ²ₖ)`, where `σ²ₖ` is the recursion
output on the squared returns up to day `k − 1`. Hull maximises `Σₖ (−ln σ²ₖ − r²ₖ/σ²ₖ)`, which is
twice this plus `n ln 2π`. It is a log-likelihood only when every `σ²ₖ` in the window is
positive. -/
noncomputable def garchLogLik (r : ℕ → ℝ) (om al be v0 : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-(1 / 2) * log (2 * π * garchVar (fun s ↦ r s ^ 2) om al be v0 (k + 1))
      - r (k + 1) ^ 2 / (2 * garchVar (fun s ↦ r s ^ 2) om al be v0 (k + 1)))

/-- **The exponential of the log-likelihood is the product of the conditional Gaussian
densities**: if the recursion output is positive on the window, `exp ℓ = ∏ₖ φ(rₖ; 0, σ²ₖ)`, with
`φ(·; 0, v)` the density of `N(0, v)`. -/
theorem exp_garchLogLik (r : ℕ → ℝ) (om al be v0 : ℝ) (n : ℕ)
    (hpos : ∀ k < n, 0 < garchVar (fun s ↦ r s ^ 2) om al be v0 (k + 1)) :
    exp (garchLogLik r om al be v0 n)
        = ∏ k ∈ Finset.range n, gaussianPDFReal 0
            (garchVar (fun s ↦ r s ^ 2) om al be v0 (k + 1)).toNNReal (r (k + 1)) := by
  rw [garchLogLik, exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hv := hpos k (Finset.mem_range.1 hk)
  rw [gaussianPDFReal, coe_toNNReal _ hv.le, sub_zero, sub_eq_add_neg, exp_add, neg_div,
    neg_mul, exp_neg, one_div_mul_eq_div, exp_half, exp_log (by positivity)]

/-! ## The EWMA covariance matrix -/

/-- The EWMA covariance recursion `Σₜ₊₁ = λ Σₜ + (1 − λ) Sₜ` from `Σ₀`, with one weight `λ` for
every entry. In Hull's covariance update `Sₜ` is the outer product `rₜ rₜᵀ` of the day's
returns. -/
noncomputable def ewmaCov {ι : Type*} (S : ℕ → Matrix ι ι ℝ) (lam : ℝ)
    (S0 : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => S0
  | t + 1 => lam • ewmaCov S lam S0 t + (1 - lam) • S t

/-- **The portfolio variance under the EWMA covariance matrix is the EWMA of the squared
portfolio returns**: for every weight vector `w`, the quadratic form `w ⬝ᵥ (Σₜ *ᵥ w)` of the
recursion driven by the outer products `rₛ rₛᵀ` is the scalar recursion `ewmaVar` on the squares
`(w ⬝ᵥ rₛ)²`. The quadratic form is a variance when `λ ∈ [0, 1]` and `Σ₀` is positive
semidefinite (`posSemidef_ewmaCov`); otherwise it need not be nonnegative. -/
theorem dotProduct_ewmaCov_mulVec {ι : Type*} [Fintype ι] (w : ι → ℝ) (r : ℕ → ι → ℝ)
    (lam : ℝ) (S0 : Matrix ι ι ℝ) (t : ℕ) :
    w ⬝ᵥ (ewmaCov (fun s ↦ vecMulVec (r s) (r s)) lam S0 t *ᵥ w)
        = ewmaVar (fun s ↦ (w ⬝ᵥ r s) ^ 2) lam (w ⬝ᵥ (S0 *ᵥ w)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ewmaCov, ewmaVar, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, ih, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm (r t) w,
      op_smul_eq_mul, smul_eq_mul, smul_eq_mul, sq]

/-- **One weight for the whole matrix keeps it a covariance matrix**: for `0 ≤ λ ≤ 1`, a positive
semidefinite start and positive semidefinite updates, every `Σₜ` is positive semidefinite. Outer
products are positive semidefinite (`Matrix.posSemidef_vecMulVec_self_star`). -/
theorem posSemidef_ewmaCov {ι : Type*} {S : ℕ → Matrix ι ι ℝ} {lam : ℝ} (hlam : lam ∈ Icc 0 1)
    {S0 : Matrix ι ι ℝ} (hS0 : S0.PosSemidef) (hS : ∀ t, (S t).PosSemidef) (t : ℕ) :
    (ewmaCov S lam S0 t).PosSemidef := by
  induction t with
  | zero => exact hS0
  | succ t ih => exact (ih.smul hlam.1).add ((hS t).smul (sub_nonneg.2 hlam.2))

/-- **A separate weight for each entry does not**: two perfectly correlated assets of unit
variance and a day without returns, with weight `1/10` on the variances and `9/10` on the
covariance. One update gives variances `1/10` and covariance `9/10`, and the long–short portfolio
`(1, −1)` has variance `−8/5`. -/
theorem exists_entrywise_ewma_not_posSemidef :
    ∃ L S0 S : Matrix (Fin 2) (Fin 2) ℝ, L.IsSymm ∧ (∀ i j, L i j ∈ Icc 0 1) ∧
      S0.PosSemidef ∧ S.PosSemidef ∧
      ¬ (Matrix.of fun i j ↦ L i j * S0 i j + (1 - L i j) * S i j).PosSemidef := by
  refine ⟨!![1 / 10, 9 / 10; 9 / 10, 1 / 10], vecMulVec 1 1, 0, ?_, ?_, ?_, .zero, fun h ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · simpa using posSemidef_vecMulVec_self_star (1 : Fin 2 → ℝ)
  · have := h.dotProduct_mulVec_nonneg ![1, -1]
    norm_num [mulVec, dotProduct, Fin.sum_univ_two, vecMulVec_apply] at this

end GarchEwma

end MathFinLib
