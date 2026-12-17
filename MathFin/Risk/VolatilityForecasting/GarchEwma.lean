/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Risk.Gaussian
public import MathFin.Risk.CoherentAxioms
public import MathFin.Choice.Portfolio.MarkowitzNAsset

/-!
# The GARCH(1,1) and EWMA variance recursions

The variance-recursion family of volatility forecasting: the exponentially weighted moving
average (EWMA, Hull's equation 23.7) and GARCH(1,1) (Hull's equations 23.8 and 23.9, Bollerslev's
1986 model). Each recursion is deterministic on a supplied squared-return sequence and
defines the output `σ²ₜ`.

## Main definitions

* `ewmaVar`: the EWMA recursion `σ²ₜ = λ σ²ₜ₋₁ + (1 − λ) r²ₜ₋₁` from the initial variance `σ₀²`.
* `garchVar`: the GARCH(1,1) recursion `σ²ₜ = ω + α r²ₜ₋₁ + β σ²ₜ₋₁`.
* `garchForecast`: the multi-step forecast recursion `fₙ₊₁ = ω + (α + β) fₙ`,
  after replacing the future squared return with the forecast itself.
* `archVar`: the ARCH(m) recursion `σ²ₜ₊₁ = ω + Σᵢαᵢ r²ₜ₋ᵢ` (the free-intercept form of
  Hull's equation 23.5, `ω = γV_L` in his notation) — no variance-feedback term, so the lag
  sum is the whole recursion; `archVar_one_eq_garchVar`: ARCH(1) is GARCH(1,1) at `β = 0`.
* `garchLogLik`: the conditional Gaussian log-likelihood of the return window `r²₁, …, r²ₙ`
  against the GARCH recursion's one-step forecasts, `−½·ln(2πσ²ₖ₊₁) − r²ₖ₊₁/(2σ²ₖ₊₁)` per step.
* `ewmaCov`: the EWMA covariance-matrix recursion `Σₜ₊₁ = λ Σₜ + (1 − λ) Sₜ` (Hull's covariance
  slides), one weight `λ` for every entry.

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
* `archVar_valueAtRisk`: the same closed form for ARCH(m) one step ahead, the printed lag sum
  in the volatility slot.
* `garchLogLik_exp_eq_prod`: the exponential of the GARCH log-likelihood is the product of the
  conditional Gaussian densities `(2πσ²ₖ₊₁)^(−1/2)·exp(−r²ₖ₊₁/(2σ²ₖ₊₁))` when the recursion
  output is positive on the window — the maximum-likelihood objective read as a likelihood
  (each day's return conditioned on the returns through the day before).
* `ewmaCov_dotProduct_eq_ewmaVar`: the portfolio-variance functional of the EWMA covariance
  recursion driven by outer products equals the scalar EWMA recursion run on the squared
  portfolio returns — the matrix recursion moves the quadratic form along the scalar one. With
  single-`λ` averaging this is what keeps the matrix a genuine covariance matrix
  (`ewmaCov_posSemidef`, private: a convex combination of PSD matrices with one weight per
  matrix is PSD), and the entrywise-mixed-weight shortcut fails it
  (`ewmaCovMixed_not_posSemidef`, private: a two-asset computation reaching `−7/10` at the
  quadratic form `(1, −1)`).

The long-run variance, the deviation identity `fₙ = ω/(1−α−β) + (α+β)ⁿ (f₀ − ω/(1−α−β))` and the
weight-decay identities are the private lemmas the statements stand on; the half-life
`ln(1/2)/ln(α+β)` is the algebraic inverse of the persistence power and is not stated separately.
Maximum-likelihood ESTIMATION — maximizing `garchLogLik` over the parameters, consistency,
variance targeting — stays out of scope; the likelihood itself and its exponential form are in.
The law of the recursion is represented by the likelihood product only, not by a measure-level
statement.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 23, equations 23.4–23.9
  (23.4–23.5 the ARCH(m) form, the maximum-likelihood slides, the EWMA covariance slides) and
  equations 23.7, 23.8, 23.9
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques
  and Tools*][McNeilFreyEmbrechts], §4.2
* [T. Bollerslev, *Generalized autoregressive conditional heteroskedasticity*][Bollerslev1986]
* [K. Sheppard, *arch: the EWMAVariance and GARCH volatility-process documentation*][ArchSheppard]
* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 21 (the
  square-root-bias constants the corpus entry `mf-garch-riders` cites this file alongside)
* [N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions,
  Vol.~1*][JohnsonKotzBalakrishnan1994], ch. 18 (the χ² mean; same entry)

The slide text of Hull's chapter carries the equation numbers and the facts that the weights
sum to one (`γ + α + β = 1` with `ω = γV_L`) and that the EWMA weights decline exponentially,
but the formulas themselves are images; the printed recursions were verified against the
documentation of the `arch` volatility-process library (Sheppard: the EWMA recursion
`σ²ₜ = λσ²ₜ₋₁ + (1−λ)ε²ₜ₋₁` and the GARCH power form) and the GARCH(p,q) specification in
Bollerslev's notation. The closed forms proved here are derived from the recursions.

## Tags

EWMA variance, GARCH(1,1), variance recursion, volatility forecasting, long-run variance,
exponentially weighted moving average, value-at-risk scaling, MSC 62M10, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFin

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
bridge `valueAtRisk_const_mul_of_hasGaussianLaw` with the standard parameters substituted;
for `s < 0` the square root is the junk `0`. -/
private theorem valueAtRisk_gaussian_scale (hX : HasGaussianLaw X P) (hμ : P[X] = 0)
    (hVar : Var[X; P] = 1) (hα : α ∈ Ioo 0 1) (s : ℝ) :
    valueAtRisk (fun ω ↦ √s * X ω) P α = √s * PhiInv α := by
  rw [valueAtRisk_const_mul_of_hasGaussianLaw hX hα (Real.sqrt_nonneg s), hμ, hVar]
  simp [gaussianVaR]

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

/-! ## The riders: ARCH(m), the likelihood, the EWMA covariance kernel -/

/-- The ARCH(m) variance recursion, the free-intercept generalization of Hull's equation 23.5
(`ω = γV_L` in his notation, where the printed form carries the long-run term and the weights
sum to one): `σ²ₜ₊₁ = ω + Σᵢ₌₀^(m−1) αᵢ r²ₜ₋ᵢ` from the initial variance `v0`, on the
squared-return sequence `r2`, with lag weights `al`. ARCH has no variance-feedback term, so
this one-step rule is already the whole recursion: `σ²ₜ` for `t ≥ 1` is the lag sum. At
`t < i` the truncated index `r2 (t - i)` reads the initial segment — the junk reading
of the unbounded backward window. -/
noncomputable def archVar (r2 : ℕ → ℝ) (om : ℝ) (m : ℕ) (al : ℕ → ℝ) (v0 : ℝ) : ℕ → ℝ
  | 0 => v0
  | t + 1 => om + ∑ i ∈ Finset.range m, al i * r2 (t - i)

/-- **ARCH(1) is GARCH(1,1) with the persistence `β` set to zero**: the ARCH(1) recursion
`archVar r2 om 1 (fun _ ↦ al) v0` and the GARCH(1,1) recursion `garchVar r2 om al 0 v0`
produce the same variance sequence. -/
lemma archVar_one_eq_garchVar (r2 : ℕ → ℝ) (om al v0 : ℝ) (t : ℕ) :
    archVar r2 om 1 (fun _ ↦ al) v0 t = garchVar r2 om al 0 v0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [archVar, garchVar]
    simp

/-- **The ARCH(m) value-at-risk**, the free-intercept form of Hull's equation 23.5
(`ω = γV_L` in his notation) read through the Gaussian value-at-risk closed form: for a
standard Gaussian loss `X` (mean zero, variance one), the value-at-risk one step ahead, of the
loss scaled by the ARCH(m) volatility `√σ²ₜ₊₁`, carries the lag sum in the volatility slot,
`VaR_α(√σ²ₜ₊₁ · X) = √(ω + Σᵢ₌₀^(m−1) αᵢ r²ₜ₋ᵢ) Φ⁻¹(α)`. As with
the EWMA and GARCH(1,1) headlines the identity is algebraic: for weights or return-squares that
drive the lag sum negative the quantity under the square root need not be a variance. -/
theorem archVar_valueAtRisk (hX : HasGaussianLaw X P) (hμ : P[X] = 0) (hVar : Var[X; P] = 1)
    (hα : α ∈ Ioo 0 1) (r2 : ℕ → ℝ) (om : ℝ) (m : ℕ) (al : ℕ → ℝ) (v0 : ℝ) (t : ℕ) :
    valueAtRisk (fun ω ↦ √(archVar r2 om m al v0 (t + 1)) * X ω) P α
        = √(om + ∑ i ∈ Finset.range m, al i * r2 (t - i)) * PhiInv α := by
  rw [valueAtRisk_gaussian_scale hX hμ hVar hα, archVar]

/-- The GARCH(1,1) conditional Gaussian log-likelihood over the return window
`r²₁, …, r²ₙ`, Hull's maximum-likelihood objective: each piece pairs the day-`k+1` squared
return `r²ₖ₊₁` with the one-step forecast `σ²ₖ₊₁ = ω + α r²ₖ + βσ²ₖ` (built from the returns
through day `k`, so no density piece depends on its own observation — the convention of Hull's
maximum-likelihood slides), and is the printed Gaussian log-density
`−½·ln(2πσ²ₖ₊₁) − r²ₖ₊₁/(2σ²ₖ₊₁)`. `Real.log` and `/` are total functions: at a non-positive
recursion output the piece takes its junk value and is not a log-density. -/
noncomputable def garchLogLik (r2 : ℕ → ℝ) (om al be v0 : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * garchVar r2 om al be v0 (k + 1))
      - r2 (k + 1) / (2 * garchVar r2 om al be v0 (k + 1)))

/-- **The exponential of the GARCH log-likelihood is the joint conditional density of the
return window**: when the recursion output is positive at every step of the window, `exp ℓ` is
the product of the conditional Gaussian densities
`(2πσ²ₖ₊₁)^(−1/2)·exp(−r²ₖ₊₁/(2σ²ₖ₊₁))` of the day-`k+1` returns given the returns through
day `k` — Hull's maximum-likelihood objective read as a likelihood, the product form his MLE
slides maximize. Consistency and variance targeting stay out of scope. -/
theorem garchLogLik_exp_eq_prod (r2 : ℕ → ℝ) (om al be v0 : ℝ) (n : ℕ)
    (hpos : ∀ k ∈ Finset.range n, 0 < garchVar r2 om al be v0 (k + 1)) :
    Real.exp (garchLogLik r2 om al be v0 n)
        = ∏ k ∈ Finset.range n,
            (2 * Real.pi * garchVar r2 om al be v0 (k + 1)) ^ (-(1 / 2 : ℝ))
              * Real.exp (-(r2 (k + 1) / (2 * garchVar r2 om al be v0 (k + 1)))) := by
  rw [garchLogLik, Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hy : 0 < 2 * Real.pi * garchVar r2 om al be v0 (k + 1) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (hpos k hk)
  have hpiece : Real.exp (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * garchVar r2 om al be v0 (k + 1))
        - r2 (k + 1) / (2 * garchVar r2 om al be v0 (k + 1)))
      = Real.exp (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * garchVar r2 om al be v0 (k + 1)))
        * Real.exp (-(r2 (k + 1) / (2 * garchVar r2 om al be v0 (k + 1)))) := by
    rw [Real.exp_sub, div_eq_inv_mul, Real.exp_neg, mul_comm]
  rw [hpiece, Real.rpow_def_of_pos hy,
    mul_comm (Real.log (2 * Real.pi * garchVar r2 om al be v0 (k + 1))) (-(1 / 2 : ℝ))]

/-! ### The EWMA covariance kernel

Hull's covariance slides extend the EWMA variance recursion to a matrix: the whole covariance
matrix `Σₜ` follows `Σₜ₊₁ = λ Σₜ + (1 − λ) Sₜ` with `Sₜ` the newest outer-product matrix, one
`λ` for every entry — which is what keeps the matrix "internally consistent", i.e. a genuine
covariance matrix at every step. -/

/-- The EWMA covariance-matrix recursion (Hull's covariance slides): `Σₜ₊₁ = λ Σₜ + (1 − λ) Sₜ`
from the initial matrix `Σ₀`, on the driver sequence `S` of newest outer-product matrices. One
weight `λ` for every entry; a number-valued recursion, no stochastic reading is claimed. -/
noncomputable def ewmaCov {ι : Type*} (S : ℕ → Matrix ι ι ℝ) (lam : ℝ)
    (S0 : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => S0
  | t + 1 => lam • ewmaCov S lam S0 t + (1 - lam) • S t

/-- One EWMA covariance step, read on the portfolio-variance functional. -/
private lemma dotProduct_ewmaCov_succ {ι : Type*} [Fintype ι] (S : ℕ → Matrix ι ι ℝ)
    (lam : ℝ) (S0 : Matrix ι ι ℝ) (w : ι → ℝ) (t : ℕ) :
    w ⬝ᵥ (ewmaCov S lam S0 (t + 1) *ᵥ w)
        = lam * w ⬝ᵥ (ewmaCov S lam S0 t *ᵥ w) + (1 - lam) * w ⬝ᵥ (S t *ᵥ w) := by
  rw [ewmaCov, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- **The EWMA covariance recursion moves the portfolio-variance functional along the scalar
EWMA recursion** (the bridge form of Hull's covariance slides): at every portfolio `w` the
quadratic form of the EWMA covariance matrix driven by the outer products of a return-vector
sequence equals the scalar `ewmaVar` recursion run on the squared portfolio returns
`(w ⬝ᵥ rₜ)²`, from the initial quadratic form `w ⬝ᵥ (Σ₀ *ᵥ w)`. -/
theorem ewmaCov_dotProduct_eq_ewmaVar {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (r : ℕ → ι → ℝ) (lam : ℝ) (S0 : Matrix ι ι ℝ) (t : ℕ) :
    w ⬝ᵥ (ewmaCov (fun s ↦ Matrix.of fun i j ↦ r s i * r s j) lam S0 t *ᵥ w)
        = ewmaVar (fun s ↦ (w ⬝ᵥ (r s)) ^ 2) lam (w ⬝ᵥ (S0 *ᵥ w)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [dotProduct_ewmaCov_succ, ih, ewmaVar]
    have hq : w ⬝ᵥ ((Matrix.of fun i j ↦ r t i * r t j) *ᵥ w) = (w ⬝ᵥ (r t)) ^ 2 := by
      rw [dotProduct_mulVec_eq_sum, pow_two, dotProduct, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.of_apply]
      ring
    rw [hq]

/-- Positive semidefiniteness survives the single-`λ` EWMA averaging — Hull's "internally
consistent" remark: a convex combination of PSD matrices with one weight per matrix, not one per
entry, is PSD. Kept private: `Matrix.PosSemidef` names no finance concept. -/
private lemma ewmaCov_posSemidef {ι : Type*} (S : ℕ → Matrix ι ι ℝ)
    (lam : ℝ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (S0 : Matrix ι ι ℝ) (hS0 : S0.PosSemidef) (hS : ∀ t, (S t).PosSemidef)
    (t : ℕ) :
    (ewmaCov S lam S0 t).PosSemidef := by
  have hstep : ∀ A B : Matrix ι ι ℝ, A.PosSemidef → B.PosSemidef →
      (lam • A + (1 - lam) • B).PosSemidef := fun A B hA hB ↦
    (hA.smul hl0).add (hB.smul (sub_nonneg.mpr hl1))
  induction t with
  | zero => exact hS0
  | succ t ih =>
    rw [ewmaCov]
    exact hstep _ _ ih (hS t)

/-- The entrywise-mixed EWMA covariance recursion: each entry `(i, j)` carries its own decay
`L i j` — the practitioner shortcut of putting a different `λ` on the covariances than on the
variances. Kept private: it exists only to carry the failure example below. -/
private noncomputable def ewmaCovMixed {ι : Type*} (S : ℕ → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (S0 : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => S0
  | t + 1 => Matrix.of fun i j ↦ L i j * ewmaCovMixed S L S0 t i j + (1 - L i j) * S t i j

/-- The mixed-weight shortcut breaks positive semidefiniteness: from the unit-correlation
kernel `Σ₀ = [[1, 1/2], [1/2, 1]]` with zero return vectors and weight `1/10` on the variances
but `9/10` on the covariances, the one-step matrix takes the quadratic form at `(1, −1)` to
`−7/10 < 0`. -/
private lemma ewmaCovMixed_not_posSemidef :
    ¬ ((ewmaCovMixed (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.of fun i j ↦ if i = j then (1 : ℝ) / 10 else 9 / 10)
        (Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 1 / 2)) 1).PosSemidef := by
  intro h
  have hstar : star (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)
      = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1 := by
    funext i
    fin_cases i <;> simp
  have hq := h.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)
  rw [hstar] at hq
  simp only [ewmaCovMixed, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.zero_apply] at hq
  norm_num at hq

end GarchEwma

end MathFin
