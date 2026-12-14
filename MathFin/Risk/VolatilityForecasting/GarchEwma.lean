/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Risk.Gaussian
public import MathFin.Risk.CoherentAxioms

/-!
# The GARCH(1,1) and EWMA variance recursions

The variance-recursion family of volatility forecasting: the exponentially weighted moving
average (EWMA, Hull's equation 23.7) and GARCH(1,1) (Hull's equations 23.8 and 23.9, Bollerslev's
1986 model). Each recursion is a deterministic recurrence on a squared-return sequence: `σ²ₜ` is
a number produced by the recurrence, not a conditional expectation of anything, and no
stochastic reading of the lagged squared return is claimed.

## Main definitions

* `ewmaVar`: the EWMA recursion `σ²ₜ = λ σ²ₜ₋₁ + (1 − λ) r²ₜ₋₁` from the initial variance `σ₀²`.
* `garchVar`: the GARCH(1,1) recursion `σ²ₜ = ω + α r²ₜ₋₁ + β σ²ₜ₋₁`.
* `garchForecast`: the multi-step forecast recursion `fₙ₊₁ = ω + (α + β) fₙ`, the deterministic
  content of the tower property: the one-step recursion with the unknown future squared return
  replaced by the forecast itself.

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

The long-run variance, the deviation identity `fₙ = ω/(1−α−β) + (α+β)ⁿ (f₀ − ω/(1−α−β))` and the
weight-decay identities are the private lemmas the three statements stand on; the half-life
`ln(1/2)/ln(α+β)` is the algebraic inverse of the persistence power and is not stated separately.
Maximum-likelihood estimation and the law of the recursion are out of scope.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 23, equations 23.7, 23.8,
  23.9
* [A. J. McNeil, R. Frey and P. Embrechts, *Quantitative Risk Management: Concepts, Techniques
  and Tools*][McNeilFreyEmbrechts], §4.2
* [T. Bollerslev, *Generalized autoregressive conditional heteroskedasticity*][Bollerslev1986]
* [K. Sheppard, *arch: the EWMAVariance and GARCH volatility-process documentation*][ArchSheppard]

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

open MeasureTheory ProbabilityTheory Set Real Filter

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
`fₙ₊₁ = ω + (α + β) fₙ`. This is the deterministic content of the tower property for the
GARCH(1,1) model; `fₙ` is a number produced by the recurrence, not a conditional expectation.
For `α + β ≠ 1` its fixed point is `ω/(1 − α − β)`, which the forecast approaches when
`α, β ≥ 0` with `α + β < 1`, and which in that window is a variance when also `ω ≥ 0`. -/
noncomputable def garchForecast (om al be v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => om + (al + be) * garchForecast om al be v n

/-- The EWMA recursion unrolls to the weight-decay identity: the initial variance `s0` carries
weight `λᵗ` and the squared return of `k` steps ago carries weight `(1 − λ) λᵏ`; the weights
sum to one for every `λ`, and for `t ≥ 1` they are nonnegative — those of a volatility average
— exactly when `0 ≤ λ ≤ 1`. -/
private lemma ewmaVar_eq_weightedSum (r2 : ℕ → ℝ) (lam s0 : ℝ) (t : ℕ) :
    ewmaVar r2 lam s0 t
        = (1 - lam) * ∑ k ∈ Finset.range t, lam ^ k * r2 (t - 1 - k) + lam ^ t * s0 := by
  induction t with
  | zero => simp [ewmaVar]
  | succ t ih =>
    rw [ewmaVar, ih, Finset.sum_range_succ']
    rw [show (t + 1 : ℕ) - 1 - 0 = t from by omega, pow_zero, one_mul]
    have hsum : ∑ k ∈ Finset.range t, lam ^ (k + 1) * r2 (t + 1 - 1 - (k + 1))
        = lam * ∑ k ∈ Finset.range t, lam ^ k * r2 (t - 1 - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [pow_succ, show (t + 1 : ℕ) - 1 - (k + 1) = t - 1 - k from by omega]
        ring
    rw [hsum]
    ring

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

end GarchEwma

end MathFin
