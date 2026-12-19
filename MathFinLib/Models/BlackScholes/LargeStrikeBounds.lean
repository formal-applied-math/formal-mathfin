/-
Copyright (c) 2026 Pavel Gusev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Gusev
-/
module

public import MathFinLib.Models.BlackScholes.ImpliedVolatility
public import MathFinLib.Models.ModelFree.PriceBounds

/-!
# Black–Scholes call prices at large strikes

Two bounds on the Black–Scholes call price `bsCallFormula K r σ S T` in terms of the log-moneyness
`k = log (K / S) − rT` of the strike and the total volatility `v = σ√T`:

`S · η · v · φ(k / ((1 − η) v) + v / 2) ≤ bsCallFormula K r σ S T ≤ S · exp (−(k / v − v / 2)² /
2)`.

The lower bound holds for `k ≥ 0` and every `0 < η < 1`, the upper bound when `v / 2 ≤ k / v`,
that is, when `d₁ = −(k / v − v / 2) ≤ 0`. To leading order both decay like
`exp (−k² / (2 v²))`. That common rate is what the large-strike asymptotics of implied volatility
rest on (`ImpliedVolLargeStrike.lean`).

For the upper bound, drop the strike leg, `bsCallFormula ≤ S · Φ(d₁)`
(`bsCallFormula_le_mul_Phi_bsd1`), and apply the
Chernoff bound `Φ(−x) ≤ exp (−x² / 2)` at `x = −d₁`. The lower bound is the mean value inequality
for `σ ↦ bsCallFormula` on `[(1 − η) σ, σ]`: the price at `(1 − η) σ` is nonnegative, and on that
interval
the vega `S · φ(d₁) · √T` is at least `S · φ(k / ((1 − η) v) + v / 2) · √T`, because `|d₁|` is at
most that argument and `φ` decreases in `|x|`.

## Main results

* `bsCallFormula_le_mul_exp_neg_bsd1_sq`: `bsCallFormula ≤ S · exp (−d₁² / 2)` when `d₁ ≤ 0`.
* `mul_gaussianPDFReal_le_bsCallFormula`: `S · η · v · φ(k / ((1 − η) v) + v / 2) ≤ bsCallFormula`
for `k ≥ 0` and
  `0 < η < 1`.

## References

* [Gulisashvili, *Asymptotic equivalence in Lee's moment formulas for the implied volatility and
  Piterbarg's conjecture*][Gulisashvili2010], Section 2 (the asymptotic formulas for `I(K)` in
  terms of `log (1 / C(K))`, in whose place these two bounds stand)

## Tags

Black–Scholes call price, large strike, deep out-of-the-money option, Gaussian tail bound, vega,
log-moneyness, MSC 91G20, MSC 60E15, JEL G13
-/

@[expose] public section

namespace MathFinLib

open ProbabilityTheory Real Set

/-- **Upper bound out of the money.** If `d₁ ≤ 0` then `bsCallFormula ≤ S · exp (−d₁² / 2)`.
Drop the strike leg and apply the Chernoff bound to `Φ(d₁)`. In log-moneyness coordinates
(`bsd1_eq_neg_sub`, in `ImpliedVolatility.lean`) this reads
`bsCallFormula ≤ S · exp (−(k / v − v / 2)² / 2)` when `v / 2 ≤ k / v`. -/
theorem bsCallFormula_le_mul_exp_neg_bsd1_sq {K r σ S τ : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K)
    (h : bsd1 S K r σ τ ≤ 0) :
    bsCallFormula K r σ S τ ≤ S * Real.exp (-bsd1 S K r σ τ ^ 2 / 2) :=
  calc
    bsCallFormula K r σ S τ ≤ S * Phi (bsd1 S K r σ τ) :=
      bsCallFormula_le_mul_Phi_bsd1 r σ S τ hK
    _ = S * Phi (-(-bsd1 S K r σ τ)) := by rw [neg_neg]
    _ ≤ S * Real.exp (-(-bsd1 S K r σ τ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Phi_neg_le_exp (neg_nonneg.2 h)) hS
    _ = _ := by rw [neg_sq]

/-- **Lower bound at a strike above the forward.** With `k = log (K / S) − rT ≥ 0` and `v = σ√T`,
for every `0 < η < 1`, `S · η · v · φ(k / ((1 − η) v) + v / 2) ≤ bsCallFormula`: the vega on
`[(1 − η) σ, σ]` is at least `S · φ(k / ((1 − η) v) + v / 2) · √T`. -/
theorem mul_gaussianPDFReal_le_bsCallFormula {K r σ S T η : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) (hk : 0 ≤ Real.log (K / S) - r * T) (hη : 0 < η) (hη1 : η < 1) :
    S * (η * (σ * √T)) *
        gaussianPDFReal 0 1 ((Real.log (K / S) - r * T) / ((1 - η) * (σ * √T)) + σ * √T / 2)
      ≤ bsCallFormula K r σ S T := by
  set k := Real.log (K / S) - r * T with hk_def
  set D := k / ((1 - η) * (σ * √T)) + σ * √T / 2 with hD
  have hs : 0 < √T := Real.sqrt_pos.2 hT
  have ha : 0 < (1 - η) * σ := mul_pos (by linarith) hσ
  have hab : (1 - η) * σ ≤ σ := by nlinarith
  have hD0 : 0 ≤ D := by positivity
  -- the vega on the interval is at least `S · φ(D) · √T`
  have hderiv (s : ℝ) (hs' : s ∈ interior (Icc ((1 - η) * σ) σ)) :
      S * gaussianPDFReal 0 1 D * √T ≤ deriv (fun s ↦ bsCallFormula K r s S T) s := by
    rw [interior_Icc] at hs'
    have hs0 : 0 < s := ha.trans hs'.1
    rw [(hasDerivAt_bsCallFormula_sigma (r := r) hK hS hs0 hT).deriv, bsVega]
    have hle : gaussianPDFReal 0 1 D ≤ gaussianPDFReal 0 1 (bsd1 S K r s T) := by
      refine gaussianPDFReal_zero_one_le_of_abs_le ?_
      rw [bsd1_eq_neg_sub S K r hs0.ne' hT, abs_neg, abs_of_nonneg hD0, ← hk_def]
      have h1 : k / (s * √T) ≤ k / ((1 - η) * (σ * √T)) :=
        div_le_div_of_nonneg_left hk (by positivity) (by nlinarith [hs'.1])
      have h2 : s * √T / 2 ≤ σ * √T / 2 := by nlinarith [hs'.2]
      have h3 : 0 ≤ k / (s * √T) := by positivity
      have h4 : 0 ≤ s * √T / 2 := by positivity
      exact abs_le.2 ⟨by linarith, by linarith⟩
    gcongr
  have hcont : ContinuousOn (fun s ↦ bsCallFormula K r s S T) (Icc ((1 - η) * σ) σ) :=
    (bsCallFormula_continuousOn_sigma (r := r) hK hT hS).mono fun s hs' ↦ ha.trans_le hs'.1
  have hdiff : DifferentiableOn ℝ (fun s ↦ bsCallFormula K r s S T) (interior (Icc ((1 - η) * σ) σ))
    := by
    intro s hs'
    rw [interior_Icc] at hs'
    exact (hasDerivAt_bsCallFormula_sigma (r := r) hK hS (ha.trans hs'.1)
      hT).differentiableAt.differentiableWithinAt
  have hmvt := (convex_Icc ((1 - η) * σ) σ).mul_sub_le_image_sub_of_le_deriv hcont hdiff hderiv
    ((1 - η) * σ) (left_mem_Icc.2 hab) σ (right_mem_Icc.2 hab) hab
  have h0 : 0 ≤ bsCallFormula K r ((1 - η) * σ) S T := bsCallFormula_nonneg_of_pos hS hK ha hT
  calc S * (η * (σ * √T)) * gaussianPDFReal 0 1 D
      = S * gaussianPDFReal 0 1 D * √T * (σ - (1 - η) * σ) := by ring
    _ ≤ bsCallFormula K r σ S T - bsCallFormula K r ((1 - η) * σ) S T := hmvt
    _ ≤ bsCallFormula K r σ S T := by linarith

end MathFinLib
