/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Init
public import MathFin.Choice.Portfolio.Markowitz
public import MathFin.Choice.Portfolio.MarkowitzNAsset
public import MathFin.Choice.Portfolio.CAPM
public import MathFin.Choice.Portfolio.RegressionBeta

/-!
# The minimum-variance futures hedge ratio

A spot exposure `ΔS` hedged with a futures position `h · ΔF` has the hedged variance
`Var(ΔS − h·ΔF) = Var ΔS − 2h·Cov + h²·Var ΔF`, a quadratic in the hedge ratio. This file
proves the minimiser in both of the library's shapes. In the quadratic-form shape, the hedged
position is the two-asset portfolio of the weights `(1, −h)` under `covTwo`, with variance
`w ⬝ᵥ (covTwo *ᵥ w)` (`dotProduct_mulVec_covTwo_hedged`); the minimising weight is
`h* = ρ·σ₁/σ₂` (`dotProduct_mulVec_covTwo_hedge_min`), the minimised variance is `σ₁²·(1 − ρ²)`
(`dotProduct_mulVec_covTwo_hedge_min_eq`), and `h*` is the beta of `ΔS` against `ΔF`
(`hedgeWeight_eq_beta`). In the probability shape, the same quadratic is
the variance of the random variable `Y − h·X` (`variance_hedged`); the minimiser is the
regression slope `beta cov[Y, X] Var[X]` (`variance_hedged_min_eq_beta`), and the least variance
is `Var Y − Cov² / Var X` (`variance_hedged_min_eq`) — the minimum-variance hedge ratio is the
least-squares slope, and diversifying away what the hedge leaves costs exactly the uncorrelated
residual.

## Main definitions

* none.

## Main results

* `dotProduct_mulVec_covTwo_hedged`: the hedged position's variance as a quadratic in the hedge
  ratio, in the `w ⬝ᵥ (covTwo *ᵥ w)` form.
* `dotProduct_mulVec_covTwo_hedge_min`, `dotProduct_mulVec_covTwo_hedge_min_eq`: the weight
  `(1, −ρ·σ₁/σ₂)` minimises the hedged position's variance, at `σ₁²·(1 − ρ²)`.
* `hedgeWeight_eq_beta`, `isMinOn_dotProduct_mulVec_covTwo_beta`: the minimising weight is
  `beta (ρ·σ₁·σ₂) (σ₂²)`, the minimiser of the hedged variance over all hedge ratios.
* `variance_hedged`, `variance_hedged_min_eq_beta`, `variance_hedged_min_eq`: the same
  minimisation for the variance of `Y − h·X`; the minimiser is the regression slope
  `beta cov[Y, X; P] Var[X; P]` and the minimum is `Var[Y] − Cov²/Var[X]`.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 3 (the optimal hedge ratio
  and the number of contracts; the deck carries the equation numbers only, and the ratio is
  derived here rather than transcribed)

## Tags

hedge ratio, minimum variance, futures, cross hedge, beta, least squares, portfolio variance,
MSC 91G10, MSC 91G20, JEL G11, JEL G13
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Finset Matrix

/-! ### The quadratic-form shape (`w ⬝ᵥ (covTwo *ᵥ w)`) -/

/-- The hedged position `(1, −h)` under the two-asset covariance kernel: its variance
`w ⬝ᵥ (Σ *ᵥ w)` is a quadratic in the hedge ratio `h`. -/
theorem dotProduct_mulVec_covTwo_hedged (σ₁ σ₂ ρ h : ℝ) :
    ![1, -h] ⬝ᵥ ((covTwo σ₁ σ₂ ρ) *ᵥ ![1, -h])
      = σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ * h + σ₂ ^ 2 * h ^ 2 := by
  simp [dotProduct, mulVec, covTwo, Fin.sum_univ_two]
  ring

/-- The minimised hedged variance: `σ₁²·(1 − ρ²)` -- the part of the spot variance that no
futures hedge removes. -/
theorem dotProduct_mulVec_covTwo_hedge_min_eq (σ₁ σ₂ ρ : ℝ) (hσ₂ : σ₂ ≠ 0) :
    ![1, -(ρ * σ₁ / σ₂)] ⬝ᵥ ((covTwo σ₁ σ₂ ρ) *ᵥ ![1, -(ρ * σ₁ / σ₂)])
      = σ₁ ^ 2 * (1 - ρ ^ 2) := by
  rw [dotProduct_mulVec_covTwo_hedged]
  field_simp
  ring

/-- **The minimum-variance hedge weight**: the second asset's weight `-h*` with
`h* = ρ·σ₁/σ₂` minimises the hedged position's variance `w ⬝ᵥ (Σ *ᵥ w)` over all hedge ratios `h` --
the bridge form "the weight `h` minimising the variance `w ⬝ᵥ (Σ *ᵥ w)` of the hedged position is
Cov/Var", with Cov `= ρ·σ₁·σ₂` and Var `= σ₂²`. -/
theorem dotProduct_mulVec_covTwo_hedge_min {σ₁ σ₂ ρ h : ℝ} :
    ![1, -(ρ * σ₁ / σ₂)] ⬝ᵥ ((covTwo σ₁ σ₂ ρ) *ᵥ ![1, -(ρ * σ₁ / σ₂)])
      ≤ ![1, -h] ⬝ᵥ ((covTwo σ₁ σ₂ ρ) *ᵥ ![1, -h]) := by
  by_cases hσ₂ : σ₂ = 0
  · subst hσ₂
    rw [dotProduct_mulVec_covTwo_hedged, dotProduct_mulVec_covTwo_hedged]
    simp
  rw [dotProduct_mulVec_covTwo_hedge_min_eq σ₁ σ₂ ρ (by exact hσ₂), dotProduct_mulVec_covTwo_hedged]
  have hexp : (σ₂ * h - ρ * σ₁) ^ 2
      = σ₂ ^ 2 * h ^ 2 - 2 * ρ * σ₁ * σ₂ * h + σ₁ ^ 2 * ρ ^ 2 := by ring
  have hsq : (0 : ℝ) ≤ (σ₂ * h - ρ * σ₁) ^ 2 := sq_nonneg _
  change σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ * h + σ₂ ^ 2 * h ^ 2 ≥ σ₁ ^ 2 * (1 - ρ ^ 2)
  linarith [hexp, hsq]

/-- The minimum-variance hedge weight is the beta of the spot change against the futures
change. -/
theorem hedgeWeight_eq_beta (σ₁ σ₂ ρ : ℝ) :
    ρ * σ₁ / σ₂ = beta (ρ * σ₁ * σ₂) (σ₂ ^ 2) := by
  unfold beta
  by_cases hσ₂ : σ₂ = 0
  · simp [hσ₂]
  · field_simp

/-- **The beta is the minimum-variance hedge ratio**: over all hedge ratios `h`, the variance
`w ⬝ᵥ (Σ *ᵥ w)` of the hedged position `w = (1, −h)` under the two-asset covariance `Σ` is least
at `h = beta (ρ·σ₁·σ₂) (σ₂²)`, the covariance of the two changes over the hedge's variance. -/
theorem isMinOn_dotProduct_mulVec_covTwo_beta (σ₁ σ₂ ρ : ℝ) :
    IsMinOn (fun h ↦ ![1, -h] ⬝ᵥ (covTwo σ₁ σ₂ ρ *ᵥ ![1, -h])) Set.univ
      (beta (ρ * σ₁ * σ₂) (σ₂ ^ 2)) :=
  isMinOn_iff.2 fun _ _ ↦ by
    rw [← hedgeWeight_eq_beta]
    exact dotProduct_mulVec_covTwo_hedge_min

/-! ### The probability shape (`Var` of the hedged random variable) -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Y X : Ω → ℝ}

/-- The hedged position's variance as a quadratic in the hedge ratio: `Var[Y − h·X] =
Var Y − 2h·Cov + h²·Var X`. -/
theorem variance_hedged (hY : MemLp Y 2 P) (hX : MemLp X 2 P) (h : ℝ) :
    Var[fun ω ↦ Y ω - h * X ω; P]
      = Var[Y; P] - 2 * h * cov[Y, X; P] + h * h * Var[X; P] := by
  change Var[(Y : Ω → ℝ) - fun x : Ω ↦ h * X x; P] = _
  rw [variance_sub hY (hX.const_mul h),
    show ((fun x : Ω ↦ h * X x) = h • X) from rfl,
    covariance_smul_right h, variance_smul h X P]
  ring

/-- **The minimum-variance hedge ratio is the regression slope**: the variance of the hedged
position `Y − h·X` is least at the hedge ratio `h = beta cov[Y, X] Var X = Cov/Var X`, the
CAPM beta of the exposure against the hedge instrument. -/
theorem variance_hedged_min_eq_beta (hY : MemLp Y 2 P) (hX : MemLp X 2 P)
    (hvar : Var[X; P] ≠ 0) (h : ℝ) :
    Var[fun ω ↦ Y ω - beta cov[Y, X; P] Var[X; P] * X ω; P]
      ≤ Var[fun ω ↦ Y ω - h * X ω; P] := by
  rw [variance_hedged hY hX (beta cov[Y, X; P] Var[X; P]), variance_hedged hY hX h]
  have hβ : beta cov[Y, X; P] Var[X; P] = cov[Y, X; P] / Var[X; P] := rfl
  rw [hβ]
  have hV : (0 : ℝ) < Var[X; P] :=
    lt_of_le_of_ne (variance_nonneg X P) (Ne.symm hvar)
  refine le_trans (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg (cov[Y, X; P] - h * Var[X; P])) (le_of_lt hV))) ?_
  field_simp
  exact le_of_eq (by ring : (Var[Y; P] * Var[X; P] - 2 * cov[Y, X; P] ^ 2
      + cov[Y, X; P] ^ 2 + (cov[Y, X; P] - Var[X; P] * h) ^ 2)
    = (Var[X; P] * (Var[Y; P] - 2 * cov[Y, X; P] * h + Var[X; P] * h ^ 2)))

/-- The minimised hedged variance: `Var Y − Cov²/Var X` — the variance of the regression
residual, which is what the hedge leaves. -/
theorem variance_hedged_min_eq (hY : MemLp Y 2 P) (hX : MemLp X 2 P) (hvar : Var[X; P] ≠ 0) :
    Var[fun ω ↦ Y ω - beta cov[Y, X; P] Var[X; P] * X ω; P]
      = Var[Y; P] - cov[Y, X; P] ^ 2 / Var[X; P] := by
  rw [variance_hedged hY hX (beta cov[Y, X; P] Var[X; P])]
  unfold beta
  field_simp
  ring

end MathFin
