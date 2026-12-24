/-
Copyright (c) 2026 Alfredo Garcia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfredo Garcia, Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Analysis.ExponentialDiscount
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The CIR loadings solve their term-structure equations

The Cox–Ingersoll–Ross bond price has the affine form `P(0, T) = exp(A(T) − B(T) · r₀)`, so the
`A` here is the logarithm of the multiplicative factor that `vasicekBondA` and Brigo–Mercurio call
`A`. With `γ = √(κ² + 2σ²)` and `D(T) = (γ + κ)(e^{γT} − 1) + 2γ`, the closed form
`B(T) = 2(e^{γT} − 1) / D(T)` solves `B' = 1 − κB − ½σ²B²` with `B(0) = 0`.

After differentiating the quotient, the equation is the identity
`D² − 2κ(e^{γT} − 1) D − 2σ²(e^{γT} − 1)² = 4γ² e^{γT}`, which holds because
`γ² = κ² + 2σ²`. The hypothesis `κ² + 2σ² > 0` is the weakest that keeps `γ > 0`; at
`κ = σ = 0` the denominator is identically zero. Since `|κ| ≤ γ`, `D(T) > 0` for every
real `T`, so no `T ≥ 0` hypothesis is needed.

The level loading `A(T) = (2κθ/σ²) · log(2γ e^{(κ+γ)T/2} / D(T))` solves `A' = −κθB` with
`A(0) = 0`, for `σ ≠ 0`. Its equation reduces to
`(κ + γ) D / 2 − (γ + κ) γ e^{γT} = −σ² (e^{γT} − 1)`, again because `γ² = κ² + 2σ²`.

The equations alone do not identify the formula with `𝔼[exp(−∫₀ᵀ r_s ds)]` for a CIR
short rate. That is the Feynman–Kac formula for the CIR process, `cirBondPrice_eq` of
`Models/Rates/CIRBondPrice.lean`; it uses that `B(T) ≥ 0` for `T ≥ 0` (`cirBondB_nonneg`), so the
formula is bounded for nonnegative rates. For the curve
`cirBondFormula κ θ σ r₀ T = exp(A(T) − B(T) r₀)`, the two equations give the forward curve
`f(0, T) = −∂_T log P(0, T) = κθ B(T) + (1 − κB(T) − ½σ²B(T)²) r₀`
(`hasDerivAt_neg_log_cirBondFormula`), by the negative log-derivative of a discount factor
(`rate_eq_neg_log_deriv`).

## Main definitions

* `cirGamma`: `γ = √(κ² + 2σ²)`.
* `cirDenom`: `D(T) = (γ + κ)(e^{γT} − 1) + 2γ`.
* `cirBondB`: the CIR rate loading `B(T) = 2(e^{γT} − 1) / D(T)`.
* `cirBondA`: the CIR level loading in log form,
  `A(T) = (2κθ/σ²) · log(2γ e^{(κ+γ)T/2} / D(T))`.
* `cirBondFormula`: the affine form `exp(A(T) − B(T) r₀)` of the CIR bond price.

## Main results

* `cirBondB_zero`: `B(0) = 0`.
* `cirBondB_nonneg`: `B(T) ≥ 0` for `T ≥ 0`.
* `hasDerivAt_cirBondB`: `B' = 1 − κB − ½σ²B²` at every `T`, for `κ² + 2σ² > 0`.
* `cirBondA_zero`: `A(0) = 0`.
* `hasDerivAt_cirBondA`: `A' = −κθB` at every `T`, for `σ ≠ 0`.
* `hasDerivAt_cirBond_riccati`: the two together, the Riccati system.
* `hasDerivAt_neg_log_cirBondFormula`: the CIR forward curve, for `σ ≠ 0`.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models --- Theory and Practice*][BrigoMercurio2006],
  §3.2.3
* [J. C. Cox, J. E. Ingersoll and S. A. Ross, *A theory of the term structure of interest
  rates*][CoxIngersollRoss1985]

## Tags

Cox–Ingersoll–Ross, CIR model, Riccati equation, affine bond price, square-root diffusion,
short rate, MSC 91G30, MSC 60J60, JEL E43
-/

@[expose] public section

namespace MathFinLib

/-- `γ = √(κ² + 2σ²)`. -/
noncomputable def cirGamma (κ σ : ℝ) : ℝ := Real.sqrt (κ ^ 2 + 2 * σ ^ 2)

lemma cirGamma_sq (κ σ : ℝ) : cirGamma κ σ ^ 2 = κ ^ 2 + 2 * σ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma cirGamma_pos {κ σ : ℝ} (h : 0 < κ ^ 2 + 2 * σ ^ 2) : 0 < cirGamma κ σ :=
  Real.sqrt_pos.mpr h

/-- `D(T) = (γ + κ)(e^{γT} − 1) + 2γ`. -/
noncomputable def cirDenom (κ σ T : ℝ) : ℝ :=
  (cirGamma κ σ + κ) * (Real.exp (cirGamma κ σ * T) - 1) + 2 * cirGamma κ σ

/-- The CIR rate loading `B(T) = 2(e^{γT} − 1) / D(T)`. -/
noncomputable def cirBondB (κ σ T : ℝ) : ℝ :=
  2 * (Real.exp (cirGamma κ σ * T) - 1) / cirDenom κ σ T

/-- `D(T) > 0` at every `T`, since `|κ| ≤ γ`. -/
lemma cirDenom_pos {κ σ : ℝ} (h : 0 < κ ^ 2 + 2 * σ ^ 2) (T : ℝ) : 0 < cirDenom κ σ T := by
  have hγ := cirGamma_pos h
  have hκ : |κ| ≤ cirGamma κ σ := Real.abs_le_sqrt (by nlinarith [sq_nonneg σ])
  have hE := Real.exp_pos (cirGamma κ σ * T)
  unfold cirDenom
  nlinarith [le_abs_self κ, neg_abs_le κ,
    mul_nonneg (by linarith [neg_abs_le κ] : 0 ≤ cirGamma κ σ + κ) hE.le]

private lemma hasDerivAt_exp_cirGamma (κ σ T : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (cirGamma κ σ * t))
      (Real.exp (cirGamma κ σ * T) * cirGamma κ σ) T := by
  simpa using ((hasDerivAt_id T).const_mul (cirGamma κ σ)).exp

/-- `D'(T) = (γ + κ) γ e^{γT}`. -/
lemma hasDerivAt_cirDenom (κ σ T : ℝ) :
    HasDerivAt (cirDenom κ σ)
      ((cirGamma κ σ + κ) * (Real.exp (cirGamma κ σ * T) * cirGamma κ σ)) T :=
  (((hasDerivAt_exp_cirGamma κ σ T).sub_const 1).const_mul (cirGamma κ σ + κ)).add_const
    (2 * cirGamma κ σ)

lemma cirBondB_zero (κ σ : ℝ) : cirBondB κ σ 0 = 0 := by
  simp [cirBondB]

/-- `B(T) ≥ 0` for `T ≥ 0`: the bond price falls when the short rate rises. No condition on `κ` or
`σ` is needed. -/
lemma cirBondB_nonneg (κ σ : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ cirBondB κ σ T := by
  have hγ : 0 ≤ cirGamma κ σ := Real.sqrt_nonneg _
  have hκ : -cirGamma κ σ ≤ κ :=
    (abs_le.1 (Real.abs_le_sqrt (by nlinarith [sq_nonneg σ]) : |κ| ≤ cirGamma κ σ)).1
  have hE : 0 ≤ Real.exp (cirGamma κ σ * T) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hγ hT)]
  exact div_nonneg (by linarith)
    (add_nonneg (mul_nonneg (by linarith) hE) (by linarith))

/-- **The CIR rate loading solves the Riccati equation** `B' = 1 − κB − ½σ²B²`. The proof
reduces it to `D² − 2κ(e^{γT} − 1) D − 2σ²(e^{γT} − 1)² = 4γ² e^{γT}`, using `γ² = κ² + 2σ²`. -/
theorem hasDerivAt_cirBondB {κ σ : ℝ} (h : 0 < κ ^ 2 + 2 * σ ^ 2) (T : ℝ) :
    HasDerivAt (cirBondB κ σ)
      (1 - κ * cirBondB κ σ T - σ ^ 2 / 2 * cirBondB κ σ T ^ 2) T := by
  have hγ := cirGamma_sq κ σ
  have hD := (cirDenom_pos h T).ne'
  have hB : HasDerivAt (cirBondB κ σ) _ T :=
    (((hasDerivAt_exp_cirGamma κ σ T).sub_const 1).const_mul 2).div
      (hasDerivAt_cirDenom κ σ T) hD
  refine hB.congr_deriv ?_
  simp only [cirBondB, cirDenom] at hD ⊢
  field_simp
  linear_combination -(Real.exp (cirGamma κ σ * T) - 1) ^ 2 * hγ

/-- The CIR level loading in log form, `A(T) = (2κθ/σ²) · log(2γ e^{(κ+γ)T/2} / D(T))`: the
constant term of the exponent in `P = exp(A − B · r₀)`, so `A(0) = 0`. -/
noncomputable def cirBondA (κ θ σ T : ℝ) : ℝ :=
  2 * κ * θ / σ ^ 2 *
    Real.log (2 * cirGamma κ σ * Real.exp ((κ + cirGamma κ σ) * T / 2) / cirDenom κ σ T)

lemma cirBondA_zero (κ θ σ : ℝ) : cirBondA κ θ σ 0 = 0 := by
  by_cases hγ : cirGamma κ σ = 0 <;> simp [cirBondA, cirDenom, hγ]

/-- **The CIR level loading solves `A' = −κθB`.** The proof reduces it to
`(κ + γ) D / 2 − (γ + κ) γ e^{γT} = −σ² (e^{γT} − 1)`, using `γ² = κ² + 2σ²`. -/
theorem hasDerivAt_cirBondA (κ θ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (T : ℝ) :
    HasDerivAt (cirBondA κ θ σ) (-(κ * θ) * cirBondB κ σ T) T := by
  have h : 0 < κ ^ 2 + 2 * σ ^ 2 := by positivity
  have hγ := cirGamma_sq κ σ
  have hγpos := cirGamma_pos h
  have hD := cirDenom_pos h T
  have hF : HasDerivAt (fun t ↦ 2 * cirGamma κ σ * Real.exp ((κ + cirGamma κ σ) * t / 2))
      (2 * cirGamma κ σ *
          (Real.exp ((κ + cirGamma κ σ) * T / 2) * ((κ + cirGamma κ σ) / 2))) T := by
    simpa using (((hasDerivAt_id T).const_mul (κ + cirGamma κ σ)).div_const 2).exp.const_mul
      (2 * cirGamma κ σ)
  have hg := hF.div (hasDerivAt_cirDenom κ σ T) hD.ne'
  have hA : HasDerivAt (cirBondA κ θ σ) _ T :=
    (hg.log (div_pos (by positivity) hD).ne').const_mul (2 * κ * θ / σ ^ 2)
  refine hA.congr_deriv ?_
  have hF0 := (Real.exp_pos ((κ + cirGamma κ σ) * T / 2)).ne'
  simp only [Pi.div_apply, cirBondB]
  unfold cirDenom at *
  field_simp
  linear_combination κ * θ * (1 - Real.exp (cirGamma κ σ * T)) * hγ

/-- **The CIR loadings solve the Riccati system** `B' = 1 − κB − ½σ²B²`, `A' = −κθB` (for
`σ ≠ 0`), the system an affine bond price `exp(A − B r)` must satisfy
(`affineBondPrice_solves_pde`). -/
theorem hasDerivAt_cirBond_riccati (κ θ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (T : ℝ) :
    HasDerivAt (cirBondB κ σ) (1 - κ * cirBondB κ σ T - σ ^ 2 / 2 * cirBondB κ σ T ^ 2) T ∧
      HasDerivAt (cirBondA κ θ σ) (-(κ * θ) * cirBondB κ σ T) T :=
  ⟨hasDerivAt_cirBondB (by positivity) T, hasDerivAt_cirBondA κ θ hσ T⟩

/-- The affine form of the CIR bond price at the short rate `r₀`: `P(0, T) = exp(A(T) − B(T) r₀)`
with the loadings `cirBondA`, `cirBondB`. For `κ, θ, r₀ ≥ 0` and `σ ≠ 0` it is the expectation
`𝔼[exp(−∫₀ᵀ r_s ds)]` of the CIR process (`cirBondPrice_eq`). At `σ = 0` the division by `σ²` makes
`A = 0`, and the formula is not the bond price in general (`cirBondFormula_junk_at_zero_vol`). -/
noncomputable def cirBondFormula (κ θ σ r₀ T : ℝ) : ℝ :=
  Real.exp (cirBondA κ θ σ T - cirBondB κ σ T * r₀)

/-- **The formula is junk at `σ = 0`.** From `r₀ = 0` it gives `1` for every maturity, since `A` has
`σ²` in the denominator. For `κ, θ > 0` the rate `θ(1 − e^{−κt})` is positive at every `t > 0`, and
the bond is worth less than `1`. -/
lemma cirBondFormula_junk_at_zero_vol (κ θ T : ℝ) : cirBondFormula κ θ 0 0 T = 1 := by
  simp [cirBondFormula, cirBondA]

/-- **The CIR forward curve.** For `σ ≠ 0`, the instantaneous forward rate
`f(0, T) = −∂_T log P(0, T)` of the affine bond price `cirBondFormula` is
`κθ B(T) + (1 − κB(T) − ½σ²B(T)²) r₀`: the two Riccati equations, `A' = −κθB` and
`B' = 1 − κB − ½σ²B²`, assembled by `rate_eq_neg_log_deriv`. -/
theorem hasDerivAt_neg_log_cirBondFormula (κ θ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (r₀ T : ℝ) :
    HasDerivAt (fun s ↦ -Real.log (cirBondFormula κ θ σ r₀ s))
      (κ * θ * cirBondB κ σ T
        + (1 - κ * cirBondB κ σ T - σ ^ 2 / 2 * cirBondB κ σ T ^ 2) * r₀) T := by
  obtain ⟨hB, hA⟩ := hasDerivAt_cirBond_riccati κ θ hσ T
  have hH := (hB.mul_const r₀).sub hA
  have hfun : (fun s ↦ -Real.log (cirBondFormula κ θ σ r₀ s))
      = fun s ↦ -Real.log (Real.exp (-(cirBondB κ σ s * r₀ - cirBondA κ θ σ s))) := by
    funext s
    rw [cirBondFormula, neg_sub]
  rw [hfun]
  exact (rate_eq_neg_log_deriv hH).congr_deriv (by ring)

end MathFinLib
