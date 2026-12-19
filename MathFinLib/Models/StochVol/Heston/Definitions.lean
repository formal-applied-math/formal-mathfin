/-
Copyright (c) 2026 Granville Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Granville Gu
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Parameters of the Heston stochastic volatility model

The variance and log-price processes share the same mean reversion, volatility,
correlation and carry parameters with their affine Riccati equations.

## Main definitions

* `Parameters` records the six model coefficients.
* `rhsD` is the characteristic-frequency Riccati vector field.

## References

* [S. Heston, *A closed-form solution for options with stochastic volatility*][Heston1993]

## Tags

Heston model, stochastic volatility, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Heston

/-- Quadratic vector field for the variance coefficient at characteristic frequency. -/
def rhsD (b s h z : Complex) : Complex := s / 2 * z ^ 2 - b * z - h / 2

/-- Actual model coefficients, not a record of assumed conclusions. -/
structure Parameters where
  /-- Mean reversion speed of the variance. -/
  kappa : Real
  /-- Long-run variance level. -/
  theta : Real
  /-- Volatility coefficient of the variance process. -/
  xi : Real
  /-- Correlation between the log-spot and variance drivers. -/
  rho : Real
  /-- Risk-free rate. -/
  r : Real
  /-- Continuous dividend yield. -/
  q : Real

/-- Mean-reversion term shifted by the correlation at the characteristic frequency. -/
def modelB (p : Parameters) (u : Real) : Complex :=
  (p.kappa : Complex) - (p.rho : Complex) * (p.xi : Complex) * Complex.I * (u : Complex)

/-- Frequency polynomial appearing in the constant Riccati forcing term. -/
def modelH (u : Real) : Complex := (u : Complex) ^ 2 + Complex.I * (u : Complex)

/-- Square of the volatility of volatility as a complex coefficient. -/
def modelS (p : Parameters) : Complex := (p.xi : Complex) ^ 2

/-- Constant variance drift, equal to the mean reversion speed times the long-run level. -/
def modelA (p : Parameters) : Complex := (p.kappa : Complex) * (p.theta : Complex)

end MathFinLib.Heston
