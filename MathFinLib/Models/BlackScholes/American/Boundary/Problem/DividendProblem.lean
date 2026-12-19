/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Boundary.Problem.ContinuousBoundaryProblem

/-!
# The classical put contract and its zero-dividend case

`DividendPutSolution k h p b` is `ContinuousBoundaryPutSolution k h p b` together with
smoothness of the boundary at positive times: the classical solution contract for the
proposed theorem. No boundary monotonicity, curvature, zero-count invariant, or comparison
principle is assumed. Existence remains an obligation; stochastic identification from this
contract is proved in `Stopping/UsualFiltration/ClassicalSupermartingale` and
`Stopping/UsualFiltration/UsualBrownianValue`.

The CCJZ zero-dividend contract `NormalizedPutSolution k p b` is by definition the case
`h = 0`, so every result proved for `DividendPutSolution` applies to it as stated; the weak
curvature of the zero-dividend case (`q = 0`, the known case of the published result) is the
case `h = 0` of `dividend_curvature_claim`, and Liu's range `q + σ²/2 ≤ r` lies inside the
admissible regime `0 ≤ q ≤ r`.

## Main definitions

* `DividendPutSolution`: `ContinuousBoundaryPutSolution k h p b` with the boundary `b` smooth on
  `(0, ∞)`.
* `NormalizedPutSolution`: the zero-dividend contract, `DividendPutSolution k 0 p b`.
* `NormalizedCurvatureClaim`: the proposition that every `NormalizedPutSolution` has
  `0 < deriv (deriv b) t` for `t > 0`. Stated as a definition, not proved here.
* `NormalizedExistenceClaim`: the proposition that a `NormalizedPutSolution` exists for every
  `k > 0`. Stated as a definition, not proved here.
* `DividendCurvatureClaim`: the proposition that every `DividendPutSolution` has
  `0 ≤ deriv (deriv b) t` for `t > 0`.

## Main results

* `normalized_dividend_regime`: for `0 < r`, `0 ≤ q ≤ r` and `0 < σ`, the normalized rates satisfy
  `0 < k(r)` and `0 ≤ k(q) ≤ k(r)`.
* `boundary_hasDerivAt`, `boundary_hasDerivAt_deriv`: for a `DividendPutSolution` and `t > 0`, the
  boundary and its derivative are differentiable at `t`.
* `stock_curvature_of_log_curvature`: a reduction only: strictly positive log curvature of the
  boundary at the normalized time of `T` gives strictly positive curvature of the stock
  boundary at `T` (for `0 < E`, `0 < σ`, `T < expiry`).

## References

* [Friedman, *Parabolic variational inequalities in one space dimension and smoothness of the
  free boundary*][Friedman1975]: smoothness of the free boundary of a one-dimensional parabolic
  variational inequality, the kind of regularity this contract assumes

## Tags

dividend-paying put, classical solution, zero-dividend case, boundary curvature claim,
Liu range, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Boundary

open Set
open scoped ContDiff

/-- **The admissible dividend regime, normalized.** For `0 ≤ q ≤ r` and `σ > 0` the normalized
rates satisfy `0 < k(r)`, `0 ≤ k(q) ≤ k(r)` (`normalizedRate x σ = 2x/σ²`). -/
theorem normalized_dividend_regime {r q σ : ℝ}
    (hr : 0 < r) (hq : 0 ≤ q) (hqr : q ≤ r) (hσ : 0 < σ) :
    0 < normalizedRate r σ ∧ 0 ≤ normalizedRate q σ ∧
      normalizedRate q σ ≤ normalizedRate r σ := by
  refine ⟨normalizedRate_pos hr hσ, ?_, ?_⟩
  · unfold normalizedRate
    positivity
  · unfold normalizedRate
    gcongr

/-- Classical normalized put solution in the regime `0 ≤ h ≤ k`, `0 < k`: the
continuous-boundary contract with a boundary smooth at positive times.
Pairs are `(log spot, time remaining)`. Boundary derivatives are one-sided. -/
structure DividendPutSolution (k h : ℝ) (p : ℝ → ℝ → ℝ) (b : ℝ → ℝ) : Prop
    extends ContinuousBoundaryPutSolution k h p b where
  boundary_smooth : ContDiffOn ℝ ∞ b (Ioi 0)

instance {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ} :
    Coe (DividendPutSolution k h p b) (ContinuousBoundaryPutSolution k h p b) :=
  ⟨DividendPutSolution.toContinuousBoundaryPutSolution⟩

/-- The CCJZ (2008), (1.1) zero-dividend contract, with the stopping-region extension and
initial payoff on all log prices: the case `h = 0` of `DividendPutSolution`. The smoothness
requirements describe the intended classical solution class. The canonical stopping price is proved
to satisfy the `ContinuousBoundaryPutSolution` part
(`canonicalPrice_continuousBoundaryPutSolution`); smoothness of its boundary (`boundary_smooth`)
is the remaining separate obligation. -/
abbrev NormalizedPutSolution (k : ℝ) (p : ℝ → ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  DividendPutSolution k 0 p b

namespace DividendPutSolution

variable {k h : ℝ} {p : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

/-- Regularity supplies actual derivatives, avoiding Lean's default derivative
value for a nondifferentiable function. -/
theorem boundary_hasDerivAt (hp : DividendPutSolution k h p b) {t : ℝ} (ht : 0 < t) :
    HasDerivAt b (deriv b t) t :=
  ((hp.boundary_smooth.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt
    (by simp)).hasDerivAt

theorem boundary_hasDerivAt_deriv (hp : DividendPutSolution k h p b)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (deriv b) (deriv (deriv b) t) t := by
  have hs : ContDiffOn ℝ ∞ (deriv b) (Ioi 0) :=
    hp.boundary_smooth.deriv_of_isOpen isOpen_Ioi (by simp)
  exact ((hs.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt

/-- The remaining analytic curvature input suffices for the stock boundary.
This is a reduction lemma, not a proof of that input. -/
theorem stock_curvature_of_log_curvature (hp : DividendPutSolution k h p b)
    {E σ expiry T : ℝ} (hE : 0 < E) (hσ : 0 < σ) (hT : T < expiry)
    (hcurvature : 0 < deriv (deriv b) (normalizedTime σ expiry T)) :
    0 < deriv (deriv (stockBoundary E σ expiry b)) T :=
  deriv2_stockBoundary_pos hE hσ hT (fun _ ht => hp.boundary_hasDerivAt ht)
    (hp.boundary_hasDerivAt_deriv (normalizedTime_pos hσ hT)) hcurvature

end DividendPutSolution

/-- OPEN analytic goal (CCJZ's strict log curvature), deliberately a proposition
definition and not a theorem. Existence and stochastic identification must additionally
be proved. -/
def NormalizedCurvatureClaim : Prop :=
  ∀ (k : ℝ) (p : ℝ → ℝ → ℝ) (b : ℝ → ℝ),
    NormalizedPutSolution k p b → ∀ t, 0 < t → 0 < deriv (deriv b) t

/-- OPEN non-vacuity obligation, separate from the conditional curvature claim. -/
def NormalizedExistenceClaim : Prop :=
  ∀ k : ℝ, 0 < k → ∃ p b, NormalizedPutSolution k p b

/-- Classical-solution target, proved in `ComparisonConclusion.lean`.
This definition alone is not a proof or an identification with a stopping value. -/
def DividendCurvatureClaim : Prop :=
  ∀ (k h : ℝ) (p : ℝ → ℝ → ℝ) (b : ℝ → ℝ),
    DividendPutSolution k h p b → ∀ t, 0 < t → 0 ≤ deriv (deriv b) t

end MathFinLib.BlackScholes.AmericanPut.Boundary
