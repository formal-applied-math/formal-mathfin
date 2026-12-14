/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# The perpetual American put

Issue #26, frontier node `thm:perpetual-american`. The perpetual American put in the
Black–Scholes model (McKean 1965; Merton 1973) with strike `K`, rate `r > 0`, no dividend and
volatility `σ`, has with `γ = 2r/σ²` and `x* = Kγ/(1+γ)` the value
`K - S` for `S ≤ x*` and `(K - x*) (S/x*)^(-γ)` for `S > x*`.

The perpetual value is taken as the limit of the library's horizon-bounded value
`brownianAmericanPut` as `T → ∞` (nondecreasing in `T` and bounded by `K`).

Narrowing: dividend `q = 0` and `r > 0` only; the exercise boundary `x*` is not asserted
separately (it is where the two branches meet); the supremum over a.s. finite stopping times is
not stated, only the limit of horizon-bounded values.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

/-- **The perpetual American put closed form**: the horizon-bounded value converges, as the
horizon grows, to `K - S` below `x* = Kγ/(1+γ)` and to `(K - x*)(S/x*)^(-γ)` above it, with
`γ = 2r/σ²`. -/
theorem MathFinFrontier.perpetualAmericanPut {K r σ S : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hσ : 0 < σ) (hS : 0 < S) :
    Tendsto (fun T : ℝ≥0 ↦ MathFin.BlackScholes.AmericanPut.Stopping.brownianAmericanPut
        K r 0 σ S T) atTop
      (𝓝 (if S ≤ K * (2 * r / σ ^ 2) / (1 + 2 * r / σ ^ 2) then K - S
        else (K - K * (2 * r / σ ^ 2) / (1 + 2 * r / σ ^ 2)) *
          (S / (K * (2 * r / σ ^ 2) / (1 + 2 * r / σ ^ 2))) ^ (-(2 * r / σ ^ 2)))) := by
  sorry

/-- Vacuity probe: the hypotheses hold together. -/
theorem MathFinFrontier.perpetualAmericanPut_hypotheses :
    ∃ K r σ S : ℝ, 0 < K ∧ 0 < r ∧ 0 < σ ∧ 0 < S :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
