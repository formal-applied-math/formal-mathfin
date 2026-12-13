/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# The perpetual American put (library issue #26)

Frontier node `thm:perpetual-american`. The issue asks for the closed form of the perpetual
American put in the Black–Scholes model and its constant exercise boundary.

The library's American value is over stopping rules bounded by a horizon `T`
(`brownianAmericanPut`, the constructed Brownian model on its natural filtration). The perpetual
value is the supremum over all horizons, which is the limit of the family in `T`. The statement
reads it that way, so it consumes the library's value and introduces no new definition.

With `γ = 2r/σ²` and `x* = Kγ/(1+γ)` the closed form is `K − S` for `S ≤ x*` and
`(K − x*)·(S/x*)^(−γ)` for `S ≥ x*`.

## Faithfulness
* `r > 0`, `q = 0` (no dividends), `σ, K, S > 0`: the classical case (Peskir–Shiryaev, Ch. VII;
  Shreve II, §8.3). For `r = 0` the value is `K`, a different formula.
* The conclusion is the convergence of the finite-horizon values to the closed form as `T → ∞`.
  It narrows the issue: the exercise boundary `x*` is not asserted as a separate optimality
  statement; it is only the point where the two branches meet. The value over a.s. finite rules
  is not stated.
* The model is the constructed Brownian model on its raw natural filtration.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace MathFinFrontier

open MathFin.BlackScholes.AmericanPut.Stopping in
/-- **The perpetual American put.** For `r, σ, K, S > 0`, with `γ = 2r/σ²` and
`x* = Kγ/(1+γ)`, the finite-horizon American put values converge, as the horizon grows, to
`K − S` when `S ≤ x*` and to `(K − x*)·(S/x*)^(−γ)` when `S > x*`. -/
theorem perpetualAmericanPut {K r σ S : ℝ} (hK : 0 < K) (hr : 0 < r) (hσ : 0 < σ) (hS : 0 < S) :
    Tendsto (fun T : ℝ≥0 ↦ brownianAmericanPut K r 0 σ S T) atTop
      (𝓝 (if S ≤ K * (2 * r / σ ^ 2) / (1 + 2 * r / σ ^ 2) then K - S
        else (K - K * (2 * r / σ ^ 2) / (1 + 2 * r / σ ^ 2)) *
          (S / (K * (2 * r / σ ^ 2) / (1 + 2 * r / σ ^ 2))) ^ (-(2 * r / σ ^ 2)))) := by
  sorry

/-- Vacuity probe: the hypotheses of `perpetualAmericanPut` hold together. -/
theorem perpetualAmericanPut_hypotheses : ∃ K r σ S : ℝ, 0 < K ∧ 0 < r ∧ 0 < σ ∧ 0 < S :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩

end MathFinFrontier
