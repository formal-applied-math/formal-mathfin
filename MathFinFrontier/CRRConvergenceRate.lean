/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# CRR → Black–Scholes: an `O(1/n)` error bound

Library issue #25 (frontier node `thm:crr-bs-convergence-rate`). Issue text: "Prove a quantitative
convergence bound `|binomialPrice_n − bs_call_price| ≤ C/n` (or the correct rate) with an
explicit, derived constant `C`, for the European call under the CRR parameterisation."

`MathFin.binomialPrice_call_tendsto_bs_closed` is the limit without a rate. The statement below
gives the rate `1/n`: for fixed `r, σ, T, S₀, K`, there are `C` and `N` such that for every
`n ≥ N` the `n`-step CRR tree is arbitrage-free and the recursive call price is within `C/n` of
`S₀Φ(d₁) − Ke^{−rT}Φ(d₂)`.

## Faithfulness

* Hypotheses: positive volatility, maturity, spot, strike, as in the limit theorem; `r` real.
* The no-arbitrage hypothesis of the limit theorem is replaced by a conclusion (it holds from some
  `N` on), so the hypotheses cannot fail to be satisfiable.
* **Narrowing:** `C` is existentially quantified, so the statement does not say that the constant
  is explicit or how it depends on the parameters. The issue asks for a derived constant; the
  Prover should deliver one and may state a stronger theorem with it. A contributor reports a
  proof with an explicit `C` (issue comments), which would imply this statement.
-/

@[expose] public section

open MathFin

/-- **CRR → Black–Scholes at rate `1/n`.** -/
theorem MathFinFrontier.crr_bs_call_error_le {r σ T S₀ K : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hS₀ : 0 < S₀) (hK : 0 < K) :
    ∃ (C : ℝ) (N : ℕ), 0 < N ∧ ∀ n : ℕ, N ≤ n →
      BinomialNoArb (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n) ∧
      |binomialPrice (crrUp σ T n) (crrDown σ T n) (crrPerStepRate r T n)
          (fun x ↦ max (x - K) 0) n S₀
        - (S₀ * Phi (bsd1 S₀ K r σ T) - K * Real.exp (-(r * T)) * Phi (bsd2 S₀ K r σ T))|
        ≤ C / n := by
  sorry
