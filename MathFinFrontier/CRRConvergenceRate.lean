/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin

/-!
# CRR → Black–Scholes: a rate of convergence

Library issue #25. The library proves `MathFin.binomialPrice_call_tendsto_bs_closed`, the limit
of the CRR call price with no rate. This states a rate: the error is `O(1/n)`.

## Faithfulness note

* Hypotheses `σ, T, S₀, K > 0`, `r` real: those of the limit theorem.
* Conclusion: there are `C` and `N > 0` such that for `n ≥ N` the tree is arbitrage-free and
  the recursive CRR call price is within `C / n` of `S₀Φ(d₁) − K e^{-rT} Φ(d₂)`.
* Narrowing: `C` is existentially quantified, so the statement does not give an explicit
  constant (the issue asks for one), and the order `1/n` is the contributor's, not a sharp rate.
  The no-arbitrage condition is part of the conclusion (it holds for large `n`), not a hypothesis.
-/

@[expose] public section

open Filter

namespace MathFinFrontier

/-- **CRR call price converges to Black–Scholes at rate `1/n`.** -/
theorem crr_bs_call_error_le {r σ T S₀ K : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hS₀ : 0 < S₀) (hK : 0 < K) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      MathFin.BinomialNoArb (MathFin.crrUp σ T n) (MathFin.crrDown σ T n)
        (MathFin.crrPerStepRate r T n) ∧
      |MathFin.binomialPrice (MathFin.crrUp σ T n) (MathFin.crrDown σ T n)
          (MathFin.crrPerStepRate r T n) (fun x ↦ max (x - K) 0) n S₀
        - (S₀ * MathFin.Phi (MathFin.bsd1 S₀ K r σ T)
          - K * Real.exp (-(r * T)) * MathFin.Phi (MathFin.bsd2 S₀ K r σ T))| ≤ C / n := by
  sorry

/-- Vacuity probe: the hypotheses of `crr_bs_call_error_le` hold together. -/
theorem crr_bs_call_error_hypotheses_satisfiable :
    ∃ (σ T S₀ K : ℝ), 0 < σ ∧ 0 < T ∧ 0 < S₀ ∧ 0 < K :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩

end MathFinFrontier
