/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# Is the price a local martingale under the new measure?

A risk manager is handed a pricing measure `Q`, equivalent to the physical measure `P`, through its
density process `Z`, which may jump. How is it checked, without leaving `P`, that a price `X` is a
local martingale for `Q`? Write `Z = Z_0 ℰ(L)`; the check is that `X + [X, L]` is a local
martingale for `P`.

For a price `S_t = 100 + 5 t + 20 W_t` driven by a Brownian motion, a change of measure moves the
drift and nothing else: `B = W − [W, L]` is a Brownian motion for `Q`, and `S` is `100 + 20 B` plus
the drift `5 t + 20 [W, L]_t`, whose paths have finite variation on bounded intervals. So the
volatility stays `20` under every equivalent measure.

## Main results

* `test_under_physical_measure`: the criterion, for any density process.
* `price_under_new_measure`: the decomposition of the Brownian price under `Q`.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III

## Tags

Girsanov theorem, Girsanov–Meyer, density process, semimartingale, change of measure, MSC 60H05,
MSC 60G44, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathFinLib
open scoped NNReal

namespace MathFinLib.Examples.MeasureChangeTest

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {Z X L W : ℝ≥0 → Ω → ℝ} {I K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-- **The criterion.** The density process of an equivalent measure is `Z_0 ℰ(L)`, and an adapted
càdlàg price `X` with an integral is a local martingale for `Q` if and only if `X + [X, L]` is one
for `P`. -/
theorem test_under_physical_measure [IsFiniteMeasure P] [IsFiniteMeasure Q] [𝓕.IsComplete P]
    (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q) (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hI : IsIntegralOperator 𝓕 P X I) :
    ∃ L K, IsIntegralOperator 𝓕 P L K ∧ (∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) ∧
      (IsLocalMartingale X 𝓕 Q ↔ IsLocalMartingale (X + covariation I K X L) 𝓕 P) := by
  obtain ⟨L, K, hK, hL, hLc, -, h⟩ := hZ.exists_eq_mul_stochasticExp hPQ
  exact ⟨L, K, hK, h, hZ.isLocalMartingale_iff_add_covariation hPQ hX hXc hI hK hL hLc h⟩

/-- **The Brownian price under the new measure.** `W − [W, L]` is a Brownian motion for `Q`, the
bracket `[W, L]` has paths of finite variation on bounded intervals, almost surely, and the price
`100 + 5 t + 20 W_t` is `100` plus `20` times the new Brownian motion plus `5 t + 20 [W, L]_t`. -/
theorem price_under_new_measure [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (hZ : IsDensityProcess 𝓕 P Q Z) (hPQ : P ≪ Q)
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hI : IsIntegralOperator 𝓕 P W I) (hK : IsIntegralOperator 𝓕 P L K)
    (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    IsFilteredPreBrownian (W - covariation I K W L) 𝓕 Q ∧
      (∀ᵐ ω ∂Q, LocallyBoundedVariationOn (covariation I K W L · ω) Set.univ) ∧
      ∀ (t : ℝ≥0) ω, 100 + 5 * (t : ℝ) + 20 * W t ω = 100 + 20 * (W - covariation I K W L) t ω
        + (5 * (t : ℝ) + 20 * covariation I K W L t ω) := by
  refine ⟨hZ.isFilteredPreBrownian_sub_covariation hPQ hW hWc hI hK hL hLc h,
    hZ.absolutelyContinuous.ae_le (ae_locallyBoundedVariationOn_covariation hI hK
      hW.stronglyAdapted (fun ω ↦ (hWc ω).isCadlag) hL hLc),
    fun t ω ↦ ?_⟩
  simp only [Pi.sub_apply]
  ring

end MathFinLib.Examples.MeasureChangeTest
