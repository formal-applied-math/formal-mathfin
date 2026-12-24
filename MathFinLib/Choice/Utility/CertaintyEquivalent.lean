/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.RiskAversion
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The certainty equivalent, and the mean–variance criterion of CARA utility

The **certainty equivalent** of a risky wealth `X` under a utility `u` is the sure wealth `c` an
agent values as much as `X`: `u(c) = E[u(X)]`. For a strictly increasing `u` the wealths `c` with
`E[u(X)] ≤ u(c)` form an up-ray, and the certainty equivalent is its left end
(`certaintyEquivalent`); when some `c` solves `u(c) = E[u(X)]` it is that `c`
(`certaintyEquivalent_eq_of`). On a finite state space the expectation is the von Neumann–
Morgenstern expected utility `expectedUtility` of the lottery of point masses
(`certaintyEquivalent_eq_of_expectedUtility`).

For the exponential utility `u(x) = −exp (−a x)` (`caraUtility`, constant absolute risk aversion
`a > 0`) and Gaussian wealth `X ~ N(m, v)` the Gaussian moment generating function
`E[exp (−a X)] = exp (−a m + a² v / 2)` gives the **mean–variance criterion**
`CE = m − a v / 2` (`certaintyEquivalent_caraUtility_gaussianReal`). The risk premium
`m − CE = a v / 2` is nonnegative: a risk-averse agent discounts the mean
(`sub_certaintyEquivalent_caraUtility_gaussianReal`). Equivalently, the risk premium equals
one-half the payoff variance times the Arrow–Pratt absolute risk aversion at its mean
(`sub_certaintyEquivalent_caraUtility_eq_riskAversion_mul_variance`). The CARA
certainty equivalent is minus the entropic risk of the position, `CE = −ρ_a(−X)`
(`certaintyEquivalent_caraUtility_eq_neg_entropicRisk`, `Risk/EntropicRisk.lean`).

## Main definitions

* `certaintyEquivalent`: the left end of the wealths whose utility is at least `E[u(X)]`.

## Main results

* `certaintyEquivalent_eq_of`: for strictly increasing `u`, a solution of `u(c) = E[u(X)]` is the
  certainty equivalent.
* `certaintyEquivalent_caraUtility_gaussianReal`: `CE = m − a v / 2` for CARA utility and
  `X ~ N(m, v)`.
* `sub_certaintyEquivalent_caraUtility_gaussianReal`: the risk premium is `a v / 2`, and
  nonnegative.
* `sub_certaintyEquivalent_caraUtility_eq_riskAversion_mul_variance`: the Gaussian risk
  premium equals `A(E[X]) Var(X) / 2` for CARA utility.

## References

* [J. W. Pratt, *Risk aversion in the small and in the large*][Pratt1964]
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete
  Time*][FollmerSchied], §2.3

## Tags

certainty equivalent, risk premium, CARA, exponential utility, mean-variance criterion, Gaussian,
expected utility, MSC 91B16, JEL D81
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **certainty equivalent** of the wealth `X` under the utility `u` and the law `P`: the
infimum of the sure wealths `c` with `E[u(X)] ≤ u(c)`. For a strictly increasing `u` it is the
solution of `u(c) = E[u(X)]` whenever one exists (`certaintyEquivalent_eq_of`). -/
noncomputable def certaintyEquivalent (u : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  sInf {c | ∫ ω, u (X ω) ∂P ≤ u c}

/-- **A solution of `u(c) = E[u(X)]` is the certainty equivalent** of a strictly increasing
utility. -/
theorem certaintyEquivalent_eq_of {u : ℝ → ℝ} (hu : StrictMono u) {X : Ω → ℝ} {P : Measure Ω}
    {c : ℝ} (h : u c = ∫ ω, u (X ω) ∂P) : certaintyEquivalent u X P = c := by
  have hset : {c' | ∫ ω, u (X ω) ∂P ≤ u c'} = Set.Ici c := by
    ext c'
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← h]
    exact hu.le_iff_le
  rw [certaintyEquivalent, hset, csInf_Ici]

/-- On a finite state space, a sure wealth with the utility of the lottery of point masses
`P {i}` (the von Neumann–Morgenstern `expectedUtility`) is the certainty equivalent. -/
theorem certaintyEquivalent_eq_of_expectedUtility [Fintype Ω] [MeasurableSingletonClass Ω]
    {u : ℝ → ℝ} (hu : StrictMono u) {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {c : ℝ}
    (h : u c = expectedUtility Finset.univ (fun i ↦ u (X i)) (fun i ↦ P.real {i})) :
    certaintyEquivalent u X P = c :=
  certaintyEquivalent_eq_of hu (h.trans (expectedUtility_univ_real_eq_integral P _))

/-- **The mean–variance criterion**: for CARA utility `−exp (−a x)` with `a > 0` and Gaussian
wealth `X ~ N(m, v)`, the certainty equivalent is `m − a v / 2`, since
`E[exp (−a X)] = exp (−a m + a² v / 2)`. -/
theorem certaintyEquivalent_caraUtility_gaussianReal {a : ℝ} (ha : 0 < a) {X : Ω → ℝ}
    {P : Measure Ω} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) :
    certaintyEquivalent (caraUtility a) X P = m - a * v / 2 := by
  refine certaintyEquivalent_eq_of (strictMono_caraUtility ha) ?_
  have h : ∫ ω, exp (-a * X ω) ∂P = exp (m * -a + v * (-a) ^ 2 / 2) := mgf_gaussianReal hX (-a)
  simp only [caraUtility, integral_neg, h]
  rw [show -a * (m - a * v / 2) = m * -a + v * (-a) ^ 2 / 2 by ring]

/-- **The CARA risk premium of Gaussian wealth**: `m − CE = a v / 2`, which is nonnegative. -/
theorem sub_certaintyEquivalent_caraUtility_gaussianReal {a : ℝ} (ha : 0 < a) {X : Ω → ℝ}
    {P : Measure Ω} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) :
    m - certaintyEquivalent (caraUtility a) X P = a * v / 2 ∧
      0 ≤ m - certaintyEquivalent (caraUtility a) X P := by
  rw [certaintyEquivalent_caraUtility_gaussianReal ha hX, sub_sub_cancel]
  exact ⟨rfl, by positivity⟩

/-- For Gaussian wealth and CARA utility, the risk premium is exactly the Arrow–Pratt
absolute risk aversion at the mean times half the variance. -/
theorem sub_certaintyEquivalent_caraUtility_eq_riskAversion_mul_variance {a : ℝ} (ha : 0 < a)
    {X : Ω → ℝ} {P : Measure Ω} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) :
    (∫ ω, X ω ∂P) - certaintyEquivalent (caraUtility a) X P =
      absoluteRiskAversion (caraUtility a) (∫ ω, X ω ∂P) * variance X P / 2 := by
  rw [hX.integral_eq, integral_id_gaussianReal, hX.variance_eq, variance_id_gaussianReal,
    absoluteRiskAversion_caraUtility ha.ne']
  exact (sub_certaintyEquivalent_caraUtility_gaussianReal ha hX).1

end MathFinLib
