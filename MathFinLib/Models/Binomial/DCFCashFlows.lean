/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Models.Binomial.PathMeasure
public import MathFinLib.Pricing.DCF.CashFlowChangeOfMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Binomial cash flows with deterministic conditional growth

The existing coin-flip tree is used for cash flows, not for a traded stock.
The factors u and d are independent parameters; no CRR normalization is imposed.
The subjective probability p determines expected gross growth p*u+(1-p)*d.

At a node before the horizon the next total payoff is (1+A) times the next
cash flow, where A is the next deterministic value multiplier. Comparing the
two node pricing equations gives the risk-neutral up probability.

The path measures are used only for conditional expectations of finite prefixes.
Distinct iid Bernoulli laws need not be equivalent on the infinite path space;
we do not assume such equivalence. Positive up and down probabilities give
full support on every finite tree (see `coinFlipMeasure_flips_preimage_pos`).
## Main definitions

* `cashFlow` uses the existing coin-flip spot path; `growth` is its expected net growth.
* `riskNeutralUp` is the up probability implied by the two node pricing equations.

## Main results

* `deterministic_growth` establishes the conditional-growth hypothesis.
* `proportional_value` applies finite-horizon DCF; `riskNeutralUp_of_node_pricing`
  derives the node probability when the cancellation factors are nonzero.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.DCF.BinomialCashFlows

/-- Cash flow after n flips, with initial cash flow c. -/
noncomputable def cashFlow (c u d : ℝ) : ℕ → (ℕ → Bool) → ℝ :=
  spotPath c u d

/-- Deterministic expected net growth under the subjective up probability p. -/
def growth (p u d : ℝ) : ℝ := p*u + (1-p)*d - 1

/-- Conditional expected cash flow at each node under any Bernoulli law. -/
theorem condExp_cashFlow (c u d : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (t : ℕ) :
    (coinFlipMeasure p hp)[cashFlow c u d (t+1) | flipFiltration t] =ᵐ[coinFlipMeasure p hp]
      (1 + growth (p : ℝ) u d) • cashFlow c u d t := by
  have hn := condExp_flipFiltration_succ hp (pathAdaptedAt_spotPath c u d (t+1))
  filter_upwards [hn] with ω hω
  change (coinFlipMeasure p hp)[spotPath c u d (t+1) | flipFiltration t] ω =
    (1 + growth (p : ℝ) u d) * spotPath c u d t ω
  rw [hω, spotPath_update_succ_true, spotPath_update_succ_false]
  unfold growth
  ring

/-- The binomial cash-flow process satisfies the general growth hypothesis. -/
theorem deterministic_growth (c u d : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (T : ℕ) :
    DeterministicCashFlowGrowth (coinFlipMeasure p hp) flipFiltration
      (cashFlow c u d) (fun _ => growth (p : ℝ) u d) T := by
  intro t _
  exact condExp_cashFlow c u d p hp t

/-- Application of the general finite-horizon DCF theorem to the binomial tree.
The terminal ex-payment value is zero, and costs of capital are deterministic. -/
theorem proportional_value (c u d : ℝ) (p : ℝ≥0) (hp : p ≤ 1)
    {V : ℕ → (ℕ → Bool) → ℝ} {k : ℕ → ℝ} {T t : ℕ}
    (h : ValuationInputs (coinFlipMeasure p hp) flipFiltration (cashFlow c u d) V k T)
    (hterminal : V T =ᵐ[coinFlipMeasure p hp] 0) (ht : t ≤ T) :
    V t =ᵐ[coinFlipMeasure p hp]
      cashFlowValueMultiplier (fun _ => growth (p : ℝ) u d) k t T • cashFlow c u d t := by
  apply valuation_proportional_to_cashFlow h _ _ (deterministic_growth c u d p hp T)
    hterminal ht
  · intro i _
    exact (pathAdaptedAt_spotPath c u d i).integrable (coinFlipMeasure p hp)
  · exact (stronglyMeasurable_flipFiltration_iff.2 (pathAdaptedAt_spotPath c u d t)).measurable

/-- Risk-neutral up probability implied by deterministic costs of capital. -/
noncomputable def riskNeutralUp (p u d r k : ℝ) : ℝ :=
  ((1+r)*(1+growth p u d)/(1+k)-d)/(u-d)

/-- The probability lies strictly between zero and one exactly when the
risk-neutral expected gross growth lies strictly between the two factors. -/
theorem riskNeutralUp_mem (p u d r k : ℝ) (hdu : d < u) :
    (0 < riskNeutralUp p u d r k ∧ riskNeutralUp p u d r k < 1) ↔
      d < (1+r)*(1+growth p u d)/(1+k) ∧
        (1+r)*(1+growth p u d)/(1+k) < u := by
  unfold riskNeutralUp
  have h : 0 < u-d := sub_pos.mpr hdu
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> intro H <;> constructor <;> linarith [H.1, H.2]

/-- At a node with nonzero cash flow and next payoff multiplier, the subjective
and risk-neutral pricing equations uniquely determine the up probability.
Here v is current firm value and a is the next-date value multiplier.
This is the finite-node version of the general change-of-measure argument. -/
theorem riskNeutralUp_of_node_pricing {p q u d r k c v a : ℝ}
    (hdu : d < u) (hk : 1+k ≠ 0) (hc : c ≠ 0) (ha : 1+a ≠ 0)
    (hp : (1+k)*v = (1+a)*(1+growth p u d)*c)
    (hq : (1+r)*v = (1+a)*(q*u+(1-q)*d)*c) :
    q = riskNeutralUp p u d r k := by
  have hv : v = (1+a)*(1+growth p u d)*c/(1+k) :=
    (eq_div_iff hk).2 (by rw [mul_comm]; exact hp)
  have he : q*u+(1-q)*d = (1+r)*(1+growth p u d)/(1+k) := by
    apply (mul_left_cancel₀ ha)
    apply (mul_right_cancel₀ hc)
    calc
      (1+a)*(q*u+(1-q)*d)*c = (1+r)*v := hq.symm
      _ = (1+a)*((1+r)*(1+growth p u d)/(1+k))*c := by
        rw [hv]
        ring
  unfold riskNeutralUp
  apply (eq_div_iff (sub_ne_zero.mpr hdu.ne')).2
  nlinarith [he]

/-- A numerical illustration with u*d different from one. -/
theorem numerical_probability :
    riskNeutralUp (3/5) (13/10) (4/5) (1/20) (1/10) = 1/2 := by
  norm_num [riskNeutralUp, growth]

end MathFinLib.DCF.BinomialCashFlows
