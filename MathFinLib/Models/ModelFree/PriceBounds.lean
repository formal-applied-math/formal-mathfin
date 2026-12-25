/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Pavel Gusev
-/
module

public import MathFinLib.Models.BlackScholes.Call
public import MathFinLib.Models.BlackScholes.Put
public import MathFinLib.Models.BlackScholes.PutGreeks
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Pricing.ParityBounds
public import Mathlib.Algebra.Order.Star.Real

/-!
# The no-arbitrage rectangle for European call/put prices

Under the BS risk-neutral lognormal hypothesis, the call and put prices live
in a rectangle in the plane:

  `max(0, S₀ − K · e^{−rT}) ≤ bsCallFormula ≤ S₀`,
  `max(0, K · e^{−rT} − S₀) ≤ bsPutFormula ≤ K · e^{−rT}`,

and they are tied by put-call parity:

  `bsCallFormula − bsPutFormula = S₀ − K · e^{−rT}`.

This rectangle is the *single* structural fact. The library previously stated
six independent bound theorems, each with its own proof; here we collect them
around three elementary facts:

* **`bsCallFormula_nonneg`**: `0 ≤ bsCallFormula` (integrand `(S_T − K)⁺ ≥ 0`).
* **`bsPutFormula_nonneg`**: `0 ≤ bsPutFormula` (integrand `(K − S_T)⁺ ≥ 0`).
* **`bsPutFormula_eq_bsCallFormula`**: the parity identity (already proved in `PutGreeks.lean`).

Plus the trivial Phi-bounds `0 ≤ Φ ≤ 1`. Every other static price-bound
theorem reduces to a one-liner.

## Map of consequences

| Theorem                            | Proof via                              |
|------------------------------------|----------------------------------------|
| `bsCallFormula_le_S`                         | `Phi ≤ 1` + `Phi ≥ 0` (direct)         |
| `bsPutFormula_le_K_disc`                    | `Phi ≤ 1` + `Phi ≥ 0` (direct)         |
| `bsCallFormula_ge_forward_lower_bound`       | `value_europeanCall_ge_of_integral`      |
| `bsPutFormula_ge_intrinsic_no_arb`          | `value_europeanPut_ge_of_integral`        |
| `bsCallFormula_strict_gt_immediate_exercise` | forward lb + `exp(-rT) < 1` for `rT>0` |
| `box_spread_identity`              | subtract two parities                  |

The last is Merton (1973) — the strict bound that proves American = European
for a non-dividend call (early exercise is never optimal).

## Why this unification is the right one

Each of the six bounds in the table can be (and was) proved independently
from the BS formula by hand. But the *meaning* of each — bsCallFormula ≤ S says "a
call costs less than the stock", bsPutFormula ≥ K · e^{−rT} − S says "a put costs at
least the discounted strike minus spot", etc. — sits on the rectangle. Naming
the rectangle makes the meaning explicit and the proofs trivial.

## Main results

* `noArbBox`: under `BSCallHyp`, the call and put prices lie in the rectangle
  `max(0, S₀ − K·e^{−rT}) ≤ bsCallFormula ≤ S₀` and `max(0, K·e^{−rT} − S₀) ≤ bsPutFormula ≤
  K·e^{−rT}`.
* `bsCallFormula_nonneg`, `bsPutFormula_nonneg`: the call and put prices are nonnegative under
`BSCallHyp`.
* `bsCallFormula_le_mul_Phi_bsd1`, `bsCallFormula_le_S`, `bsPutFormula_le_K_disc`: for `S, K ≥ 0`,
`bsCallFormula ≤ S · Φ(d₁) ≤ S` and
  `bsPutFormula ≤ K·e^{−rτ}`.
* `bsCallFormula_ge_forward_lower_bound`, `bsPutFormula_ge_intrinsic_no_arb`: `S − K·e^{−rτ} ≤
bsCallFormula` and
  `K·e^{−rτ} − S ≤ bsPutFormula`.
* `box_spread_identity`: `(bsCallFormula(K₁) − bsPutFormula(K₁)) − (bsCallFormula(K₂) −
bsPutFormula(K₂)) = (K₂ − K₁)·e^{−rτ}`.
* `bsCallFormula_strict_gt_immediate_exercise`: for `r > 0`, `S₀ − K < bsCallFormula`.

## References

* [Billingsley and Chance (1985)][BillingsleyChance1985]
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 11.3; Ch 11.2; Ch 12.8
* [R. C. Merton, *Theory of rational option pricing*][Merton1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.5

## Tags

no-arbitrage bounds, put–call parity, option price bounds, Merton early exercise, box spread,
intrinsic value, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real

/-! ### Bridging the closed-form `bsCallFormula`/`bsPutFormula` definitions to integral forms -/

/-- Bridge from the closed-form `bsCallFormula` to the discounted risk-neutral expectation
`∫ e^{−rT} · (S_T − K)⁺ dQ`. Pure normalisation of `bs_call_formula`
(reconciles `Real.exp (-r * T)` with `Real.exp (-(r * T))`). -/
private lemma bsCallFormula_eq_riskNeutralExpectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    bsCallFormula K r σ S_0 T =
      ∫ ω, Real.exp (-(r * T)) *
            max (bsTerminal S_0 r σ T (Z ω) - K) 0 ∂Q := by
  have h_form := bs_call_formula h
  have h_exp : Real.exp (-r * T) = Real.exp (-(r * T)) := by congr 1; ring
  rw [h_exp] at h_form
  -- Goal: bsCallFormula K r σ S_0 T = ∫ ... ∂Q
  -- The closed form matches h_form's RHS after the normalisation above.
  change S_0 * Phi (bsd1 S_0 K r σ T) -
        K * Real.exp (-(r * T)) * Phi (bsd2 S_0 K r σ T) = _
  exact h_form.symm

/-- Bridge from the closed-form `bsPutFormula` to `∫ e^{−rT} · (K − S_T)⁺ dQ`. -/
private lemma bsPutFormula_eq_riskNeutralExpectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    bsPutFormula K r σ S_0 T =
      ∫ ω, Real.exp (-(r * T)) *
            max (K - bsTerminal S_0 r σ T (Z ω)) 0 ∂Q := by
  have h_form := bs_put_formula h
  have h_exp : Real.exp (-r * T) = Real.exp (-(r * T)) := by congr 1; ring
  rw [h_exp] at h_form
  change K * Real.exp (-(r * T)) * Phi (-bsd2 S_0 K r σ T) -
        S_0 * Phi (-bsd1 S_0 K r σ T) = _
  exact h_form.symm

/-! ### The three foundational facts (the two non-negativities + Phi ≤ 1) -/

/-- **Call price non-negativity**: `0 ≤ bsCallFormula`. Integrand `e^{−rT} · (S_T − K)⁺`
is non-negative pointwise (positive discount factor times the non-negative
positive-part). -/
theorem bsCallFormula_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    0 ≤ bsCallFormula K r σ S_0 T := by
  rw [bsCallFormula_eq_riskNeutralExpectation h]
  exact integral_nonneg fun _ ↦
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

/-- The Black–Scholes call price is nonnegative for positive spot, strike, volatility and
maturity: `bsCallFormula_nonneg` on the standard Gaussian space. -/
lemma bsCallFormula_nonneg_of_pos {S K r σ T : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 <
  T) :
    0 ≤ bsCallFormula K r σ S T :=
  bsCallFormula_nonneg (Q := gaussianReal 0 1) (Z := id) ⟨⟨hS, hσ, hT, HasLaw.id⟩, hK⟩

/-- **Put price non-negativity**: `0 ≤ bsPutFormula`. Same argument with `(K − S_T)⁺`. -/
theorem bsPutFormula_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    0 ≤ bsPutFormula K r σ S_0 T := by
  rw [bsPutFormula_eq_riskNeutralExpectation h]
  exact integral_nonneg fun _ ↦
    mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

/-- The Black–Scholes put price is nonnegative for positive spot, strike, volatility and
maturity: `bsPutFormula_nonneg` on the standard Gaussian space. -/
lemma bsPutFormula_nonneg_of_pos {S K r σ T : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
  :
    0 ≤ bsPutFormula K r σ S T :=
  bsPutFormula_nonneg (Q := gaussianReal 0 1) (Z := id) ⟨⟨hS, hσ, hT, HasLaw.id⟩, hK⟩

/-! ### The two formula-direct upper bounds (Phi-bounds path, no parity)

`Phi_le_one` now lives in `Probability.Gaussian.StandardNormal` (pricing-free). -/

/-- **Dropping the strike leg**: `bsCallFormula ≤ S · Φ(d₁)`, because the strike leg
`K · e^{−rτ} · Φ(d₂)` is nonnegative. -/
lemma bsCallFormula_le_mul_Phi_bsd1 (r σ S τ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    bsCallFormula K r σ S τ ≤ S * Phi (bsd1 S K r σ τ) := by
  unfold bsCallFormula
  linarith [mul_nonneg (mul_nonneg hK (Real.exp_pos (-(r * τ))).le) (Phi_nonneg (bsd2 S K r σ τ))]

/-- **Call upper bound**: `bsCallFormula ≤ S` for non-negative spot/strike: drop the strike leg
(`bsCallFormula_le_mul_Phi_bsd1`) and use `Φ ≤ 1`. -/
lemma bsCallFormula_le_S (K r σ : ℝ) (S τ : ℝ) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    bsCallFormula K r σ S τ ≤ S :=
  (bsCallFormula_le_mul_Phi_bsd1 r σ S τ hK).trans (mul_le_of_le_one_right hS (Phi_le_one _))

/-- **Put upper bound**: `bsPutFormula ≤ K · e^{−rτ}`. Symmetric to `bsCallFormula_le_S` via
`Φ(−d₂) ≤ 1`. -/
lemma bsPutFormula_le_K_disc (K r σ : ℝ) (S τ : ℝ) (hS : 0 ≤ S) (hK : 0 ≤ K) :
    bsPutFormula K r σ S τ ≤ K * Real.exp (-(r * τ)) := by
  unfold bsPutFormula
  have h_Φnegd2 : Phi (-bsd2 S K r σ τ) ≤ 1 := Phi_le_one _
  have h_Φnegd1 : 0 ≤ Phi (-bsd1 S K r σ τ) := Phi_nonneg _
  have h_exp : 0 ≤ Real.exp (-(r * τ)) := (Real.exp_pos _).le
  have h_first :
      K * Real.exp (-(r * τ)) * Phi (-bsd2 S K r σ τ) ≤
        K * Real.exp (-(r * τ)) := by
    have h_factor_nn : 0 ≤ K * Real.exp (-(r * τ)) := mul_nonneg hK h_exp
    have := mul_le_mul_of_nonneg_left h_Φnegd2 h_factor_nn
    simpa using this
  have h_second : 0 ≤ S * Phi (-bsd1 S K r σ τ) := mul_nonneg hS h_Φnegd1
  linarith

/-! ### The lower bounds, as instances of the model-free ones -/

/-- Under `BSCallHyp` the discounted terminal price is integrable with mean the spot. -/
private lemma integrable_integral_discounted_bsTerminal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    Integrable (fun ω ↦ Real.exp (-(r * T)) * bsTerminal S_0 r σ T (Z ω)) Q ∧
      ∫ ω, Real.exp (-(r * T)) * bsTerminal S_0 r σ T (Z ω) ∂Q = S_0 := by
  refine ⟨(integrable_bsTerminal h.Z_law S_0 r σ T).const_mul _, ?_⟩
  rw [integral_const_mul, expected_terminal_eq_forward h.toLognormalHyp, mul_left_comm,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Forward lower bound**: `S − K · e^{−rτ} ≤ bsCallFormula`. It is the model-free bound
`value_europeanCall_ge_of_integral` at the lognormal terminal price. -/
theorem bsCallFormula_ge_forward_lower_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    S_0 - K * Real.exp (-(r * T)) ≤ bsCallFormula K r σ S_0 T := by
  obtain ⟨hi, hm⟩ := integrable_integral_discounted_bsTerminal h
  have hv := Contracts.value_europeanCall_ge_of_integral (Q := Q) (K := K) (T := T.toNNReal)
    (D := fun _ ↦ Real.exp (-(r * T))) (X := fun _ _ ω ↦ bsTerminal S_0 r σ T (Z ω))
    (Real.exp_pos _).le hi hm
  refine (le_max_left _ _).trans (hv.trans_eq ?_)
  rw [bsCallFormula_eq_riskNeutralExpectation h, Contracts.europeanCall,
      Contracts.Contract.value_pay]
  simp [Contracts.europeanCallPayoff, Contracts.Payoff.eval, Contracts.scenarioAt]

/-- **Intrinsic-style put lower bound**: `K · e^{−rτ} − S ≤ bsPutFormula`. It is the model-free
bound `value_europeanPut_ge_of_integral` at the lognormal terminal price. -/
theorem bsPutFormula_ge_intrinsic_no_arb
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    K * Real.exp (-(r * T)) - S_0 ≤ bsPutFormula K r σ S_0 T := by
  obtain ⟨hi, hm⟩ := integrable_integral_discounted_bsTerminal h
  have hv := Contracts.value_europeanPut_ge_of_integral (Q := Q) (K := K) (T := T.toNNReal)
    (D := fun _ ↦ Real.exp (-(r * T))) (X := fun _ _ ω ↦ bsTerminal S_0 r σ T (Z ω))
    (Real.exp_pos _).le hi hm
  refine (le_max_left _ _).trans (hv.trans_eq ?_)
  rw [bsPutFormula_eq_riskNeutralExpectation h, Contracts.europeanPut, Contracts.Contract.value_pay]
  simp [Contracts.europeanPutPayoff, Contracts.Payoff.eval, Contracts.scenarioAt]

/-- **Box-spread identity**: `(bsCallFormula(K₁) − bsPutFormula(K₁)) − (bsCallFormula(K₂) −
bsPutFormula(K₂)) =
(K₂ − K₁) · e^{−rτ}`. Two applications of put-call parity, subtracted. -/
theorem box_spread_identity (K₁ K₂ r σ S τ : ℝ) :
    (bsCallFormula K₁ r σ S τ - bsPutFormula K₁ r σ S τ) -
        (bsCallFormula K₂ r σ S τ - bsPutFormula K₂ r σ S τ) =
      (K₂ - K₁) * Real.exp (-(r * τ)) := by
  grind [pricing]

/-! ### Merton 1973: American non-dividend call equals European call -/

/-- **Merton 1973 strict dominance**: for `r > 0`, `S₀ − K < bsCallFormula`. Combined
with `bsCallFormula ≥ 0`, this strictly dominates the immediate-exercise payoff
`max(S₀ − K, 0)`, so early exercise is never optimal. American = European.

Proof: `bsCallFormula ≥ S₀ − K · e^{−rT}` (forward lb) and `K · e^{−rT} < K` (because
`e^{−rT} < 1` for `r > 0` and `T > 0`, multiplied by `K > 0`). -/
theorem bsCallFormula_strict_gt_immediate_exercise
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) (hr : 0 < r) :
    S_0 - K < bsCallFormula K r σ S_0 T := by
  have h_forward := bsCallFormula_ge_forward_lower_bound h
  have hT := h.T_pos
  have hK := h.K_pos
  have h_exp_lt_one : Real.exp (-(r * T)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith [mul_pos hr hT]
  have h_K_strict : K * Real.exp (-(r * T)) < K := by
    have := mul_lt_mul_of_pos_left h_exp_lt_one hK
    simpa using this
  linarith

/-! ### Packaging: the no-arbitrage rectangle, in one theorem -/

/-- **The no-arbitrage rectangle**: under `BSCallHyp`, the call and put
prices satisfy

  `max(0, S₀ − K · e^{−rT}) ≤ bsCallFormula K r σ S₀ T ≤ S₀`,
  `max(0, K · e^{−rT} − S₀) ≤ bsPutFormula K r σ S₀ T ≤ K · e^{−rT}`.

Each of the four sides of the call rectangle (and put rectangle) is a named
theorem above; this packages them. -/
theorem noArbBox
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S_0 K r σ T : ℝ} {Z : Ω → ℝ}
    (h : BSCallHyp Q S_0 K r σ T Z) :
    max 0 (S_0 - K * Real.exp (-(r * T))) ≤ bsCallFormula K r σ S_0 T ∧
    bsCallFormula K r σ S_0 T ≤ S_0 ∧
    max 0 (K * Real.exp (-(r * T)) - S_0) ≤ bsPutFormula K r σ S_0 T ∧
    bsPutFormula K r σ S_0 T ≤ K * Real.exp (-(r * T)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact max_le (bsCallFormula_nonneg h) (bsCallFormula_ge_forward_lower_bound h)
  · exact bsCallFormula_le_S K r σ S_0 T h.S_0_pos.le h.K_pos.le
  · exact max_le (bsPutFormula_nonneg h) (bsPutFormula_ge_intrinsic_no_arb h)
  · exact bsPutFormula_le_K_disc K r σ S_0 T h.S_0_pos.le h.K_pos.le

end MathFinLib
