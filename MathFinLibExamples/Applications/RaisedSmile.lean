/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib

/-!
# How far can a smile be lifted before the crossing quartic stops seeing it?

A raw SVI smile `w(k) = a + b(ρ(k − m) + √((k − m)² + σ²))` is quoted at one expiry, and the smile
of a later expiry is the same one lifted by a constant `c > 0`. The later smile is above the first
at every log-strike, so no calendar spread between them has a negative price. Does the
slice-crossing quartic, which can certify from the parameters alone that two slices never cross, do
so here? The direction of the order then comes from one witness log-strike.

Exactly when `c < 2bσ` (`eval_crossingQuartic_ne_iff`). At a larger lift the quartic has a real
root although the smiles never meet: the root is introduced by the squarings. So the test certifies
small lifts, and a real root of the quartic is no evidence of a crossing. The order itself holds for
every `c > 0`; the bound `c < 2bσ` is only where the quartic certifies it.

**Inputs.** The slice `p`, with `b > 0` and `σ ≥ 0`, and the lift `c`.

**Assumed.** For the call prices, positive total variance of the first smile. For the markets, that
both smiles are free of butterfly arbitrage. Nothing is assumed in the concrete case: the smiles
`4 + √(k² + 1)` and `5 + √(k² + 1)` are proved free of butterfly arbitrage.

## Main definitions

* `raised`: the slice lifted by `c`.
* `unitSmile`: the smile `a + √(k² + 1)`.

## Main results

* `eval_crossingQuartic_raised`: the quartic of the pair, `c²(c² − 4b²((k − m)² + σ²))`.
* `eval_crossingQuartic_ne_iff`: it has no real root exactly when `c < 2bσ`.
* `exists_root_of_no_crossing`: for `σ > 0`, from `c = 2bσ` on, a real root and no crossing.
* `calls_ordered`: below the bound, every call at a positive strike on the lifted smile is
  worth strictly more.
* `exists_markets`: the same order in two markets that realise the smiles.
* `butterflyFree_unitSmile`: `unitSmile a` is free of butterfly arbitrage for `a ≥ 4`.
* `exists_markets_unitSmile`: two markets quote `unitSmile 4` and `unitSmile 5`, and every call at a
  positive strike is worth strictly more in the second.

The library supplies `SVI.eval_crossingQuartic`, `SVI.bsSmile_lt_of_eval_crossingQuartic_ne` and
`SVI.exists_market_call_lt_of_eval_crossingQuartic_ne`.

## References

* [Gatheral and Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014], §3.4,
  Lemma 3.3 and Remark 3.1

## Tags

SVI, calendar spread arbitrage, crossing quartic, implied volatility, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.Examples.RaisedSmile

open MathFinLib.SVI MathFinLib.Contracts MeasureTheory

/-- The slice `p` with its total variance lifted by `c` at every log-strike. -/
def raised (p : Params) (c : ℝ) : Params := { p with a := p.a + c }

theorem variance_raised (p : Params) (c k : ℝ) : variance (raised p c) k = variance p k + c := by
  simp only [variance, raised]
  ring

/-- The crossing quartic of a slice and its lift by `c`. -/
theorem eval_crossingQuartic_raised (p : Params) (c k : ℝ) :
    (crossingQuartic p (raised p c)).eval k =
      c ^ 2 * (c ^ 2 - 4 * p.b ^ 2 * ((k - p.m) ^ 2 + p.sigma ^ 2)) := by
  rw [eval_crossingQuartic, eval_crossingQuad]
  simp only [crossingAlpha, crossingBeta, raised]
  ring

/-- **The quartic sees the lift exactly when `c < 2bσ`.** -/
theorem eval_crossingQuartic_ne_iff {p : Params} (hb : 0 < p.b) (hs : 0 ≤ p.sigma) {c : ℝ}
    (hc : 0 < c) : (∀ k, (crossingQuartic p (raised p c)).eval k ≠ 0) ↔ c < 2 * p.b * p.sigma := by
  simp only [eval_crossingQuartic_raised]
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hd : 0 ≤ (c / (2 * p.b)) ^ 2 - p.sigma ^ 2 := by
      rw [sub_nonneg]
      exact pow_le_pow_left₀ hs ((le_div_iff₀ (by positivity)).2 (by linarith)) 2
    refine h (p.m + Real.sqrt ((c / (2 * p.b)) ^ 2 - p.sigma ^ 2)) ?_
    rw [add_sub_cancel_left, Real.sq_sqrt hd]
    field_simp
    ring
  · intro h k
    have hsq : c ^ 2 < (2 * p.b * p.sigma) ^ 2 := pow_lt_pow_left₀ h hc.le two_ne_zero
    refine mul_ne_zero (by positivity) (ne_of_lt ?_)
    nlinarith [mul_nonneg (sq_nonneg p.b) (sq_nonneg (k - p.m))]

/-- **A real root is no evidence of a crossing.** From `c = 2bσ` on, the quartic has a real root
while the two smiles differ at every log-strike. -/
theorem exists_root_of_no_crossing {p : Params} (hb : 0 < p.b) (hs : 0 < p.sigma) {c : ℝ}
    (hc : 2 * p.b * p.sigma ≤ c) :
    (∃ k, (crossingQuartic p (raised p c)).eval k = 0) ∧
      ∀ k, variance p k ≠ variance (raised p c) k := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  refine ⟨?_, fun k h ↦ ?_⟩
  · by_contra h
    exact hc.not_gt ((eval_crossingQuartic_ne_iff hb hs.le hc0).1 (not_exists.1 h))
  · rw [variance_raised] at h
    linarith

/-- Below the bound the quartic orders the calls: at every positive strike the call on the lifted
smile is worth strictly more than the call on the first. The order in fact holds for every `c > 0`;
the bound `c < 2bσ` is only where the quartic certifies it. -/
theorem calls_ordered {p : Params} (hb : 0 < p.b) {c : ℝ} (hc : 0 < c)
    (hlt : c < 2 * p.b * p.sigma) (hv : ∀ k, 0 < variance p k) {K : ℝ} (hK : 0 < K) :
    bsSmile p K < bsSmile (raised p c) K :=
  have hs : 0 < p.sigma := pos_of_mul_pos_right (hc.trans hlt) (by positivity)
  bsSmile_lt_of_eval_crossingQuartic_ne p _ ((eval_crossingQuartic_ne_iff hb hs.le hc).2 hlt)
    (k₀ := 0)
    (by rw [variance_raised]; linarith) hK (hv _)

/-- Below the bound, if both smiles are free of butterfly arbitrage, two markets with pricing
measures quote them, and every call at a positive strike is worth strictly more in the second.
The order in fact holds for every `c > 0`; the bound `c < 2bσ` is only where the quartic certifies
it. -/
theorem exists_markets {p : Params} {c : ℝ} (hc : 0 < c) (hlt : c < 2 * p.b * p.sigma)
    (hp : butterflyFreeFormula.eval p = true)
    (hq : butterflyFreeFormula.eval (raised p c) = true) :
    ∃ (M M' : Market Unit ℝ) (Q Q' : Measure ℝ),
      M.IsPricingMeasure 1 Q ∧ M'.IsPricingMeasure 1 Q' ∧
        (∀ K > 0, M.price Q (europeanCall K 1) = bsSmile p K) ∧
        (∀ K > 0, M'.price Q' (europeanCall K 1) = bsSmile (raised p c) K) ∧
        ∀ K > 0, M.price Q (europeanCall K 1) < M'.price Q' (europeanCall K 1) := by
  obtain ⟨hs, hb, -⟩ := (butterflyFreeFormula_iff p).1 hp
  have hb' : 0 < p.b := hb.lt_of_ne fun h ↦ by simp [← h] at hlt; linarith
  obtain ⟨M, M', Q, Q', -, -, -, -, hQ, hQ', -, -, hC, hC', hlt'⟩ :=
    exists_market_call_lt_of_eval_crossingQuartic_ne p _ hp hq
      ((eval_crossingQuartic_ne_iff hb' hs hc).2 hlt) (k₀ := 0)
      (by rw [variance_raised]; linarith)
  exact ⟨M, M', Q, Q', hQ, hQ', hC, hC', hlt'⟩

/-- The smile `a + √(k² + 1)`: `b = σ = 1` and `ρ = m = 0`. -/
def unitSmile (a : ℝ) : Params := ⟨a, 1, 0, 0, 1⟩

/-- `unitSmile a` is free of butterfly arbitrage for `a ≥ 4`: Durrleman's function is at least
`1/4 − 9/80`. -/
theorem butterflyFree_unitSmile {a : ℝ} (ha : 4 ≤ a) :
    butterflyFreeFormula.eval (unitSmile a) = true := by
  have hv : ∀ k, 0 < variance (unitSmile a) k := fun k ↦ by
    have := Real.sqrt_nonneg ((k - 0) ^ 2 + 1 ^ 2)
    simp only [variance, unitSmile]
    linarith
  refine (butterflyFreeFormula_eval _).2 ⟨⟨by simp [unitSmile], by simp [unitSmile],
    by simp [unitSmile], hv, ?_⟩, by norm_num [unitSmile]⟩
  refine (bsSmile_convex_iff _ (by simp [unitSmile]) hv).2 fun k ↦ ?_
  have hs1 : 1 ≤ √(k ^ 2 + 1) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg k])
  have hsq : √(k ^ 2 + 1) ^ 2 = k ^ 2 + 1 := Real.sq_sqrt (by positivity)
  simp only [durrleman, variance, SVI.slope, curvature, unitSmile, sub_zero, one_pow, zero_mul,
    zero_add, one_mul]
  set s := √(k ^ 2 + 1)
  have hs0 : 0 < s := by linarith
  have hw : 5 ≤ a + s := by linarith
  have h1 : k * (k / s) / (2 * (a + s)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc, div_le_iff₀ hs0]
    nlinarith
  have h2 : (k / s) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    linarith
  have h3 : 1 / (a + s) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hw
  have h4 : 0 ≤ 1 / s ^ 3 / 2 := by positivity
  have h5 : 1 / 4 ≤ (1 - k * (k / s) / (2 * (a + s))) ^ 2 := by nlinarith
  have h6 : (k / s) ^ 2 / 4 * (1 / (a + s) + 1 / 4) ≤ 1 / 4 * (1 / 5 + 1 / 4) := by
    gcongr
  linarith

/-- **A concrete pair, with nothing assumed.** Two markets with pricing measures quote the smiles
`4 + √(k² + 1)` and `5 + √(k² + 1)`, and every call at a positive strike is worth strictly more in
the second. The lift `1` is below the bound `2bσ = 2`. -/
theorem exists_markets_unitSmile :
    ∃ (M M' : Market Unit ℝ) (Q Q' : Measure ℝ),
      M.IsPricingMeasure 1 Q ∧ M'.IsPricingMeasure 1 Q' ∧
        (∀ K > 0, M.price Q (europeanCall K 1) = bsSmile (unitSmile 4) K) ∧
        (∀ K > 0, M'.price Q' (europeanCall K 1) = bsSmile (unitSmile 5) K) ∧
        ∀ K > 0, M.price Q (europeanCall K 1) < M'.price Q' (europeanCall K 1) := by
  have h : raised (unitSmile 4) 1 = unitSmile 5 := by norm_num [raised, unitSmile]
  rw [← h]
  exact exists_markets one_pos (by norm_num [unitSmile]) (butterflyFree_unitSmile le_rfl)
    (h ▸ butterflyFree_unitSmile (by norm_num))

end MathFinLib.Examples.RaisedSmile
