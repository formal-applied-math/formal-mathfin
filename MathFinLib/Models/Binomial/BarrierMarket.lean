/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Models.Binomial.Market
public import MathFinLib.Models.Binomial.BarrierReflection
public import MathFinLib.Contracts.Instruments.Options
import MathFinLib.Probability.Martingales.EquivMeasure

/-!
# The binomial market prices the up-and-in knock-in by reflection

`Models/Binomial/BarrierReflection.lean` prices an up-and-in claim on the symmetric ±1 walk by
André's reflection: `E[g(Sₙ); max ≥ a] = E[g(Sₙ); Sₙ ≥ a] + E[g(2a − Sₙ); Sₙ > a]`. This file
reads that walk as the log-spot of the binomial market (`Models/Binomial/Market.lean`) with
`d = u⁻¹`, where the spot after `k` steps is `S₀ u^{Wₖ}` (`spotPath_inv_eq_zpow`), and the claim as
a contract of the payoff language, the discretely monitored knock-in `upAndIn` with barrier
`S₀ uᵃ` watched at every step. Its market price under the symmetric coin flips is the reflection
formula, and when the risk-neutral up-probability `crrUpProb u u⁻¹ ρ` is `1/2` the symmetric coin
flips are a pricing measure of the market.

Without the condition `d = u⁻¹` there is no reflection, but the claim on one unit of money is still
priced by the probability of the running maximum: this is the one-touch
(`price_oneTouch_of_isPricingMeasure`). Its limit in the Cox–Ross–Rubinstein trees is in
`Models/Binomial/CRRInvariance.lean`.

## Main results

* `spotPath_inv_eq_zpow`: with `d = u⁻¹` the spot after `k ≤ n` steps is `S₀ u^{Wₖ}`, `W` the ±1
  walk of the first `n` flips.
* `exists_le_spotPath_iff`: the spot reaches `S₀ uᵃ` at a step `k ≤ n` exactly when the walk hits
  `a`.
* `price_upAndIn_market`: for `u > 1`, `S₀ > 0`, a step `h > 0`, a barrier `S₀ uᵃ` with `a > 0`
  watched at the `n + 1` grid dates, and a payoff `f` that reads the spot only at `T = nh`, the
  symmetric coin flips are a pricing measure when `crrUpProb u u⁻¹ ρ = 1/2`, and the market price
  of `upAndIn` is `e^{−ρn}(E[g(Wₙ); Wₙ ≥ a] + E[g(2a − Wₙ); Wₙ > a])`, `g j` the payoff at the
  spot `S₀ uʲ`.
* `price_oneTouch_of_isPricingMeasure`: under every pricing measure the one-touch, `upAndIn` on the
  payoff `1`, is worth `e^{−ρn}` times the risk-neutral probability that the spot reaches the
  barrier at a step `k ≤ n`.

## References

* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]
* [André (1887)][Andre1887]

## Tags

barrier option, up-and-in, knock-in, one-touch, reflection principle, binomial market, running
maximum, MSC 91G20, MSC 60G50, JEL G13
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathFinLib.Contracts.Binomial

variable {n : ℕ} {u ρ h S₀ : ℝ}

/-- **The spot of the recombining tree with `d = u⁻¹` is `S₀ u^{Wₖ}`**, `W` the ±1 walk of the
first `n` flips, at every step `k ≤ n`. -/
theorem spotPath_inv_eq_zpow (S₀ : ℝ) (hu : u ≠ 0) (ω : ℕ → Bool) {k : ℕ} (hk : k ≤ n) :
    spotPath S₀ u u⁻¹ k ω = S₀ * u ^ walkPos (flips n ω) k := by
  induction k with
  | zero => simp [spotPath, walkPos_zero]
  | succ k ih =>
    have hkn : k < n := by omega
    have hsucc : spotPath S₀ u u⁻¹ (k + 1) ω = spotPath S₀ u u⁻¹ k ω * (if ω k then u else u⁻¹) :=
      by simp only [spotPath, Finset.prod_range_succ, mul_assoc]
    have hstep : (if ω k then u else u⁻¹) = u ^ walkStep (flips n ω ⟨k, hkn⟩) := by
      rcases Bool.eq_false_or_eq_true (ω k) with hb | hb <;> simp [flips, walkStep, hb]
    rw [hsucc, ih hkn.le, walkPos_succ _ hkn, zpow_add₀ hu, hstep, mul_assoc]

/-- **The spot reaches the barrier `S₀ uᵃ` exactly when the walk hits `a`.** For `u > 1`,
`S₀ > 0` and `a ≥ 0`, the spot is at or above `S₀ uᵃ` at some step `k ≤ n` if and only if the ±1
walk of the first `n` flips hits `a`. -/
theorem exists_le_spotPath_iff (hS : 0 < S₀) (hu : 1 < u) {a : ℤ} (ha : 0 ≤ a) (ω : ℕ → Bool) :
    (∃ k ≤ n, S₀ * u ^ a ≤ spotPath S₀ u u⁻¹ k ω) ↔ HitsLevel a (flips n ω) := by
  have hu0 : u ≠ 0 := (zero_lt_one.trans hu).ne'
  constructor
  · rintro ⟨k, hk, hle⟩
    rw [spotPath_inv_eq_zpow S₀ hu0 ω hk] at hle
    exact HitsLevel_of_le_walkPos _ a ha hk
      ((zpow_le_zpow_iff_right₀ hu).1 (le_of_mul_le_mul_left hle hS))
  · rintro ⟨k, hk⟩
    rw [hittingSet, Finset.mem_filter, Finset.mem_range] at hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 hk.1
    exact ⟨k, hkn, le_of_eq (by rw [spotPath_inv_eq_zpow S₀ hu0 ω hkn, hk.2])⟩

/-- On the grid of step `h > 0`, the `k`-th date is at step `k`. -/
theorem floor_gridDate_div (hh : 0 < h) (k : ℕ) :
    ⌊(((k : ℝ≥0) * h.toNNReal : ℝ≥0) : ℝ) / h⌋₊ = k := by
  rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hh.le, mul_div_assoc,
    div_self hh.ne', mul_one, Nat.floor_natCast]

/-- At the `k`-th date of the grid the asset of the market is the spot after `k` steps. -/
theorem assets_gridDate (hh : 0 < h) (S₀ u d : ℝ) (k : ℕ) (ω : ℕ → Bool) :
    assets S₀ u d h () ((k : ℝ≥0) * h.toNNReal) ω = spotPath S₀ u d k ω := by
  simp only [assets]
  rw [floor_gridDate_div hh]

/-- At the `n`-th date of the grid the deflator of the market is `e^{−ρn}`. -/
theorem deflator_gridDate (hh : 0 < h) (P : Measure (ℕ → Bool)) (S₀ u d ρ : ℝ) (n : ℕ)
    (ω : ℕ → Bool) :
    (market P S₀ u d ρ hh.le).deflator ((n : ℝ≥0) * h.toNNReal) ω = Real.exp (-(ρ * n)) := by
  simp only [Market.deflator, market, DiscreteMarket.ofTimeChange]
  rw [floor_gridDate_div hh, NNReal.coe_zero, zero_div, Nat.floor_zero, Nat.cast_zero, mul_zero,
    Real.exp_zero, one_div, Real.exp_neg]

/-- **Monitoring on the grid is monitoring at the steps.** The asset is at or above `B` at one of
the dates `nh, 0, h, …, (n − 1)h`, the list which `upAndIn` watches, exactly when the spot is so
after some number `k ≤ n` of steps. -/
theorem exists_gridDate_le_assets_iff (hh : 0 < h) (S₀ u d B : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    (∃ τ ∈ ((n : ℝ≥0) * h.toNNReal) ::
        (List.range n).map (fun k : ℕ ↦ (k : ℝ≥0) * h.toNNReal), B ≤ assets S₀ u d h () τ ω) ↔
      ∃ k ≤ n, B ≤ spotPath S₀ u d k ω := by
  have hspot := assets_gridDate hh S₀ u d
  constructor
  · rintro ⟨τ, hτ, hB⟩
    rcases List.mem_cons.1 hτ with rfl | hτ
    · exact ⟨n, le_rfl, hspot n ω ▸ hB⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hτ
      exact ⟨k, (List.mem_range.1 hk).le, hspot k ω ▸ hB⟩
  · rintro ⟨k, hk, hB⟩
    rcases hk.lt_or_eq with hk | hk
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩),
        (hspot k ω).symm ▸ hB⟩
    · exact ⟨_, List.mem_cons_self, by rw [hk] at hB; rwa [hspot n ω]⟩

/-- **The binomial market prices the up-and-in knock-in by reflection.** Take `u > 1`, `d = u⁻¹`,
`S₀ > 0`, a step `h > 0`, the horizon `T = nh`, and a payoff `f` that reads the spot only at `T`;
let `g j` be its value at the spot `S₀ uʲ` and `W` the ±1 walk of the first `n` flips. When the
risk-neutral up-probability `crrUpProb u u⁻¹ ρ` is `1/2`, the symmetric coin flips are a pricing
measure of the market (for a physical law of i.i.d. flips with up-probability `0 < p < 1`); and,
watched at the grid dates `0, h, …, nh`, the knock-in `upAndIn` with barrier `S₀ uᵃ`, `a > 0`, is
priced under them at `e^{−ρn}(E[g(Wₙ); Wₙ ≥ a] + E[g(2a − Wₙ); Wₙ > a])`. -/
theorem price_upAndIn_market (hu : 1 < u) (hS : 0 < S₀) (hh : 0 < h)
    (hq : (1 / 2 : ℝ≥0) ≤ 1) (hna : BinomialNoArb u u⁻¹ ρ)
    (hqcrr : crrUpProb u u⁻¹ ρ = (1 / 2 : ℝ≥0)) {p : ℝ≥0} (hp0 : 0 < p) (hp : p < 1)
    {a : ℤ} (ha : 0 < a) (f : Payoff Unit)
    (hf : ∀ o ∈ f.obsList, o.2 = (n : ℝ≥0) * h.toNNReal) :
    (market (coinFlipMeasure p hp.le) S₀ u u⁻¹ ρ hh.le).IsPricingMeasure
        ((n : ℝ≥0) * h.toNNReal) (coinFlipMeasure (1 / 2) hq) ∧
      (market (coinFlipMeasure p hp.le) S₀ u u⁻¹ ρ hh.le).price (coinFlipMeasure (1 / 2) hq)
          (upAndIn (S₀ * u ^ a) f () ((n : ℝ≥0) * h.toNNReal)
            ((List.range n).map fun k : ℕ ↦ (k : ℝ≥0) * h.toNNReal)) =
        Real.exp (-(ρ * n)) *
          ((∫ ω, (if a ≤ walkPos (flips n ω) n
              then f.eval (fun _ _ ↦ S₀ * u ^ walkPos (flips n ω) n) else 0)
              ∂coinFlipMeasure (1 / 2) hq) +
            ∫ ω, (if a < walkPos (flips n ω) n
              then f.eval (fun _ _ ↦ S₀ * u ^ (2 * a - walkPos (flips n ω) n)) else 0)
              ∂coinFlipMeasure (1 / 2) hq) := by
  refine ⟨isPricingMeasure_coinFlipMeasure hq hna hqcrr S₀ hh.le hp0 hp _, ?_⟩
  have hu0 : u ≠ 0 := (zero_lt_one.trans hu).ne'
  have hpay (ω : ℕ → Bool) :
      f.eval (scenarioAt (assets S₀ u u⁻¹ h) ω)
        = f.eval (fun _ _ ↦ S₀ * u ^ walkPos (flips n ω) n) :=
    f.eval_congr fun o ho ↦ by
      change assets S₀ u u⁻¹ h o.1 o.2 ω = S₀ * u ^ walkPos (flips n ω) n
      rw [hf o ho, assets_gridDate hh, spotPath_inv_eq_zpow S₀ hu0 ω le_rfl]
  have hrefl := binomial_upAndIn_reflection (n := n) hq a ha
    (fun j ↦ f.eval (fun _ _ ↦ S₀ * u ^ j))
  rw [Market.price_contract, upAndIn, Contract.value_pay]
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans
    ((integral_const_mul (Real.exp (-(ρ * n))) _).trans (congrArg _ hrefl))
  rw [deflator_gridDate hh, eval_upAndInPayoff]
  exact congrArg _ (if_congr ((exists_gridDate_le_assets_iff hh S₀ u u⁻¹ _ n ω).trans
    (exists_le_spotPath_iff hS hu ha.le ω)) (hpay ω) rfl)

/-- **The price of the one-touch in the binomial market.** Take `S₀ > 0`, no arbitrage, a step
`h > 0` and the horizon `T = nh`. The one-touch pays one unit at `T` if the spot has been at or
above the barrier `B` at one of the grid dates `0, h, …, nh`; it is `upAndIn` on the payoff `1`.
Under every pricing measure it is worth `e^{−ρn}` times the probability of this event for i.i.d.
flips which go up with the risk-neutral probability `q = crrUpProb u d ρ`. -/
theorem price_oneTouch_of_isPricingMeasure {d : ℝ} {q : ℝ≥0} (hq : q ≤ 1) (hS : 0 < S₀)
    (hna : BinomialNoArb u d ρ) (hqcrr : crrUpProb u d ρ = q) (hh : 0 < h) (B : ℝ)
    {P Q : Measure (ℕ → Bool)}
    (hQ : (market P S₀ u d ρ hh.le).IsPricingMeasure ((n : ℝ≥0) * h.toNNReal) Q) :
    (market P S₀ u d ρ hh.le).price Q
        (upAndIn B (.const 1) () ((n : ℝ≥0) * h.toNNReal)
          ((List.range n).map fun k : ℕ ↦ (k : ℝ≥0) * h.toNNReal)) =
      Real.exp (-(ρ * n)) *
        (coinFlipMeasure q hq).real {ω | ∃ k ≤ n, B ≤ spotPath S₀ u d k ω} := by
  classical
  have hTN : (((n : ℝ≥0) * h.toNNReal : ℝ≥0) : ℝ) / h = n := by
    rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hh.le,
      mul_div_cancel_right₀ _ hh.ne']
  have hF : StronglyMeasurable[flipFiltration n]
      ({ω | ∃ k ≤ n, B ≤ spotPath S₀ u d k ω}.indicator fun _ ↦ (1 : ℝ)) := by
    refine stronglyMeasurable_flipFiltration_iff.2 fun ω ω' hω ↦ ?_
    have h1 : (∃ k ≤ n, B ≤ spotPath S₀ u d k ω) ↔ ∃ k ≤ n, B ≤ spotPath S₀ u d k ω' :=
      exists_congr fun k ↦ and_congr_right fun hk ↦ by
        rw [pathAdaptedAt_spotPath S₀ u d k ω ω' fun i hi ↦ hω i (hi.trans_le hk)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, h1]
  have hmeas : MeasurableSet {ω | ∃ k ≤ n, B ≤ spotPath S₀ u d k ω} :=
    (measurable_indicator_const_iff (1 : ℝ)).1 (hF.mono (flipFiltration.le n)).measurable
  rw [Market.price_contract, upAndIn, Contract.value_pay]
  calc _ = ∫ ω, Real.exp (-(ρ * n)) *
        {ω | ∃ k ≤ n, B ≤ spotPath S₀ u d k ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [deflator_gridDate hh, eval_upAndInPayoff, Set.indicator_apply]
        exact congrArg _ (if_congr (exists_gridDate_le_assets_iff hh S₀ u d B n ω) rfl rfl)
    _ = ∫ ω, Real.exp (-(ρ * n)) * {ω | ∃ k ≤ n, B ≤ spotPath S₀ u d k ω}.indicator
        (fun _ ↦ (1 : ℝ)) ω ∂coinFlipMeasure q hq :=
      (hF.const_mul _).integral_eq_of_trim_eq
        (trim_eq_of_isPricingMeasure hq hS hna hqcrr hh hTN hQ)
    _ = _ := by rw [integral_const_mul, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]

end MathFinLib.Contracts.Binomial
