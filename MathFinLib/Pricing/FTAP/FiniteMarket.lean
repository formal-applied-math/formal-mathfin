/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.Market
public import MathFinLib.Pricing.SuperhedgingDuality

/-!
# Finite markets and terminal payoff spans

The excess-return matrix of a finite market connects its pricing measures
to martingale probability vectors. When terminal payoffs span the states,
these vectors are unique. Risk and portfolio choice use the same span
condition.

## Main definitions

* `Market.IsFiniteComplete`: full-support reference measure, deterministic
  initial asset and numéraire prices, and a spanning family of terminal payoffs.
* `Market.excessReturn`: the terminal deflated prices less the initial prices.

## Main results

* `Market.IsPricingMeasure.mem_martingaleProbVectors`: a pricing measure prices
  each excess return at zero.
* `Market.IsFiniteComplete.martingaleProbVector_eq`: terminal payoff span forces
  equality of fair probability vectors.
* `Market.IsFiniteComplete.pricingMeasure_eq`: uniqueness of the pricing measure
  on the finite state space from the terminal span.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §1.1 and §1.3.

## Tags

finite-state market, completeness, pricing measure, superhedging, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory
open scoped NNReal

namespace Market

/-- The reference measure charges every state, initial numéraire and asset prices
are deterministic, and the terminal asset payoffs span the state space. -/
structure IsFiniteComplete {ι Ω : Type*} [Fintype Ω] {mΩ : MeasurableSpace Ω}
    (M : Market ι Ω) (T : ℝ≥0) (n₀ : ℝ) (pr : ι → ℝ) : Prop where
  /-- The reference measure charges every state. -/
  real_pos : ∀ ω, 0 < M.P.real {ω}
  /-- The initial numéraire is deterministic. -/
  numeraire_zero : ∀ ω, M.numeraire 0 ω = n₀
  /-- The initial asset prices are deterministic. -/
  asset_zero : ∀ i ω, M.asset i 0 ω = pr i
  /-- The only state vector orthogonal to every terminal asset payoff is zero. -/
  complete : ∀ x : Ω → ℝ, (∀ i, ∑ ω, x ω * M.asset i T ω = 0) → x = 0

end Market

variable {ι Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The **deflated excess returns** of a market on `L` states up to `T`, the excess-return matrix
`z` of the superhedging theory: `z k ω = (N 0 / N T)(ω) · S_k(T)(ω) − pr k`, the deflated terminal
price of asset `k` less its initial price `pr k`. -/
noncomputable def Market.excessReturn (mk : Market ι Ω) (T : ℝ≥0)
    (pr : ι → ℝ) : ι → Ω → ℝ :=
  fun k ω ↦ mk.deflator T ω * mk.asset k T ω - pr k

/-- **A pricing measure is a martingale probability vector of the deflated excess returns.** If
`Q` prices the market up to `T` and the numéraire and the asset prices at `0` are deterministic
(`n₀` and `pr`), the masses `Q {ω}` are a member of `martingaleProbVectors` of
`Market.excessReturn`: they are nonnegative and sum to `1`, and `𝔼_Q[(N 0 / N T) S_k(T)] = pr k`
because the deflated asset is a `Q`-martingale. -/
theorem Market.IsPricingMeasure.mem_martingaleProbVectors {mk : Market ι Ω}
    {T : ℝ≥0} {Q : Measure Ω} (hQ : mk.IsPricingMeasure T Q) {n₀ : ℝ}
    (hN₀ : ∀ ω, mk.numeraire 0 ω = n₀) {pr : ι → ℝ} (hpr : ∀ k ω, mk.asset k 0 ω = pr k) :
    (fun ω ↦ Q.real {ω}) ∈ martingaleProbVectors (mk.excessReturn T pr) := by
  have := hQ.isProb
  have hsum : ∑ ω, Q.real {ω} = 1 := (sum_measureReal_singleton Finset.univ).trans (by simp)
  refine ⟨fun ω ↦ measureReal_nonneg, hsum, fun k ↦ ?_⟩
  have h : ∫ ω, mk.deflator T ω * mk.asset k T ω ∂Q = pr k :=
    hQ.integral_deflator_mul_asset_of_ae_eq hN₀ k (.of_forall (hpr k)) le_rfl
  have h1 := integral_fintype (μ := Q) (f := fun ω ↦ mk.deflator T ω * mk.asset k T ω)
    Integrable.of_finite
  simp only [smul_eq_mul] at h1
  have e : ∑ ω, Q.real {ω} * Market.excessReturn mk T pr k ω =
      (∑ ω, Q.real {ω} * (mk.deflator T ω * mk.asset k T ω)) - pr k * ∑ ω, Q.real {ω} := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp only [Market.excessReturn]; ring
  rw [e, hsum]
  linarith


variable {M : Market ι Ω} {T : ℝ≥0} {n₀ : ℝ} {pr : ι → ℝ}

omit [MeasurableSingletonClass Ω] in
/-- Any two martingale probability vectors give the same weight to every state in a
market whose terminal assets span the states. -/
theorem Market.IsFiniteComplete.martingaleProbVector_eq (hComplete : M.IsFiniteComplete T n₀ pr)
    {q q' : Ω → ℝ} (hq : q ∈ martingaleProbVectors (M.excessReturn T pr))
    (hq' : q' ∈ martingaleProbVectors (M.excessReturn T pr)) : q = q' := by
  have hprice {p : Ω → ℝ} (hp : p ∈ martingaleProbVectors (M.excessReturn T pr)) (i : ι) :
      (∑ ω, (p ω * M.deflator T ω) * M.asset i T ω) = pr i := by
    have hi := hp.2.2 i
    simp only [Market.excessReturn, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp.2.1, one_mul] at hi
    exact sub_eq_zero.mp hi
  have hdiff := hComplete.complete (fun ω ↦ (q ω - q' ω) * M.deflator T ω) fun i ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib, hprice hq i, hprice hq' i, sub_self]
  funext ω
  exact sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hdiff ω)).resolve_right (M.deflator_pos ..).ne')

/-- In a finite market with a terminal payoff span, pricing measures agree on all states. -/
theorem Market.IsFiniteComplete.pricingMeasure_eq (hComplete : M.IsFiniteComplete T n₀ pr)
    {Q Q' : Measure Ω} (hQ : M.IsPricingMeasure T Q) (hQ' : M.IsPricingMeasure T Q') :
    Q = Q' := by
  have := hQ.isProb
  have := hQ'.isProb
  have h := hComplete.martingaleProbVector_eq
    (hQ.mem_martingaleProbVectors hComplete.numeraire_zero hComplete.asset_zero)
    (hQ'.mem_martingaleProbVectors hComplete.numeraire_zero hComplete.asset_zero)
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q {ω}),
    ← ENNReal.ofReal_toReal (measure_ne_top Q' {ω})]
  exact congrArg ENNReal.ofReal (congrFun h ω)

end MathFinLib
