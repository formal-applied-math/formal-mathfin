/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Markets.Microstructure.KyleRecursion
public import MathFinLib.Markets.Microstructure.KyleSequentialModel
public import MathFinLib.Markets.Microstructure.KyleUniqueness
public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Gaussian.GaussianPairLinearLaw
public import Mathlib.Probability.CondVar

/-!
# Kyle's sequential auctions

An insider knows the value `V ~ N(p₀, σ_v²)` of an asset and trades in `N` auctions against noise
traders, whose orders `U n ~ N(0, σ_u² Δt n)` are independent of each other and of `V`. A market
maker sees only the total order flow of each auction and sets the price to the conditional
expectation of the value. Kyle (1985, Theorem 2) finds the equilibrium in which prices are linear
in the order flow and proves that it is the only one. This file proves that theorem, for auctions of
arbitrary lengths `Δt n > 0`. The coefficients are the unique solution of the difference equations
`KyleCoefficients.IsSolution`, which are the subject of
`Markets/Microstructure/KyleRecursion.lean`.

## The definitions

They are in `Markets/Microstructure/KyleSequentialModel.lean`.

* `KyleSequentialModel`: the value and the noise orders.
* `KyleSequential.IsStrategy`: the order of auction `n` is a function of the value and the past
  prices, and is square-integrable.
* `IsKyleSequentialEquilibrium`: profit maximisation and efficiency. At every auction the insider
  maximises the conditional expectation of the profits still to come, over every strategy that
  agrees with the present one so far, and every price is the conditional expectation of the value
  given the order flow up to and including that auction.
* `KyleSequential.IsAffineInFlow`: the price of an auction is affine in the order flow of that
  auction with a constant slope, and an arbitrary Borel function of the past order flow.
* `KyleSequential.IsLinearRule`: Kyle's linear rules, a special case.

Uniqueness is proved for the rules of `IsAffineInFlow`. A linear equilibrium in the usual sense has
prices that are linear in the whole order flow and orders that are linear in the value and the past
prices. Here the dependence of the price on the past is free and nothing is assumed about the form
of the strategy; both are linear in every equilibrium, as a conclusion. Uniqueness also needs the
insider's strategy to be optimal only once, before the first auction and in expectation over the
value (`KyleSequential.isKyleSequentialEquilibrium_iff_isMax`).

Whether an equilibrium with several auctions must have a price that is affine in the current order
flow is not decided here. For a single auction and the one-period definition of an equilibrium, with
optimality at every value, `kyleEquilibrium_iff` shows that the price is affine along the order
flow, almost surely.

## The argument

*From an equilibrium to the equations.* Backwards in time, suppose that from auction `n + 1` on the
orders and price moves are Kyle's. By completing the square, auction by auction, the expected profit
of a change of the order `X n`, followed by Kyle's orders, is a quadratic functional of `X n`. Its
maximality is an orthogonality relation in `L²`. Write the price move in auction `n` as
`H + λ_n (X n + U n)`, where `H` is known before the auction. Efficiency makes `H` orthogonal to the
gap `V − p_{n−1}`, and the two relations leave only `H = 0`, with `X n` a multiple of the gap. The
moments of the gap then give the equations for `λ_n` and `Σ_n`. One point needs care: Kyle's price
moves are known only almost surely, along the order flow of the given strategy, and are needed along
that of every other strategy. The two order flows have the same null sets, since each is a shift of
the noise by something that was known before.

*From the equations to an equilibrium.* The gap and the past order flow are jointly normal and
uncorrelated, so they are independent; this is efficiency, and it makes the conditional variance the
constant `Σ_n`. The same completion of the square bounds the profit of every other strategy.

## Main results

* `KyleSequential.kyleSequentialEquilibrium`: Kyle's Theorem 2, existence and uniqueness, with the
  orders, the prices, the error variances and the value function.
* `KyleSequential.isKyleSequentialEquilibrium_iff`: a strategy and a rule are an equilibrium if and
  only if the orders and price moves are Kyle's, almost surely.
* `KyleSequential.isKyleSequentialEquilibrium_iff_ae_eq`: the same in terms of the rule, which must
  be Kyle's linear rule at Lebesgue-almost every order flow.
* `KyleSequential.isKyleSequentialEquilibrium_linear_iff`: a linear rule must be Kyle's rule at
  every order flow.
* `KyleSequential.isKyleSequentialEquilibrium_iff_isMax`: it is enough that the strategy is optimal
  once, before the first auction and in expectation over the value.
* `KyleSequential.isKyleSequentialEquilibrium_one_iff`: the case of a single auction.
* `KyleSequential.isKyleSequentialEquilibrium_one_iff_exists`: for a single auction the sequential
  equilibria are, almost surely, those of the one-period model. This is not a new proof of
  `kyleEquilibrium_iff` but uses it: there the strategy is optimal at every value and the pricing
  rule is any Borel function.
* `IsKyleSequentialEquilibrium.condVar_and_condExp_profit`,
  `IsKyleSequentialEquilibrium.integral_order_sq`: the error variance, the value function and the
  insider's share of the order flow in equilibrium.
* `IsKyleSequentialEquilibrium.martingale_price`, `IsKyleSequentialEquilibrium.isPricingMeasure`: in
  equilibrium the prices are a martingale in the market maker's filtration, so the model's measure
  prices the market whose asset is the auction price.
* `KyleSequential.kyleSequentialModel_pi`: the model exists for all parameters.

## Differences from Kyle

* The strategies are square-integrable, so that the profits against a linear rule have
  expectations.
* The class of pricing rules is larger, as said above.

## References

* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985], Theorem 2. The text of the
  paper was not available to us, so the number and the wording are not checked against it.
* [U. Çetin and K. Larsen, *Is Kyle's equilibrium model stable?*][CetinLarsen2023], Theorem 2.1, for
  an equivalent form of the equations for `λ`, `β`, `α` and `Σ` with equal lengths. Their insider
  sees the past noise orders, not only the past prices, their second-order condition is
  `λ_n α_n < 1`, and they have no equation for `δ`.

## Tags

Kyle model, sequential auctions, informed trading, price impact, market microstructure, dynamic
programming, conditional expectation, MSC 91B26, JEL D82, JEL G14
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}

namespace KyleSequential

section Projection

variable {μ : Measure Ω} {m : MeasurableSpace Ω}

/-- **The first-order condition of a trader with quadratic costs.** If the order `X₀` maximises
`E[c A x − κ x²]` over the square-integrable orders `x` that are chosen with the information `m`,
then `κ ≥ 0` and `c A − 2 κ X₀` is orthogonal to all of these orders. The gain `A` need not be known
at `m`. -/
lemma orthogonal_of_isMax_quadratic [IsProbabilityMeasure μ] {A X₀ : Ω → ℝ} {c κ : ℝ}
    (hA : MemLp A 2 μ)
    (hX₀m : Measurable[m] X₀) (hX₀ : MemLp X₀ 2 μ)
    (hopt : ∀ x : Ω → ℝ, Measurable[m] x → MemLp x 2 μ →
      ∫ ω, (c * (A ω * x ω) - κ * x ω ^ 2) ∂μ ≤ ∫ ω, (c * (A ω * X₀ ω) - κ * X₀ ω ^ 2) ∂μ) :
    0 ≤ κ ∧ ∀ Z : Ω → ℝ, Measurable[m] Z → MemLp Z 2 μ →
      ∫ ω, Z ω * (c * A ω - 2 * κ * X₀ ω) ∂μ = 0 := by
  have key (Z : Ω → ℝ) (hZm : Measurable[m] Z) (hZ : MemLp Z 2 μ) (t : ℝ) :
      t * ∫ ω, Z ω * (c * A ω - 2 * κ * X₀ ω) ∂μ ≤ κ * t ^ 2 * ∫ ω, Z ω ^ 2 ∂μ := by
    have h1 := hopt (fun ω ↦ X₀ ω + t * Z ω) (hX₀m.add (hZm.const_mul t))
      (hX₀.add (hZ.const_mul t))
    have i0 : Integrable (fun ω ↦ c * (A ω * X₀ ω) - κ * X₀ ω ^ 2) μ :=
      ((hA.integrable_mul hX₀).const_mul c).sub (hX₀.integrable_sq.const_mul κ)
    have i1 : Integrable (fun ω ↦ Z ω * (c * A ω - 2 * κ * X₀ ω)) μ :=
      hZ.integrable_mul ((hA.const_mul c).sub (hX₀.const_mul (2 * κ)))
    have i2 : Integrable (fun ω ↦ Z ω ^ 2) μ := hZ.integrable_sq
    have i3 : Integrable (fun ω ↦ t * (Z ω * (c * A ω - 2 * κ * X₀ ω)) - κ * t ^ 2 * Z ω ^ 2) μ :=
      (i1.const_mul t).sub (i2.const_mul _)
    have e : ∫ ω, (c * (A ω * (X₀ ω + t * Z ω)) - κ * (X₀ ω + t * Z ω) ^ 2) ∂μ
        = ∫ ω, (c * (A ω * X₀ ω) - κ * X₀ ω ^ 2) ∂μ
          + (t * ∫ ω, Z ω * (c * A ω - 2 * κ * X₀ ω) ∂μ - κ * t ^ 2 * ∫ ω, Z ω ^ 2 ∂μ) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (i1.const_mul t) (i2.const_mul _), ← integral_add i0 i3]
      congr 1 with ω; ring
    rw [e] at h1; linarith
  have hB (Z : Ω → ℝ) (hZm : Measurable[m] Z) (hZ : MemLp Z 2 μ) :
      ∫ ω, Z ω * (c * A ω - 2 * κ * X₀ ω) ∂μ = 0 := by
    have hk := key Z hZm hZ
    set B := ∫ ω, Z ω * (c * A ω - 2 * κ * X₀ ω) ∂μ
    set K := κ * ∫ ω, Z ω ^ 2 ∂μ with hK
    have hk' (t : ℝ) : t * B ≤ K * t ^ 2 := (hk t).trans_eq (by rw [hK]; ring)
    by_contra hB
    have hB2 : 0 < B ^ 2 := by positivity
    have hpos : 0 < |K| + 1 := by positivity
    have h1 := hk' (B / (|K| + 1))
    have h2 : B / (|K| + 1) * B = B ^ 2 / (|K| + 1) := by ring
    have h3 : K * (B / (|K| + 1)) ^ 2 ≤ |K| * B ^ 2 / (|K| + 1) ^ 2 := by
      rw [div_pow, ← mul_div_assoc]
      gcongr
      exact le_abs_self K
    have h4 : |K| * B ^ 2 / (|K| + 1) ^ 2 < B ^ 2 / (|K| + 1) := by
      rw [div_lt_div_iff₀ (by positivity) hpos]
      nlinarith [mul_pos hB2 hpos]
    linarith
  refine ⟨?_, hB⟩
  have h1 := key (fun _ ↦ 1) measurable_const (memLp_const 1) 1
  rw [hB _ measurable_const (memLp_const 1)] at h1
  simpa using h1

/-- **The price before an auction is the price that the market maker plans.** Let `D` be the gap
between value and price before the auction, `L` the slope of the new price and `H` the part of the
new price that the market maker adds whatever the order flow is. The first-order condition of the
insider and the two orthogonality relations of an efficient price leave only `H = 0`, with the
order `(1 − 2aL) D / (2L(1 − aL))`. -/
lemma plannedMove_ae_eq_zero {D H X₀ : Ω → ℝ} {a L : ℝ} (ha : 0 ≤ a)
    (hDm : Measurable[m] D) (hXm : Measurable[m] X₀) (hD : MemLp D 2 μ) (hH : MemLp H 2 μ)
    (hX : MemLp X₀ 2 μ) (hκ : 0 ≤ L * (1 - a * L))
    (horth : ∀ Z : Ω → ℝ, Measurable[m] Z → MemLp Z 2 μ →
      ∫ ω, Z ω * ((1 - 2 * a * L) * (D ω - H ω) - 2 * (L * (1 - a * L)) * X₀ ω) ∂μ = 0)
    (hHD : ∫ ω, H ω * D ω ∂μ = 0) (hHH : ∫ ω, H ω ^ 2 ∂μ = -L * ∫ ω, H ω * X₀ ω ∂μ)
    (hDD : 0 < ∫ ω, D ω ^ 2 ∂μ) :
    0 < L * (1 - a * L) ∧ H =ᵐ[μ] 0 ∧
      X₀ =ᵐ[μ] fun ω ↦ (1 - 2 * a * L) / (2 * L * (1 - a * L)) * D ω := by
  set c := 1 - 2 * a * L with hc
  set κ := L * (1 - a * L) with hκdef
  have hW2 : MemLp (fun ω ↦ c * D ω - 2 * κ * X₀ ω) 2 μ :=
    (hD.const_mul c).sub (hX.const_mul (2 * κ))
  have iHD : Integrable (fun ω ↦ H ω * D ω) μ := hH.integrable_mul hD
  have iHX : Integrable (fun ω ↦ H ω * X₀ ω) μ := hH.integrable_mul hX
  -- the orthogonality relation, with the unknown `H` on the right
  have hZ (Z : Ω → ℝ) (hZm : Measurable[m] Z) (hZ2 : MemLp Z 2 μ) :
      ∫ ω, Z ω * (c * D ω - 2 * κ * X₀ ω) ∂μ = c * ∫ ω, Z ω * H ω ∂μ := by
    have i1 : Integrable (fun ω ↦ Z ω * (c * (D ω - H ω) - 2 * κ * X₀ ω)) μ :=
      hZ2.integrable_mul (((hD.sub hH).const_mul c).sub (hX.const_mul (2 * κ)))
    have i2 : Integrable (fun ω ↦ Z ω * H ω) μ := hZ2.integrable_mul hH
    rw [← integral_const_mul, ← zero_add (∫ ω, c * (Z ω * H ω) ∂μ), ← horth Z hZm hZ2,
      ← integral_add i1 (i2.const_mul c)]
    congr 1 with ω; ring
  have hDH : ∫ ω, D ω * H ω ∂μ = 0 := by rw [← hHD]; simp only [mul_comm]
  have hpos : 0 < κ := by
    refine lt_of_le_of_ne hκ fun h0 ↦ ?_
    have hc0 : c ≠ 0 := by
      rcases mul_eq_zero.1 (hκdef.symm.trans h0.symm) with h1 | h1
      · rw [hc, h1]; norm_num
      · have : c = -1 := by rw [hc]; linarith
        rw [this]; norm_num
    have h1 := hZ D hDm hD
    rw [hDH, mul_zero, ← h0] at h1
    have h2 : ∫ ω, D ω * (c * D ω - 2 * 0 * X₀ ω) ∂μ = c * ∫ ω, D ω ^ 2 ∂μ := by
      rw [← integral_const_mul]; congr 1 with ω; ring
    rw [h2] at h1
    exact hDD.ne' ((mul_eq_zero.1 h1).resolve_left hc0)
  have hL : 0 < L := by
    by_contra! h1
    nlinarith [mul_nonneg ha (neg_nonneg.2 h1)]
  have hr : 0 < 1 - a * L := (pos_iff_pos_of_mul_pos hpos).1 hL
  -- the distance of `W = c D − 2 κ X₀` from `2 (1 − a L) H`
  set r := 1 - a * L with hrdef
  have hWH : ∫ ω, (c * D ω - 2 * κ * X₀ ω) * H ω ∂μ = 2 * r * ∫ ω, H ω ^ 2 ∂μ := by
    have : ∫ ω, (c * D ω - 2 * κ * X₀ ω) * H ω ∂μ
        = c * ∫ ω, H ω * D ω ∂μ - 2 * κ * ∫ ω, H ω * X₀ ω ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (iHD.const_mul c) (iHX.const_mul _)]
      congr 1 with ω; ring
    rw [this, hHD, hHH, hκdef]; ring
  have hWW : ∫ ω, (c * D ω - 2 * κ * X₀ ω) ^ 2 ∂μ = 2 * r * c * ∫ ω, H ω ^ 2 ∂μ := by
    have := hZ (fun ω ↦ c * D ω - 2 * κ * X₀ ω)
      ((hDm.const_mul c).sub (hXm.const_mul (2 * κ))) hW2
    simp only [sq]
    rw [this, hWH]; simp only [sq]; ring
  have hdist : ∫ ω, (c * D ω - 2 * κ * X₀ ω - 2 * r * H ω) ^ 2 ∂μ
      = -(2 * r) * ∫ ω, H ω ^ 2 ∂μ := by
    have i1 : Integrable (fun ω ↦ (c * D ω - 2 * κ * X₀ ω) ^ 2) μ := hW2.integrable_sq
    have i2 : Integrable (fun ω ↦ (c * D ω - 2 * κ * X₀ ω) * H ω) μ := hW2.integrable_mul hH
    have i3 : Integrable (fun ω ↦ H ω ^ 2) μ := hH.integrable_sq
    have i4 : Integrable (fun ω ↦ (c * D ω - 2 * κ * X₀ ω) ^ 2
        - 4 * r * ((c * D ω - 2 * κ * X₀ ω) * H ω)) μ := i1.sub (i2.const_mul _)
    have : ∫ ω, (c * D ω - 2 * κ * X₀ ω - 2 * r * H ω) ^ 2 ∂μ
        = ∫ ω, (c * D ω - 2 * κ * X₀ ω) ^ 2 ∂μ
          - 4 * r * ∫ ω, (c * D ω - 2 * κ * X₀ ω) * H ω ∂μ + 4 * r ^ 2 * ∫ ω, H ω ^ 2 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _),
        ← integral_add i4 (i3.const_mul _)]
      congr 1 with ω; ring
    rw [this, hWW, hWH, show c = 2 * r - 1 by rw [hc, hrdef]; ring]; ring
  have hH0 : ∫ ω, H ω ^ 2 ∂μ = 0 := by
    have h1 : 0 ≤ ∫ ω, H ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ ω, (c * D ω - 2 * κ * X₀ ω - 2 * r * H ω) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hdist] at h2
    nlinarith
  have hHae : H =ᵐ[μ] 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hH.integrable_sq).1 hH0
    filter_upwards [this] with ω h1
    simpa using h1
  have hWae : ∀ᵐ ω ∂μ, c * D ω - 2 * κ * X₀ ω = 0 := by
    rw [hH0, mul_zero] at hWW
    have := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hW2.integrable_sq).1 hWW
    filter_upwards [this] with ω h1
    simpa using h1
  refine ⟨hpos, hHae, ?_⟩
  filter_upwards [hWae] with ω h1
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  rw [hκdef] at h1
  linarith

end Projection

section Model

variable {μ : Measure Ω} {V : Ω → ℝ} {U X : Fin N → Ω → ℝ} {p₀ σ_v σ_u : ℝ} {Δt : Fin N → ℝ}
  {P : Fin N → (Fin N → ℝ) → ℝ}

variable (h : KyleSequentialModel μ V U p₀ σ_v σ_u Δt)

include h

/-- The order flow never reveals the value: the gap between value and price is not zero. -/
private lemma integral_gap_sq_pos (hP : IsAffineInFlow P)
    (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n)) (j : Fin (N + 1))
    (hS : MemLp (price p₀ P (X + U) j) 2 μ) :
    0 < ∫ ω, (V ω - price p₀ P (X + U) j ω) ^ 2 ∂μ := by
  have := h.isProbabilityMeasure
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (h.memLp_value.sub hS).integrable_sq).1 h0.symm
  let c : Fin N → (Fin N → ℝ) → ℝ := fun k y ↦ y k
  have hB : MeasurableSet {w : ℝ × (Fin N → ℝ) | w.1 = price p₀ P c j w.2} :=
    measurableSet_eq_fun measurable_fst ((measurable_price_coord hP _).comp measurable_snd)
  have h2 : ∀ᵐ ω ∂μ, (V ω, fun k ↦ (X + U) k ω) ∈
      {w : ℝ × (Fin N → ℝ) | w.1 = price p₀ P c j w.2} := by
    filter_upwards [h1] with ω h1
    have h3 : V ω - price p₀ P (X + U) j ω = 0 := by simpa using h1
    rw [price_eq_coord] at h3
    exact sub_eq_zero.1 h3
  -- two different values would both be the price at almost every order flow
  have h3 := Measure.ae_ae_of_ae_prod ((h.ae_value_flow_iff hX hB).1 h2)
  obtain ⟨v, hv⟩ := h3.exists
  obtain ⟨v', hv', hne⟩ := (h3.and (compl_mem_ae_iff.2 (measure_singleton v))).exists
  obtain ⟨y, h4, h5⟩ := (hv.and hv').exists
  exact hne (h5.trans h4.symm)

/-- The gap between the value and its conditional expectation is orthogonal to what is known. -/
private lemma integral_mul_gap {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {S f : Ω → ℝ}
    (hS : S =ᵐ[μ] μ[V | m]) (hf : Measurable[m] f) (hf2 : MemLp f 2 μ) :
    ∫ ω, f ω * (V ω - S ω) ∂μ = 0 := by
  have := h.isProbabilityMeasure
  have i1 : Integrable (fun ω ↦ f ω * V ω) μ := hf2.integrable_mul (h.memLp_value)
  have i2 : Integrable (fun ω ↦ f ω * (μ[V | m]) ω) μ :=
    hf2.integrable_mul (h.memLp_value.condExp one_le_two)
  have h1 : ∫ ω, f ω * (V ω - S ω) ∂μ = ∫ ω, (f ω * V ω - f ω * (μ[V | m]) ω) ∂μ :=
    integral_congr_ae (hS.mono fun ω h1 ↦ by simp only [h1]; ring)
  rw [h1, integral_sub i1 i2, integral_mul_condExp_of_integrable hm
    (h.memLp_value.integrable one_le_two) hf i1, sub_self]

omit h in
private lemma flowInfo_zero {Y : Fin N → Ω → ℝ} : flowInfo Y 0 = ⊥ := by
  simp [flowInfo, cylinderEvents]

/-- The prices are efficient at date `0` too. -/
private lemma efficient_all
    (heff : ∀ n : Fin N, price p₀ P (X + U) n.succ =ᵐ[μ] μ[V | flowInfo (X + U) n.succ])
    (j : Fin (N + 1)) : price p₀ P (X + U) j =ᵐ[μ] μ[V | flowInfo (X + U) j] := by
  have := h.isProbabilityMeasure
  cases j using Fin.cases with
  | zero => rw [flowInfo_zero, condExp_bot, h.mean_v]; rfl
  | succ n => exact heff n

/-- **One step of the backward induction.** Suppose that after auction `n` the price moves by
`lam k` times the order flow and the insider orders `b k` times the gap, as in Kyle's equations. If
the strategy maximises the expected profit and the prices are efficient, the same holds in auction
`n`, with the second-order condition. -/
private lemma equilibrium_step (hP : IsAffineInFlow P) {lam : Fin N → ℝ}
    {g : ∀ n : Fin N, (Set.Iio n → ℝ) → ℝ} (hgm : ∀ n, Measurable (g n))
    (hg : ∀ n y, P n y = g n (fun k ↦ y k) + lam n * y n) (hX : IsStrategy μ V U p₀ P X)
    (hopt : ∀ X' : Fin N → Ω → ℝ, IsStrategy μ V U p₀ P X' →
      ∫ ω, ∑ k, (V ω - price p₀ P (X' + U) k.succ ω) * X' k ω ∂μ
        ≤ ∫ ω, ∑ k, (V ω - price p₀ P (X + U) k.succ ω) * X k ω ∂μ)
    (heff : ∀ n : Fin N, price p₀ P (X + U) n.succ =ᵐ[μ] μ[V | flowInfo (X + U) n.succ])
    {α δ : Fin (N + 1) → ℝ} {b : Fin N → ℝ} (hα : α (Fin.last N) = 0)
    (hδ : δ (Fin.last N) = 0) {n : Fin N} (hα0 : 0 ≤ α n.succ)
    (hs : ∀ k : Fin N, n.succ ≤ k.castSucc → 0 < lam k * (1 - α k.succ * lam k) ∧
      α k.castSucc = 1 / (4 * lam k * (1 - α k.succ * lam k)) ∧
      b k = (1 - 2 * α k.succ * lam k) / (2 * lam k * (1 - α k.succ * lam k)) ∧
      δ k.castSucc = δ k.succ + α k.succ * lam k ^ 2 * σ_u ^ 2 * Δt k)
    (hrec : ∀ k : Fin N, n.succ ≤ k.castSucc → price p₀ P (X + U) k.succ =ᵐ[μ]
      fun ω ↦ price p₀ P (X + U) k.castSucc ω + lam k * (X k ω + U k ω))
    (hb : ∀ k : Fin N, n.succ ≤ k.castSucc →
      X k =ᵐ[μ] fun ω ↦ b k * (V ω - price p₀ P (X + U) k.castSucc ω)) :
    0 < lam n * (1 - α n.succ * lam n) ∧
      (price p₀ P (X + U) n.succ =ᵐ[μ]
        fun ω ↦ price p₀ P (X + U) n.castSucc ω + lam n * (X n ω + U n ω)) ∧
      X n =ᵐ[μ] fun ω ↦ (1 - 2 * α n.succ * lam n) / (2 * lam n * (1 - α n.succ * lam n)) *
        (V ω - price p₀ P (X + U) n.castSucc ω) := by
  have := h.isProbabilityMeasure
  have hXm := measurable_fullInfo hP fun k ↦ (hX k).1
  have heff' := efficient_all h heff
  have hV := h.memLp_value
  have hS2 (j : Fin (N + 1)) : MemLp (price p₀ P (X + U) j) 2 μ :=
    (memLp_congr_ae (heff' j)).2 (hV.condExp one_le_two)
  set S := price p₀ P (X + U) with hSdef
  set L := lam n
  set a := α n.succ
  -- the planned part of the new price, and its distance `H` from the old price
  let G : Ω → ℝ := fun ω ↦ g n fun k ↦ (X + U) k ω
  let D : Ω → ℝ := fun ω ↦ V ω - S n.castSucc ω
  let H : Ω → ℝ := fun ω ↦ G ω - S n.castSucc ω
  have hSn (ω : Ω) : S n.succ ω = G ω + L * (X n ω + U n ω) := hg n _
  have hG2 : MemLp G 2 μ := (memLp_congr_ae (.of_forall fun ω ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, hSn]; ring)).2
      ((hS2 n.succ).sub (((hX n).2.add (h.memLp_noise n)).const_mul L))
  have hGm {m : MeasurableSpace Ω} (hm : ∀ k < n, Measurable[m] ((X + U) k)) : Measurable[m] G :=
    (hgm n).comp (measurable_pi_iff.2 fun k ↦ hm k k.2)
  have hGfull : Measurable[fullInfo V U n.castSucc] G := hGm fun k hk ↦
    measurable_flow_fullInfo hXm (Fin.castSucc_lt_castSucc_iff.2 hk)
  have hD2 : MemLp D 2 μ := hV.sub (hS2 _)
  have hH2 : MemLp H 2 μ := hG2.sub (hS2 _)
  have hSfull := measurable_price_fullInfo (p₀ := p₀) hP hXm
  have hAfull : Measurable[fullInfo V U n.castSucc] fun ω ↦ D ω - H ω :=
    ((measurable_value_fullInfo _).sub (hSfull _)).sub (hGfull.sub (hSfull _))
  -- the profit of a strategy that agrees with `X` before `n` and follows the feedback after `n`
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ Z : Fin N → Ω → ℝ, IsStrategy μ V U p₀ P Z →
      (∀ k < n, Z k = X k) → (∀ j, MemLp (price p₀ P (Z + U) j) 2 μ) →
      (∀ k : Fin N, n.succ ≤ k.castSucc →
        Z k =ᵐ[μ] fun ω ↦ b k * (V ω - price p₀ P (Z + U) k.castSucc ω)) →
      ∫ ω, ∑ k, (V ω - price p₀ P (Z + U) k.succ ω) * Z k ω ∂μ
        = K + ∫ ω, ((1 - 2 * a * L) * ((D ω - H ω) * Z n ω) - L * (1 - a * L) * Z n ω ^ 2) ∂μ := by
    refine ⟨∫ ω, ∑ k with k < n, (V ω - S k.succ ω) * X k ω ∂μ
      + ∫ ω, (a * (D ω - H ω) ^ 2 + δ n.succ + a * L ^ 2 * U n ω ^ 2) ∂μ, fun Z hZ hZX hZ2 hZb ↦ ?_⟩
    have hZm := measurable_fullInfo hP fun k ↦ (hZ k).1
    have hZS := measurable_price_fullInfo (p₀ := p₀) hP hZm
    have e1 (k : Fin N) (hk : k < n) : price p₀ P (Z + U) k.succ = S k.succ :=
      hP.price_congr fun j hj ↦ by
        rw [Pi.add_apply, Pi.add_apply, hZX j ((Fin.castSucc_lt_succ_iff.1 hj).trans_lt hk)]
    have e2 (ω : Ω) : price p₀ P (Z + U) n.succ ω = G ω + L * (Z n ω + U n ω) := by
      refine (hg n _).trans ?_
      congr 2
      funext k
      rw [Pi.add_apply, Pi.add_apply, hZX k k.2]
      rfl
    have hDn : MemLp (fun ω ↦ V ω - price p₀ P (Z + U) n.succ ω) 2 μ := hV.sub (hZ2 _)
    have hval := (h.condExp_profit (D := fun j ω ↦ V ω - price p₀ P (Z + U) j ω) (L := lam)
      hα hδ hZm (fun k ↦ (hZ k).2) (fun j ↦ (measurable_value_fullInfo j).sub (hZS j)) hDn hs
      fun k hk ↦ (h.price_step_transfer hP hXm hZm (hrec k hk)).mono fun ω h1 ↦ by
        simp only [h1]; ring).2 hZb
    have hint : ∫ ω, ∑ k with n.succ ≤ k.castSucc, (V ω - price p₀ P (Z + U) k.succ ω) * Z k ω ∂μ
        = ∫ ω, (a * (V ω - price p₀ P (Z + U) n.succ ω) ^ 2 + δ n.succ) ∂μ := by
      rw [← integral_condExp (h.fullInfo_le n.succ)]
      exact integral_congr_ae hval
    have hterm (k : Fin N) :
        Integrable (fun ω ↦ (V ω - price p₀ P (Z + U) k.succ ω) * Z k ω) μ :=
      (hV.sub (hZ2 _)).integrable_mul (hZ k).2
    have iF : Integrable (fun ω ↦ ∑ k with k < n, (V ω - S k.succ ω) * X k ω) μ :=
      integrable_finsetSum _ fun k _ ↦ (hV.sub (hS2 _)).integrable_mul (hX k).2
    have iT : Integrable (fun ω ↦
        ∑ k with n.succ ≤ k.castSucc, (V ω - price p₀ P (Z + U) k.succ ω) * Z k ω) μ :=
      integrable_finsetSum _ fun k _ ↦ hterm k
    have iV : Integrable (fun ω ↦ a * (V ω - price p₀ P (Z + U) n.succ ω) ^ 2 + δ n.succ) μ :=
      (hDn.integrable_sq.const_mul a).add (integrable_const _)
    have hAH : MemLp (fun ω ↦ D ω - H ω) 2 μ := hD2.sub hH2
    have iA : Integrable (fun ω ↦ a * (D ω - H ω) ^ 2 + δ n.succ + a * L ^ 2 * U n ω ^ 2) μ :=
      ((hAH.integrable_sq.const_mul a).add (integrable_const _)).add
        ((h.memLp_noise n).integrable_sq.const_mul _)
    have iQ : Integrable (fun ω ↦ (1 - 2 * a * L) * ((D ω - H ω) * Z n ω)
        - L * (1 - a * L) * Z n ω ^ 2) μ :=
      ((hAH.integrable_mul (hZ n).2).const_mul _).sub ((hZ n).2.integrable_sq.const_mul _)
    let C : Ω → ℝ := fun ω ↦ -L * Z n ω - 2 * a * L * (D ω - H ω - L * Z n ω)
    have hC0 : ∫ ω, C ω * U n ω ∂μ = 0 := h.integral_mul_noise
      (((hZm n).const_mul _).sub ((hAfull.sub ((hZm n).const_mul _)).const_mul _))
    have hC2 : MemLp C 2 μ :=
      ((hZ n).2.const_mul _).sub ((hAH.sub ((hZ n).2.const_mul _)).const_mul _)
    have iC : Integrable (fun ω ↦ C ω * U n ω) μ := hC2.integrable_mul (h.memLp_noise n)
    have iAQ : Integrable (fun ω ↦ (a * (D ω - H ω) ^ 2 + δ n.succ + a * L ^ 2 * U n ω ^ 2)
        + ((1 - 2 * a * L) * ((D ω - H ω) * Z n ω) - L * (1 - a * L) * Z n ω ^ 2)) μ := iA.add iQ
    have iTV : Integrable (fun ω ↦ (V ω - price p₀ P (Z + U) n.succ ω) * Z n ω
        + ∑ k with n.succ ≤ k.castSucc, (V ω - price p₀ P (Z + U) k.succ ω) * Z k ω) μ :=
      (hterm n).add iT
    have hsum (ω : Ω) : ∑ k, (V ω - price p₀ P (Z + U) k.succ ω) * Z k ω
        = ∑ k with k < n, (V ω - S k.succ ω) * X k ω
          + ((V ω - price p₀ P (Z + U) n.succ ω) * Z n ω
            + ∑ k with n.succ ≤ k.castSucc, (V ω - price p₀ P (Z + U) k.succ ω) * Z k ω) := by
      have hsplit (f : Fin N → ℝ) :
          ∑ k, f k = ∑ k with k < n, f k + (f n + ∑ k with n.succ ≤ k.castSucc, f k) := by
        simp only [Fin.succ_le_castSucc_iff]
        rw [filter_lt_eq_Ioi, add_sum_Ioi_eq_sum_Ici, ← filter_le_eq_Ici,
          ← sum_filter_add_sum_filter_not univ (· < n)]
        simp only [not_lt]
      rw [hsplit]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have hk' : k < n := (mem_filter.1 hk).2
      rw [e1 k hk', hZX k hk']
    simp only [hsum]
    rw [integral_add iF iTV, integral_add (hterm n) iT, hint, ← integral_add (hterm n) iV,
      add_assoc, ← integral_add iA iQ]
    congr 1
    refine Eq.trans ?_ (add_zero _)
    rw [← hC0, ← integral_add iAQ iC]
    congr 1 with ω
    rw [e2]
    simp only [C, D, H]
    ring
  -- every order `x` that uses the insider's information at `n` can be tried
  have htry (x : Ω → ℝ) (hx : Measurable[insiderInfo V S n] x) (hx2 : MemLp x 2 μ) :
      ∫ ω, ((1 - 2 * a * L) * ((D ω - H ω) * x ω) - L * (1 - a * L) * x ω ^ 2) ∂μ
        ≤ ∫ ω, ((1 - 2 * a * L) * ((D ω - H ω) * X n ω) - L * (1 - a * L) * X n ω ^ 2) ∂μ := by
    obtain ⟨Z, hZ⟩ := hP.exists_feedback (p₀ := p₀) U fun k s ↦
      if k < n then X k else if k = n then x else fun ω ↦ b k * (V ω - s ω)
    have hZX (k : Fin N) (hk : k < n) : Z k = X k := by rw [hZ k, ite_eq_left hk]
    have hZn : Z n = x := by rw [hZ n, ite_eq_right (lt_irrefl n), ite_eq_left rfl]
    have hZb (k : Fin N) (hk : n < k) :
        Z k = fun ω ↦ b k * (V ω - price p₀ P (Z + U) k.castSucc ω) := by
      conv_lhs => rw [hZ k, ite_eq_right hk.not_gt, ite_eq_right hk.ne']
    have hinfo (k : Fin N) (hk : k ≤ n) : insiderInfo V (price p₀ P (Z + U)) k
        = insiderInfo V S k := hP.insiderInfo_congr fun j hj ↦ hZX j (hj.trans_le hk)
    have hZm1 (k : Fin N) : Measurable[insiderInfo V (price p₀ P (Z + U)) k] (Z k) := by
      rcases lt_trichotomy k n with hk | rfl | hk
      · rw [hinfo k hk.le, hZX k hk]; exact (hX k).1
      · rw [hinfo k le_rfl, hZn]; exact hx
      · have h1 : Measurable[insiderInfo V (price p₀ P (Z + U)) k]
            fun ω ↦ b k * (V ω - price p₀ P (Z + U) k.castSucc ω) :=
          ((measurable_insiderInfo k).sub (measurable_price_insiderInfo k)).const_mul _
        rwa [← hZb k hk] at h1
    have hZm := measurable_fullInfo hP hZm1
    have hSle (j : Fin (N + 1)) (hj : j ≤ n.castSucc) : price p₀ P (Z + U) j = S j :=
      hP.price_congr fun k hk ↦ by
        rw [Pi.add_apply, Pi.add_apply, hZX k (Fin.castSucc_lt_castSucc_iff.1 (hk.trans_le hj))]
    have hZS2 (j : Fin (N + 1)) : MemLp (price p₀ P (Z + U) j) 2 μ := by
      induction j using Fin.induction with
      | zero => exact memLp_const _
      | succ k ih =>
        rcases lt_trichotomy k n with hk | rfl | hk
        · rw [hSle k.succ (Fin.succ_le_castSucc_iff.2 hk)]; exact hS2 _
        · refine (memLp_congr_ae (.of_forall fun ω ↦ (hg k _).trans ?_)).2
            (hG2.add ((hx2.add (h.memLp_noise k)).const_mul L))
          simp only [Pi.add_apply, G, hZn]
          congr 2
          funext j
          rw [hZX j j.2]
        · refine (memLp_congr_ae (h.price_step_transfer hP hXm hZm
            (hrec k (Fin.succ_le_castSucc_iff.2 hk)))).2 (ih.add ((MemLp.add ?_
              (h.memLp_noise k)).const_mul (lam k)))
          rw [hZb k hk]; exact (hV.sub ih).const_mul _
    have hZstrat : IsStrategy μ V U p₀ P Z := fun k ↦ ⟨hZm1 k, by
      rcases lt_trichotomy k n with hk | rfl | hk
      · rw [hZX k hk]; exact (hX k).2
      · rw [hZn]; exact hx2
      · rw [hZb k hk]; exact (hV.sub (hZS2 _)).const_mul _⟩
    have h1 := hopt Z hZstrat
    rw [hK Z hZstrat hZX hZS2 fun k hk ↦
        .of_forall fun ω ↦ congrFun (hZb k (Fin.succ_le_castSucc_iff.1 hk)) ω,
      hK X hX (fun _ _ ↦ rfl) hS2 hb, hZn] at h1
    exact le_of_add_le_add_left h1
  have hle : insiderInfo V S n ≤ mΩ := (hX.insiderInfo_le hP n).trans (h.fullInfo_le _)
  obtain ⟨hκ, horth⟩ := orthogonal_of_isMax_quadratic (hD2.sub hH2) (hX n).1 (hX n).2 htry
  -- the two orthogonality relations of the market maker
  have hflow (j : Fin (N + 1)) := (flowInfo_le_fullInfo hXm j).trans (h.fullInfo_le j)
  have hHflow : Measurable[flowInfo (X + U) n.castSucc] H :=
    (hGm fun k hk ↦ measurable_flowInfo (Fin.castSucc_lt_castSucc_iff.2 hk)).sub
      (hP.measurable_price fun k hk ↦ measurable_flowInfo hk)
  have hHD : ∫ ω, H ω * D ω ∂μ = 0 := integral_mul_gap h (hflow _) (heff' _) hHflow hH2
  have hHH : ∫ ω, H ω ^ 2 ∂μ = -L * ∫ ω, H ω * X n ω ∂μ := by
    have h1 := integral_mul_gap h (hflow n.succ) (heff' n.succ)
      (hHflow.mono (flowInfo_mono Fin.castSucc_lt_succ.le) le_rfl) hH2
    have h2 : ∫ ω, H ω * U n ω ∂μ = 0 := h.integral_mul_noise (hGfull.sub (hSfull _))
    have i1 : Integrable (fun ω ↦ H ω * D ω) μ := hH2.integrable_mul hD2
    have i2 : Integrable (fun ω ↦ H ω ^ 2) μ := hH2.integrable_sq
    have i3 : Integrable (fun ω ↦ H ω * X n ω) μ := hH2.integrable_mul (hX n).2
    have i4 : Integrable (fun ω ↦ H ω * U n ω) μ := hH2.integrable_mul (h.memLp_noise n)
    have i12 : Integrable (fun ω ↦ H ω * D ω - H ω ^ 2) μ := i1.sub i2
    have i34 : Integrable (fun ω ↦ L * (H ω * X n ω) + L * (H ω * U n ω)) μ :=
      (i3.const_mul L).add (i4.const_mul L)
    have h3 : ∫ ω, H ω * (V ω - S n.succ ω) ∂μ = ∫ ω, H ω * D ω ∂μ - ∫ ω, H ω ^ 2 ∂μ
        - (L * ∫ ω, H ω * X n ω ∂μ + L * ∫ ω, H ω * U n ω ∂μ) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2,
        ← integral_add (i3.const_mul L) (i4.const_mul L), ← integral_sub i12 i34]
      congr 1 with ω
      rw [hSn]; simp only [D, H]; ring
    rw [h1, hHD, h2] at h3
    linarith
  obtain ⟨hpos, hH0, hXn⟩ := plannedMove_ae_eq_zero hα0
    ((measurable_insiderInfo n).sub (measurable_price_insiderInfo n)) (hX n).1 hD2 hH2 (hX n).2 hκ
    horth hHD hHH (integral_gap_sq_pos h hP hXm _ (hS2 _))
  refine ⟨hpos, ?_, hXn⟩
  filter_upwards [hH0] with ω h1
  have h2 : G ω - S n.castSucc ω = 0 := h1
  rw [hSn]; linarith

/-- A quadratic form in the gap before auction `n` and the noise of auction `n`. -/
private lemma integral_quadratic {D : Ω → ℝ} {n : Fin N}
    (hD : Measurable[fullInfo V U n.castSucc] D) (hD2 : MemLp D 2 μ) (p q r : ℝ) :
    ∫ ω, (p * D ω ^ 2 + q * (D ω * U n ω) + r * U n ω ^ 2) ∂μ
      = p * ∫ ω, D ω ^ 2 ∂μ + r * (σ_u ^ 2 * Δt n) := by
  have hU := h.memLp_noise n
  have i1 : Integrable (fun ω ↦ p * D ω ^ 2) μ := hD2.integrable_sq.const_mul p
  have i2 : Integrable (fun ω ↦ q * (D ω * U n ω)) μ := (hD2.integrable_mul hU).const_mul q
  have i3 : Integrable (fun ω ↦ r * U n ω ^ 2) μ := hU.integrable_sq.const_mul r
  have i12 : Integrable (fun ω ↦ p * D ω ^ 2 + q * (D ω * U n ω)) μ := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, h.integral_mul_noise hD, h.integral_noise_sq]
  ring

/-- The second moments of the new gap `D' = D − L (b D + u)`: its covariance with the order flow
`b D + u`, and its variance. -/
private lemma moment_step {D D' X₀ : Ω → ℝ} {n : Fin N} {L b : ℝ}
    (hD : Measurable[fullInfo V U n.castSucc] D) (hD2 : MemLp D 2 μ)
    (hX₀ : X₀ =ᵐ[μ] fun ω ↦ b * D ω) (hD' : D' =ᵐ[μ] fun ω ↦ D ω - L * (X₀ ω + U n ω)) :
    ∫ ω, D' ω * (X₀ ω + U n ω) ∂μ
        = (1 - L * b) * b * ∫ ω, D ω ^ 2 ∂μ - L * (σ_u ^ 2 * Δt n) ∧
      ∫ ω, D' ω ^ 2 ∂μ = (1 - L * b) ^ 2 * ∫ ω, D ω ^ 2 ∂μ + L ^ 2 * (σ_u ^ 2 * Δt n) := by
  constructor
  · rw [sub_eq_add_neg, ← neg_mul, ← integral_quadratic h hD hD2 _ (1 - 2 * L * b)]
    refine integral_congr_ae ?_
    filter_upwards [hX₀, hD'] with ω h1 h2
    rw [h2, h1]; ring
  · rw [← integral_quadratic h hD hD2 _ (-2 * L * (1 - L * b))]
    refine integral_congr_ae ?_
    filter_upwards [hX₀, hD'] with ω h1 h2
    rw [h2, h1]; ring

/-- **Uniqueness.** Let a strategy maximise the expected profit at the start, against an efficient
price that is affine in the current order flow. Then there is a solution `c` of the difference
equations such that, almost surely in every auction, the insider orders `β_n Δt_n (V − p_{n−1})` and
the price moves by `λ_n` times the order flow. -/
theorem exists_isSolution_of_isMax (hP : IsAffineInFlow P) (hX : IsStrategy μ V U p₀ P X)
    (hopt : ∀ X' : Fin N → Ω → ℝ, IsStrategy μ V U p₀ P X' →
      ∫ ω, ∑ k, (V ω - price p₀ P (X' + U) k.succ ω) * X' k ω ∂μ
        ≤ ∫ ω, ∑ k, (V ω - price p₀ P (X + U) k.succ ω) * X k ω ∂μ)
    (heff : ∀ n : Fin N, price p₀ P (X + U) n.succ =ᵐ[μ] μ[V | flowInfo (X + U) n.succ]) :
    ∃ c : KyleCoefficients N, c.IsSolution σ_v σ_u Δt ∧ ∀ n : Fin N,
      (X n =ᵐ[μ] fun ω ↦ c.β n * Δt n * (V ω - price p₀ P (X + U) n.castSucc ω)) ∧
      price p₀ P (X + U) n.succ =ᵐ[μ]
        fun ω ↦ price p₀ P (X + U) n.castSucc ω + c.lam n * (X n ω + U n ω) := by
  have := h.isProbabilityMeasure
  obtain ⟨lam, g, hgm, hg⟩ := id hP
  let α : Fin (N + 1) → ℝ := Fin.reverseInduction (motive := fun _ ↦ ℝ) 0
    fun n a ↦ 1 / (4 * lam n * (1 - a * lam n))
  let δ : Fin (N + 1) → ℝ := Fin.reverseInduction (motive := fun _ ↦ ℝ) 0
    fun n d ↦ d + α n.succ * lam n ^ 2 * σ_u ^ 2 * Δt n
  let b : Fin N → ℝ := fun n ↦
    (1 - 2 * α n.succ * lam n) / (2 * lam n * (1 - α n.succ * lam n))
  have hα : α (Fin.last N) = 0 := Fin.reverseInduction_last
  have hδ : δ (Fin.last N) = 0 := Fin.reverseInduction_last
  have hα' (n : Fin N) : α n.castSucc = 1 / (4 * lam n * (1 - α n.succ * lam n)) :=
    Fin.reverseInduction_castSucc _
  have hδ' (n : Fin N) : δ n.castSucc = δ n.succ + α n.succ * lam n ^ 2 * σ_u ^ 2 * Δt n :=
    Fin.reverseInduction_castSucc _
  have claim (j : Fin (N + 1)) : 0 ≤ α j ∧ ∀ k : Fin N, j ≤ k.castSucc →
      0 < lam k * (1 - α k.succ * lam k) ∧
      (price p₀ P (X + U) k.succ =ᵐ[μ]
        fun ω ↦ price p₀ P (X + U) k.castSucc ω + lam k * (X k ω + U k ω)) ∧
      X k =ᵐ[μ] fun ω ↦ b k * (V ω - price p₀ P (X + U) k.castSucc ω) := by
    induction j using Fin.reverseInduction with
    | last => exact ⟨hα.ge, fun k hk ↦ absurd hk (Fin.castSucc_lt_last k).not_ge⟩
    | cast n ih =>
      have hn := equilibrium_step h hP hgm hg hX hopt heff hα hδ ih.1
        (fun k hk ↦ ⟨(ih.2 k hk).1, hα' k, rfl, hδ' k⟩) (fun k hk ↦ (ih.2 k hk).2.1)
        fun k hk ↦ (ih.2 k hk).2.2
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [hα', mul_assoc]
        exact div_nonneg zero_le_one (mul_nonneg (by norm_num) hn.1.le)
      · rcases (Fin.castSucc_le_castSucc_iff.1 hk).eq_or_lt with rfl | hlt
        · exact hn
        · exact ih.2 k (Fin.succ_le_castSucc_iff.2 hlt)
  have hall (k : Fin N) := (claim 0).2 k (Fin.zero_le _)
  have hXm := measurable_fullInfo hP fun k ↦ (hX k).1
  have heff' := efficient_all h heff
  have hS2 (j : Fin (N + 1)) : MemLp (price p₀ P (X + U) j) 2 μ :=
    (memLp_congr_ae (heff' j)).2 (h.memLp_value.condExp one_le_two)
  let e : Fin (N + 1) → ℝ := fun j ↦ ∫ ω, (V ω - price p₀ P (X + U) j ω) ^ 2 ∂μ
  have hmom (n : Fin N) := moment_step h
    (D := fun ω ↦ V ω - price p₀ P (X + U) n.castSucc ω)
    (D' := fun ω ↦ V ω - price p₀ P (X + U) n.succ ω) (L := lam n)
    ((measurable_value_fullInfo _).sub (measurable_price_fullInfo hP hXm _))
    (h.memLp_value.sub (hS2 _)) (hall n).2.2
    ((hall n).2.1.mono fun ω h1 ↦ by simp only [h1]; ring)
  have horth (n : Fin N) :
      ∫ ω, (V ω - price p₀ P (X + U) n.succ ω) * (X n ω + U n ω) ∂μ = 0 := by
    rw [← integral_mul_gap h ((flowInfo_le_fullInfo hXm n.succ).trans (h.fullInfo_le _))
      (heff n) (measurable_flowInfo (Y := X + U) (Fin.castSucc_lt_succ (i := n)))
      ((hX n).2.add (h.memLp_noise n))]
    simp only [mul_comm]; rfl
  have hu := h.σ_u_pos
  have hΔ (n : Fin N) := (h.Δt_pos n).ne'
  -- the regression of the value on the order flow
  have hreg (n : Fin N) : lam n * (σ_u ^ 2 * Δt n) = (1 - lam n * b n) * b n * e n.castSucc := by
    have h1 := (hmom n).1
    rw [horth n] at h1
    linarith
  have hvar (n : Fin N) : e n.succ = (1 - b n * lam n) * e n.castSucc := by
    refine (hmom n).2.trans ?_
    linear_combination lam n * hreg n
  refine ⟨⟨lam, fun n ↦ b n / Δt n, α, δ, e⟩, ⟨hα, hδ, h.integral_sq_value_sub, hα', hδ',
    fun n ↦ div_mul_cancel₀ _ (hΔ n), fun n ↦ ?_, fun n ↦ ?_, fun n ↦ (hall n).1⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · change lam n = b n / Δt n * e n.succ / σ_u ^ 2
    have := hΔ n
    rw [hvar]
    field_simp
    linear_combination hreg n
  · change e n.succ = (1 - b n / Δt n * lam n * Δt n) * e n.castSucc
    have := hΔ n
    rw [hvar]; field_simp
  · change X n =ᵐ[μ] fun ω ↦ b n / Δt n * Δt n * _
    rw [div_mul_cancel₀ _ (hΔ n)]
    exact (hall n).2.2
  · exact (hall n).2.1

/-- The gap between value and price at date `j`, when orders and prices follow the difference
equations: it is centred, its variance is `Σ_j`, and it is independent of the order flow so far. -/
private lemma gap_facts {c : KyleCoefficients N} (hc : c.IsSolution σ_v σ_u Δt)
    (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n)) {S : Fin (N + 1) → Ω → ℝ}
    (hS0 : S 0 = fun _ ↦ p₀) (hSm : ∀ j, Measurable[fullInfo V U j] (S j))
    (hb : ∀ n : Fin N, X n =ᵐ[μ] fun ω ↦ c.β n * Δt n * (V ω - S n.castSucc ω))
    (hrec : ∀ n : Fin N, S n.succ =ᵐ[μ] fun ω ↦ S n.castSucc ω + c.lam n * (X n ω + U n ω))
    (j : Fin (N + 1)) :
    MemLp (S j) 2 μ ∧ ∫ ω, (V ω - S j ω) ∂μ = 0 ∧ ∫ ω, (V ω - S j ω) ^ 2 ∂μ = c.errVar j ∧
      Indep (MeasurableSpace.comap (fun ω ↦ V ω - S j ω) inferInstance) (flowInfo (X + U) j) μ := by
  have := h.isProbabilityMeasure
  have hV := h.memLp_value
  let D : Fin (N + 1) → Ω → ℝ := fun j ω ↦ V ω - S j ω
  have hDm (j : Fin (N + 1)) : Measurable[fullInfo V U j] (D j) :=
    (measurable_value_fullInfo j).sub (hSm j)
  have hDrec (n : Fin N) : D n.succ =ᵐ[μ]
      fun ω ↦ D n.castSucc ω - c.lam n * (X n ω + U n ω) :=
    (hrec n).mono fun ω h1 ↦ by simp only [D, h1]; ring
  -- first and second moments
  have hmom (j : Fin (N + 1)) : MemLp (D j) 2 μ ∧ ∫ ω, D j ω ∂μ = 0 ∧
      ∫ ω, D j ω ^ 2 ∂μ = c.errVar j ∧
      ∀ k : Fin N, k.castSucc < j → MemLp ((X + U) k) 2 μ ∧ ∫ ω, D j ω * (X + U) k ω ∂μ = 0 := by
    induction j using Fin.induction with
    | zero =>
      have h0 : D 0 = fun ω ↦ V ω - p₀ := by simp only [D, hS0]
      refine ⟨h0 ▸ hV.sub (memLp_const p₀), ?_, ?_, fun k hk ↦ absurd hk (Fin.not_lt_zero _)⟩
      · rw [h0, integral_sub (hV.integrable one_le_two) (integrable_const _), h.mean_v]; simp
      · rw [h0, hc.errVar_zero]; exact h.integral_sq_value_sub
    | succ n ih =>
      obtain ⟨hD2, hD0, hDe, hDk⟩ := ih
      have hU := h.memLp_noise n
      have hX2 : MemLp (X n) 2 μ := (memLp_congr_ae (hb n)).2 (hD2.const_mul _)
      have hY2 : MemLp ((X + U) n) 2 μ := hX2.add hU
      have hD'2 : MemLp (D n.succ) 2 μ := (memLp_congr_ae (hDrec n)).2 (hD2.sub (hY2.const_mul _))
      obtain ⟨m1, m2⟩ := moment_step h (hDm n.castSucc) hD2 (hb n) (hDrec n)
      have hu := h.σ_u_pos
      have e1 := hc.lam_eq n
      rw [eq_div_iff (by positivity)] at e1
      have e2 := hc.errVar_eq n
      rw [hDe] at m1 m2
      refine ⟨hD'2, ?_, ?_, fun k hk ↦ ?_⟩
      · have i1 := hD2.integrable one_le_two
        have i2 := hU.integrable one_le_two
        have h1 : ∫ ω, D n.succ ω ∂μ = ∫ ω, ((1 - c.lam n * (c.β n * Δt n)) * D n.castSucc ω
            - c.lam n * U n ω) ∂μ := integral_congr_ae (by
          filter_upwards [hDrec n, hb n] with ω h1 h2
          rw [h1, h2]; simp only [D]; ring)
        rw [h1, integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul,
          integral_const_mul, hD0, h.mean_u]
        ring
      · rw [m2]
        linear_combination c.lam n * Δt n * e1 + (c.lam n * c.β n * Δt n - 1) * e2
      · rcases (Fin.castSucc_lt_succ_iff.1 hk).eq_or_lt with rfl | hlt
        · refine ⟨hY2, m1.trans ?_⟩
          linear_combination -Δt k * e1 - c.β k * Δt k * e2
        · obtain ⟨hYk, h0⟩ := hDk k (Fin.castSucc_lt_castSucc_iff.2 hlt)
          refine ⟨hYk, ?_⟩
          have hYU : ∫ ω, (X + U) k ω * U n ω ∂μ = 0 := h.integral_mul_noise
            (measurable_flow_fullInfo hX (Fin.castSucc_lt_castSucc_iff.2 hlt))
          have i1 : Integrable (fun ω ↦ D n.castSucc ω * (X + U) k ω) μ := hD2.integrable_mul hYk
          have i2 : Integrable (fun ω ↦ (X + U) k ω * U n ω) μ := hYk.integrable_mul hU
          have h1 : ∫ ω, D n.succ ω * (X + U) k ω ∂μ
              = ∫ ω, ((1 - c.lam n * (c.β n * Δt n)) * (D n.castSucc ω * (X + U) k ω)
                - c.lam n * ((X + U) k ω * U n ω)) ∂μ := integral_congr_ae (by
            filter_upwards [hDrec n, hb n] with ω h1 h2
            rw [h1, h2]; simp only [D]; ring)
          rw [h1, integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul,
            integral_const_mul, h0, hYU]
          ring
  -- the gaps and the order flows are affine in the normal vector of the value and the noise
  let W : Ω → Fin (N + 1) → ℝ := fun ω i ↦ (Fin.cons V U : Fin (N + 1) → Ω → ℝ) i ω
  have hW : HasGaussianLaw W μ := iIndepFun.hasGaussianLaw (fun i ↦ by
    cases i using Fin.cases with
    | zero => exact h.v_gaussian
    | succ i => exact h.u_gaussian i) h.indep
  have hDW (j : Fin (N + 1)) : ∃ (T : (Fin (N + 1) → ℝ) →L[ℝ] ℝ) (r : ℝ),
      D j =ᵐ[μ] fun ω ↦ T (W ω) + r := by
    induction j using Fin.induction with
    | zero => exact ⟨.proj 0, -p₀, .of_forall fun ω ↦ by
        simp only [D, hS0]; exact sub_eq_add_neg _ _⟩
    | succ n ih =>
      obtain ⟨T, r, hT⟩ := ih
      refine ⟨(1 - c.lam n * (c.β n * Δt n)) • T - c.lam n • .proj n.succ,
        (1 - c.lam n * (c.β n * Δt n)) * r, ?_⟩
      filter_upwards [hDrec n, hb n, hT] with ω h1 h2 h3
      have h4 : W ω n.succ = U n ω := rfl
      have h5 : V ω - S n.castSucc ω = T (W ω) + r := h3
      rw [h1, h2, h3, h5]
      simp only [_root_.sub_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, h4]
      ring
  have hYW (k : Fin N) : ∃ (T : (Fin (N + 1) → ℝ) →L[ℝ] ℝ) (r : ℝ),
      (X + U) k =ᵐ[μ] fun ω ↦ T (W ω) + r := by
    obtain ⟨T, r, hT⟩ := hDW k.castSucc
    refine ⟨(c.β k * Δt k) • T + .proj k.succ, c.β k * Δt k * r, ?_⟩
    filter_upwards [hb k, hT] with ω h1 h2
    have h4 : W ω k.succ = U k ω := rfl
    have h5 : V ω - S k.castSucc ω = T (W ω) + r := h2
    rw [Pi.add_apply, Pi.add_apply, h1, h5]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, h4]
    ring
  obtain ⟨hD2, hD0, hDe, hDk⟩ := hmom j
  refine ⟨(memLp_congr_ae (.of_forall fun ω ↦ by simp [D])).2 (hV.sub hD2), hD0, hDe, ?_⟩
  obtain ⟨T, r, hT⟩ := hDW j
  choose T' r' hT' using hYW
  let ι := {k : Fin N // k.castSucc < j}
  have hjoint : HasGaussianLaw
      (fun ω ↦ ((fun _ : Unit ↦ D j ω), fun k : ι ↦ (X + U) k ω)) μ := by
    have h1 := hasGaussianLaw_fun_add_const
      (c := ((fun _ : Unit ↦ r), fun k : ι ↦ r' k)) (hW.map_fun
        ((ContinuousLinearMap.pi fun _ : Unit ↦ T).prod (ContinuousLinearMap.pi fun k : ι ↦ T' k)))
    refine h1.congr ?_
    filter_upwards [hT, ae_all_iff.2 hT'] with ω h2 h3
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun k ↦ ?_)
    · exact h2.symm
    · exact (h3 k).symm
  have hind := hjoint.indepFun_of_covariance_eval fun _ k ↦ by
    rw [covariance_eq_sub hD2 (hDk k k.2).1, hD0, zero_mul, sub_zero]
    exact (hDk k k.2).2
  have h2 : flowInfo (X + U) j
      = MeasurableSpace.comap (fun ω (k : ι) ↦ (X + U) k ω) inferInstance := by
    rw [flowInfo, cylinderEvents_eq_comap_domRestrict, MeasurableSpace.comap_comp]
    rfl
  rw [h2]
  exact IndepFun.comp (φ := fun x : Unit → ℝ ↦ x ()) (ψ := id) hind (measurable_pi_apply _)
    measurable_id

/-- **Market efficiency and the error variance.** When orders and prices follow the difference
equations, the price is the conditional expectation of the value given the order flow, and the
conditional variance is the constant `Σ_j`. -/
private lemma efficient_of_isSolution {c : KyleCoefficients N} (hc : c.IsSolution σ_v σ_u Δt)
    (hP : IsAffineInFlow P) (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n))
    (hb : ∀ n : Fin N, X n =ᵐ[μ]
      fun ω ↦ c.β n * Δt n * (V ω - price p₀ P (X + U) n.castSucc ω))
    (hrec : ∀ n : Fin N, price p₀ P (X + U) n.succ =ᵐ[μ]
      fun ω ↦ price p₀ P (X + U) n.castSucc ω + c.lam n * (X n ω + U n ω)) (j : Fin (N + 1)) :
    price p₀ P (X + U) j =ᵐ[μ] μ[V | flowInfo (X + U) j] ∧
      Var[V; μ | flowInfo (X + U) j] =ᵐ[μ] fun _ ↦ c.errVar j := by
  have := h.isProbabilityMeasure
  have hSm := measurable_price_fullInfo (p₀ := p₀) hP hX
  obtain ⟨hS2, h0, he, hind⟩ := gap_facts h hc hX rfl hSm hb hrec j
  set S := price p₀ P (X + U)
  have hF : flowInfo (X + U) j ≤ mΩ := (flowInfo_le_fullInfo hX j).trans (h.fullInfo_le j)
  have hDm : Measurable fun ω ↦ V ω - S j ω :=
    h.v_meas.sub ((hSm j).mono (h.fullInfo_le j) le_rfl)
  have hSF : Measurable[flowInfo (X + U) j] (S j) :=
    hP.measurable_price fun k hk ↦ measurable_flowInfo hk
  have h1 : μ[fun ω ↦ V ω - S j ω | flowInfo (X + U) j] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    simpa only [h0] using condExp_indep_eq hDm.comap_le hF
      (comap_measurable fun ω ↦ V ω - S j ω).stronglyMeasurable hind
  have hprice : S j =ᵐ[μ] μ[V | flowInfo (X + U) j] := by
    have h2 := condExp_sub (h.memLp_value.integrable one_le_two) (hS2.integrable one_le_two)
      (flowInfo (X + U) j)
    rw [condExp_of_stronglyMeasurable hF hSF.stronglyMeasurable (hS2.integrable one_le_two)] at h2
    filter_upwards [h1, h2] with ω h3 h4
    have h5 : (μ[V | flowInfo (X + U) j]) ω - S j ω = 0 := (h4.symm.trans h3)
    linarith
  refine ⟨hprice, ?_⟩
  have h2 : (V - μ[V | flowInfo (X + U) j]) ^ 2 =ᵐ[μ] fun ω ↦ (V ω - S j ω) ^ 2 :=
    hprice.mono fun ω h3 ↦ by simp only [Pi.pow_apply, Pi.sub_apply, h3]
  refine (condExp_congr_ae h2).trans ?_
  have h3 := condExp_indep_eq (f := fun ω ↦ (V ω - S j ω) ^ 2) hDm.comap_le hF
    ((comap_measurable fun ω ↦ V ω - S j ω).pow_const (2 : ℕ)).stronglyMeasurable hind
  rwa [he] at h3

omit mΩ h in
/-- The profit from auction `n` on, over the index set of the backward induction. -/
private lemma profit_eq (S : Fin (N + 1) → Ω → ℝ) (Z : Fin N → Ω → ℝ) (n : Fin N) :
    profit V S Z n = fun ω ↦ ∑ k with n.castSucc ≤ k.castSucc, (V ω - S k.succ ω) * Z k ω := by
  funext ω
  exact sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-- **Kyle's strategy is optimal at every auction**, and its conditional expected profit is the
value function. -/
private lemma optimal_of_isSolution {c : KyleCoefficients N} (hc : c.IsSolution σ_v σ_u Δt)
    (hP : IsAffineInFlow P) (hX : IsStrategy μ V U p₀ P X)
    (hb : ∀ n : Fin N, X n =ᵐ[μ]
      fun ω ↦ c.β n * Δt n * (V ω - price p₀ P (X + U) n.castSucc ω))
    (hrec : ∀ n : Fin N, price p₀ P (X + U) n.succ =ᵐ[μ]
      fun ω ↦ price p₀ P (X + U) n.castSucc ω + c.lam n * (X n ω + U n ω)) (n : Fin N) :
    (μ[profit V (price p₀ P (X + U)) X n | insiderInfo V (price p₀ P (X + U)) n] =ᵐ[μ]
      fun ω ↦ c.α n.castSucc * (V ω - price p₀ P (X + U) n.castSucc ω) ^ 2 + c.δ n.castSucc) ∧
    ∀ X' : Fin N → Ω → ℝ, IsStrategy μ V U p₀ P X' → (∀ k < n, X' k = X k) →
      μ[profit V (price p₀ P (X' + U)) X' n | insiderInfo V (price p₀ P (X + U)) n]
        ≤ᵐ[μ] fun ω ↦
          c.α n.castSucc * (V ω - price p₀ P (X + U) n.castSucc ω) ^ 2 + c.δ n.castSucc := by
  have := h.isProbabilityMeasure
  have hV := h.memLp_value
  have hXm := measurable_fullInfo hP fun k ↦ (hX k).1
  have hI := hX.insiderInfo_le hP n
  have hS2 (j : Fin (N + 1)) : MemLp (price p₀ P (X + U) j) 2 μ :=
    (gap_facts h hc hXm rfl (measurable_price_fullInfo hP hXm) hb hrec j).1
  let A : Ω → ℝ := fun ω ↦
    c.α n.castSucc * (V ω - price p₀ P (X + U) n.castSucc ω) ^ 2 + c.δ n.castSucc
  have hA : μ[A | insiderInfo V (price p₀ P (X + U)) n] = A :=
    condExp_of_stronglyMeasurable (hI.trans (h.fullInfo_le _))
      (((((measurable_insiderInfo n).sub (measurable_price_insiderInfo n)).pow_const 2).const_mul
        _).add_const _).stronglyMeasurable
      (((hV.sub (hS2 _)).integrable_sq.const_mul _).add (integrable_const _))
  have iA : Integrable A μ :=
    ((hV.sub (hS2 _)).integrable_sq.const_mul _).add (integrable_const _)
  -- the verification lemma for a strategy that agrees with `X` before `n`
  have hval (Z : Fin N → Ω → ℝ) (hZ : IsStrategy μ V U p₀ P Z) (hZX : ∀ k < n, Z k = X k) := by
    have hZm := measurable_fullInfo hP fun k ↦ (hZ k).1
    have h1 : price p₀ P (Z + U) n.castSucc = price p₀ P (X + U) n.castSucc :=
      hP.price_congr fun k hk ↦ by
        rw [Pi.add_apply, Pi.add_apply, hZX k (Fin.castSucc_lt_castSucc_iff.1 hk)]
    exact h.condExp_profit (D := fun j ω ↦ V ω - price p₀ P (Z + U) j ω) (L := c.lam)
      (b := fun k ↦ c.β k * Δt k) (n := n.castSucc) hc.alpha_last hc.delta_last hZm
      (fun k ↦ (hZ k).2)
      (fun j ↦ (measurable_value_fullInfo j).sub (measurable_price_fullInfo hP hZm j))
      (hV.sub (h1 ▸ hS2 _)) (fun k _ ↦ ⟨hc.secondOrder k, hc.alpha_eq k, hc.beta_eq k,
        hc.delta_eq k⟩) fun k _ ↦ (h.price_step_transfer hP hXm hZm (hrec k)).mono fun ω h1 ↦ by
          simp only [h1]; ring
  have htower (f : Ω → ℝ) : μ[f | insiderInfo V (price p₀ P (X + U)) n] =ᵐ[μ]
      μ[μ[f | fullInfo V U n.castSucc] | insiderInfo V (price p₀ P (X + U)) n] :=
    (condExp_condExp_of_le hI (h.fullInfo_le _)).symm
  refine ⟨?_, fun Z hZ hZX ↦ ?_⟩
  · rw [profit_eq]
    exact (htower _).trans ((condExp_congr_ae ((hval X hX fun _ _ ↦ rfl).2 fun k _ ↦ hb k)).trans
      (.of_eq hA))
  · have h1 : price p₀ P (Z + U) n.castSucc = price p₀ P (X + U) n.castSucc :=
      hP.price_congr fun k hk ↦ by
        rw [Pi.add_apply, Pi.add_apply, hZX k (Fin.castSucc_lt_castSucc_iff.1 hk)]
    rw [profit_eq]
    have h2 := (hval Z hZ hZX).1
    simp only [h1] at h2
    refine (htower _).trans_le ((condExp_mono integrable_condExp iA h2).trans ?_)
    exact (Filter.EventuallyEq.of_eq hA).le

/-- **The price moves determine the rule.** The price moves by `lam n` times the order flow in every
auction, almost surely, if and only if the rule is the linear one with the slopes `lam`, at
Lebesgue-almost every order flow. -/
private lemma price_step_iff_ae_eq {lam : Fin N → ℝ} (hP : IsAffineInFlow P)
    (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n)) :
    (∀ n : Fin N, price p₀ P (X + U) n.succ =ᵐ[μ]
      fun ω ↦ price p₀ P (X + U) n.castSucc ω + lam n * (X n ω + U n ω)) ↔
    ∀ n, P n =ᵐ[volume] linearRule p₀ lam n := by
  have hl := (isLinearRule_linearRule p₀ lam).isAffineInFlow
  have hiff (n : Fin N) :
      price p₀ P (X + U) n.succ =ᵐ[μ] price p₀ (linearRule p₀ lam) (X + U) n.succ ↔
        P n =ᵐ[volume] linearRule p₀ lam n :=
    h.ae_flow_iff hX (B := {y | P n y = linearRule p₀ lam n y})
      (measurableSet_eq_fun (measurable_price_coord (p₀ := p₀) hP n.succ)
        (measurable_price_coord (p₀ := p₀) hl n.succ))
  refine ⟨fun hrec ↦ ?_, fun hr n ↦ ?_⟩
  · have hall (j : Fin (N + 1)) :
        price p₀ P (X + U) j =ᵐ[μ] price p₀ (linearRule p₀ lam) (X + U) j := by
      induction j using Fin.induction with
      | zero => rfl
      | succ n ih =>
        filter_upwards [hrec n, ih] with ω h1 h2
        rw [h1, h2, price_linearRule_succ]
        rfl
    exact fun n ↦ (hiff n).1 (hall n.succ)
  · have hall (j : Fin (N + 1)) :
        price p₀ P (X + U) j =ᵐ[μ] price p₀ (linearRule p₀ lam) (X + U) j := by
      cases j using Fin.cases with
      | zero => rfl
      | succ n => exact (hiff n).2 (hr n)
    filter_upwards [hall n.succ, hall n.castSucc] with ω h1 h2
    rw [h1, h2, price_linearRule_succ]
    rfl

omit mΩ h in
private lemma continuous_of_isLinearRule (hP : IsLinearRule P) (n : Fin N) : Continuous (P n) := by
  obtain ⟨a, C, hC⟩ := hP
  rw [show P n = fun y ↦ a n + ∑ k ∈ Iic n, C n k * y k from funext (hC n)]
  fun_prop

/-- An equilibrium maximises the unconditional expected profit. -/
private lemma isMax_of_equilibrium (he : IsKyleSequentialEquilibrium μ V U p₀ P X)
    (hP : IsAffineInFlow P) (X' : Fin N → Ω → ℝ) (hX' : IsStrategy μ V U p₀ P X') :
    ∫ ω, ∑ k, (V ω - price p₀ P (X' + U) k.succ ω) * X' k ω ∂μ
      ≤ ∫ ω, ∑ k, (V ω - price p₀ P (X + U) k.succ ω) * X k ω ∂μ := by
  have := h.isProbabilityMeasure
  cases N with
  | zero => simp
  | succ N =>
    have hm : insiderInfo V (price p₀ P (X + U)) 0 ≤ mΩ :=
      (he.isStrategy.insiderInfo_le hP 0).trans (h.fullInfo_le _)
    have h1 := integral_mono_ae integrable_condExp integrable_condExp
      (he.optimal 0 X' hX' fun k hk ↦ absurd hk (Fin.not_lt_zero k))
    rw [integral_condExp hm, integral_condExp hm] at h1
    have h2 (Z : Fin (N + 1) → Ω → ℝ) (S : Fin (N + 2) → Ω → ℝ) :
        profit V S Z 0 = fun ω ↦ ∑ k, (V ω - S k.succ ω) * Z k ω := by
      funext ω; exact sum_congr (by ext k; simp) fun _ _ ↦ rfl
    simpa only [h2] using h1

/-- **Characterisation of the equilibria.** Let `c` solve Kyle's difference equations and let the
pricing rule `P` be affine in the current order flow. Then `P` and `X` form a sequential auction
equilibrium if and only if `X` is a strategy and, almost surely in every auction, the insider orders
`β_n Δt_n (V − p_{n−1})` and the price moves by `λ_n` times the order flow. -/
theorem isKyleSequentialEquilibrium_iff {c : KyleCoefficients N} (hc : c.IsSolution σ_v σ_u Δt)
    (hP : IsAffineInFlow P) :
    IsKyleSequentialEquilibrium μ V U p₀ P X ↔ IsStrategy μ V U p₀ P X ∧ ∀ n : Fin N,
      (X n =ᵐ[μ] fun ω ↦ c.β n * Δt n * (V ω - price p₀ P (X + U) n.castSucc ω)) ∧
      price p₀ P (X + U) n.succ =ᵐ[μ]
        fun ω ↦ price p₀ P (X + U) n.castSucc ω + c.lam n * (X n ω + U n ω) := by
  refine ⟨fun he ↦ ⟨he.isStrategy, ?_⟩, fun ⟨hX, hr⟩ ↦ ⟨hX, fun n X' hX' hag ↦ ?_, fun n ↦ ?_⟩⟩
  · obtain ⟨c', hc', h1⟩ := exists_isSolution_of_isMax h hP he.isStrategy
      (isMax_of_equilibrium h he hP) he.efficient
    obtain rfl := hc.unique hc' h.σ_v_pos h.σ_u_pos h.Δt_pos
    exact h1
  · obtain ⟨h1, h2⟩ := optimal_of_isSolution h hc hP hX (fun k ↦ (hr k).1) (fun k ↦ (hr k).2) n
    exact (h2 X' hX' hag).trans h1.symm.le
  · exact (efficient_of_isSolution h hc hP (measurable_fullInfo hP fun k ↦ (hX k).1)
      (fun k ↦ (hr k).1) (fun k ↦ (hr k).2) n.succ).1

/-- **Optimality at the start is enough.** Against a rule that is affine in the current order flow,
`X` forms an equilibrium if and only if it is a strategy, the prices are efficient and `X` maximises
the expected profit once, before the first auction and before the value is known. -/
theorem isKyleSequentialEquilibrium_iff_isMax (hP : IsAffineInFlow P) :
    IsKyleSequentialEquilibrium μ V U p₀ P X ↔ IsStrategy μ V U p₀ P X ∧
      (∀ X' : Fin N → Ω → ℝ, IsStrategy μ V U p₀ P X' →
        ∫ ω, ∑ k, (V ω - price p₀ P (X' + U) k.succ ω) * X' k ω ∂μ
          ≤ ∫ ω, ∑ k, (V ω - price p₀ P (X + U) k.succ ω) * X k ω ∂μ) ∧
      ∀ n : Fin N, price p₀ P (X + U) n.succ =ᵐ[μ] μ[V | flowInfo (X + U) n.succ] := by
  refine ⟨fun he ↦ ⟨he.isStrategy, isMax_of_equilibrium h he hP, he.efficient⟩,
    fun ⟨hX, hopt, heff⟩ ↦ ?_⟩
  obtain ⟨c, hc, hr⟩ := exists_isSolution_of_isMax h hP hX hopt heff
  exact (isKyleSequentialEquilibrium_iff h hc hP).2 ⟨hX, hr⟩

/-- **The equilibria in terms of the rule.** Let `c` solve Kyle's difference equations and let the
pricing rule `P` be affine in the current order flow. Then `P` and `X` form an equilibrium if and
only if `P` is the linear rule `p₀ + ∑_{k ≤ n} λ_k y_k` at Lebesgue-almost every order flow `y`, and
`X` is a strategy with the orders `β_n Δt_n (V − p_{n−1})` in every auction, almost surely. -/
theorem isKyleSequentialEquilibrium_iff_ae_eq {c : KyleCoefficients N}
    (hc : c.IsSolution σ_v σ_u Δt) (hP : IsAffineInFlow P) :
    IsKyleSequentialEquilibrium μ V U p₀ P X ↔
      (∀ n, P n =ᵐ[volume] linearRule p₀ c.lam n) ∧ IsStrategy μ V U p₀ P X ∧ ∀ n : Fin N,
        X n =ᵐ[μ] fun ω ↦ c.β n * Δt n * (V ω - price p₀ P (X + U) n.castSucc ω) := by
  rw [isKyleSequentialEquilibrium_iff h hc hP, forall_and]
  exact ⟨fun ⟨hX, hb, hr⟩ ↦
      ⟨(price_step_iff_ae_eq h hP (measurable_fullInfo hP fun k ↦ (hX k).1)).1 hr, hX, hb⟩,
    fun ⟨hr, hX, hb⟩ ↦
      ⟨hX, hb, (price_step_iff_ae_eq h hP (measurable_fullInfo hP fun k ↦ (hX k).1)).2 hr⟩⟩

omit h in
/-- Linear rules that agree at Lebesgue-almost every order flow are equal. -/
private lemma ae_eq_linearRule_iff {lam : Fin N → ℝ} (hP : IsLinearRule P) :
    (∀ n, P n =ᵐ[volume] linearRule p₀ lam n) ↔ P = linearRule p₀ lam := by
  rw [funext_iff]
  exact forall_congr' fun n ↦ (continuous_of_isLinearRule hP n).ae_eq_iff_eq volume
    (continuous_of_isLinearRule (isLinearRule_linearRule p₀ lam) n)

/-- **The linear equilibria.** Let `c` solve Kyle's difference equations and let the rule be linear.
The rule and `X` form an equilibrium if and only if the rule is `p₀ + ∑_{k ≤ n} λ_k y_k`, at every
order flow, and `X` is a strategy with the orders `β_n Δt_n (V − p_{n−1})` in every auction, almost
surely. -/
theorem isKyleSequentialEquilibrium_linear_iff {c : KyleCoefficients N}
    (hc : c.IsSolution σ_v σ_u Δt) (hP : IsLinearRule P) :
    IsKyleSequentialEquilibrium μ V U p₀ P X ↔
      P = linearRule p₀ c.lam ∧ IsStrategy μ V U p₀ P X ∧ ∀ n : Fin N,
        X n =ᵐ[μ] fun ω ↦ c.β n * Δt n * (V ω - price p₀ P (X + U) n.castSucc ω) := by
  rw [isKyleSequentialEquilibrium_iff_ae_eq h hc hP.isAffineInFlow, ae_eq_linearRule_iff hP]

/-- **Kyle's equilibrium exists**: against the linear rule with the slopes `λ_n` there is a strategy
with the orders `β_n Δt_n (V − p_{n−1})`, and the two form an equilibrium. -/
theorem exists_isKyleSequentialEquilibrium {c : KyleCoefficients N}
    (hc : c.IsSolution σ_v σ_u Δt) :
    ∃ X : Fin N → Ω → ℝ, IsKyleSequentialEquilibrium μ V U p₀ (linearRule p₀ c.lam) X ∧
      ∀ n ω, X n ω
        = c.β n * Δt n * (V ω - price p₀ (linearRule p₀ c.lam) (X + U) n.castSucc ω) := by
  have hP : IsAffineInFlow (linearRule p₀ c.lam) := (isLinearRule_linearRule _ _).isAffineInFlow
  obtain ⟨X, hX⟩ := hP.exists_feedback (p₀ := p₀) U fun k S ω ↦ c.β k * Δt k * (V ω - S ω)
  have hXm (n : Fin N) :
      Measurable[insiderInfo V (price p₀ (linearRule p₀ c.lam) (X + U)) n] (X n) := by
    rw [hX n]
    exact ((measurable_insiderInfo n).sub (measurable_price_insiderInfo n)).const_mul _
  have hb (n : Fin N) := Filter.EventuallyEq.of_eq (l := ae μ) (hX n)
  have hr (n : Fin N) := Filter.EventuallyEq.of_eq (l := ae μ)
    (price_linearRule_succ (p₀ := p₀) (lam := c.lam) (Y := X + U) n)
  have hXf := measurable_fullInfo hP hXm
  have hst : IsStrategy μ V U p₀ (linearRule p₀ c.lam) X := fun n ↦ ⟨hXm n, by
    rw [hX n]
    exact (h.memLp_value.sub (gap_facts h hc hXf rfl (measurable_price_fullInfo hP hXf) hb hr
      n.castSucc).1).const_mul _⟩
  exact ⟨X, (isKyleSequentialEquilibrium_iff h hc hP).2 ⟨hst, fun n ↦ ⟨hb n, hr n⟩⟩,
    fun n ω ↦ congrFun (hX n) ω⟩

/-- **The error variance and the value function in equilibrium.** Let `c` solve the difference
equations and let the rule be affine in the current order flow. In every equilibrium, almost surely,
the conditional variance of the value given the order flow before date `j` is the constant `Σ_j`,
and the insider's conditional expected profit from auction `n` on is
`α_{n−1} (V − p_{n−1})² + δ_{n−1}`. -/
theorem _root_.MathFinLib.IsKyleSequentialEquilibrium.condVar_and_condExp_profit
    (he : IsKyleSequentialEquilibrium μ V U p₀ P X) {c : KyleCoefficients N}
    (hc : c.IsSolution σ_v σ_u Δt) (hP : IsAffineInFlow P) :
    (∀ j, Var[V; μ | flowInfo (X + U) j] =ᵐ[μ] fun _ ↦ c.errVar j) ∧
    ∀ n, μ[profit V (price p₀ P (X + U)) X n | insiderInfo V (price p₀ P (X + U)) n] =ᵐ[μ]
      fun ω ↦ c.α n.castSucc * (V ω - price p₀ P (X + U) n.castSucc ω) ^ 2 + c.δ n.castSucc := by
  obtain ⟨hX, hr⟩ := (isKyleSequentialEquilibrium_iff h hc hP).1 he
  exact ⟨fun j ↦ (efficient_of_isSolution h hc hP (measurable_fullInfo hP fun k ↦ (hX k).1)
      (fun k ↦ (hr k).1) (fun k ↦ (hr k).2) j).2,
    fun n ↦ (optimal_of_isSolution h hc hP hX (fun k ↦ (hr k).1) (fun k ↦ (hr k).2) n).1⟩

/-- **In equilibrium the prices are a martingale** in the market maker's filtration, for a rule that
is affine in the current order flow. -/
theorem _root_.MathFinLib.IsKyleSequentialEquilibrium.martingale_price
    (he : IsKyleSequentialEquilibrium μ V U p₀ P X) (hP : IsAffineInFlow P) :
    Martingale (price p₀ P (X + U)) (flowFiltration (h.measurable_flow hP he.isStrategy)) μ := by
  have := h.isProbabilityMeasure
  set 𝓖 := flowFiltration (h.measurable_flow hP he.isStrategy)
  have heff := efficient_all h he.efficient
  exact ⟨fun j ↦ (hP.measurable_price fun k hk ↦ measurable_flowInfo hk).stronglyMeasurable,
    fun i j hij ↦ (condExp_congr_ae (heff j)).trans
      ((condExp_condExp_of_le (𝓖.mono hij) (𝓖.le j)).trans (heff i).symm)⟩

/-- **The equilibrium prices the market it makes.** For a rule that is affine in the current order
flow, the model's measure `μ` is a pricing measure, up to the last auction, of the discrete market
whose asset is the auction price and whose information is the order flow. At dates after `N` both
are those of date `N`. This is the counterpart of `kyleMarket_isPricingMeasure`. -/
theorem _root_.MathFinLib.IsKyleSequentialEquilibrium.isPricingMeasure
    (he : IsKyleSequentialEquilibrium μ V U p₀ P X) (hP : IsAffineInFlow P) :
    (Contracts.DiscreteMarket.toMarket μ
      ((flowFiltration (h.measurable_flow hP he.isStrategy)).indexComap (f := (Fin.clamp · N))
        fun _ _ hmn ↦ Fin.le_def.2 (min_le_min_right N hmn))
      (fun (_ : Unit) n ↦ price p₀ P (X + U) (Fin.clamp n N)) N
      fun _ n _ ↦ (he.martingale_price h hP).1 (Fin.clamp n N)).IsPricingMeasure N μ := by
  have := h.isProbabilityMeasure
  exact Contracts.DiscreteMarket.isPricingMeasure_toMarket_of_isEMM
    (.of_martingale ((he.martingale_price h hP).indexComap _) .rfl .rfl N)

/-- **How much of the order flow is informed.** Let `c` solve the difference equations and let the
rule be affine in the current order flow. In every equilibrium the insider's share of the second
moment of the order flow in auction `n` is `1 − Σ_n / Σ_{n−1}`, the fraction of the remaining
variance of the value that the auction removes. The rest is noise. -/
theorem _root_.MathFinLib.IsKyleSequentialEquilibrium.integral_order_sq
    (he : IsKyleSequentialEquilibrium μ V U p₀ P X) {c : KyleCoefficients N}
    (hc : c.IsSolution σ_v σ_u Δt) (hP : IsAffineInFlow P) (n : Fin N) :
    ∫ ω, X n ω ^ 2 ∂μ
      = (1 - c.errVar n.succ / c.errVar n.castSucc) * ∫ ω, (X n ω + U n ω) ^ 2 ∂μ := by
  obtain ⟨hX, hr⟩ := (isKyleSequentialEquilibrium_iff h hc hP).1 he
  have hXm := measurable_fullInfo hP fun k ↦ (hX k).1
  obtain ⟨-, -, hgap, -⟩ := gap_facts h hc hXm rfl (measurable_price_fullInfo hP hXm)
    (fun k ↦ (hr k).1) (fun k ↦ (hr k).2) n.castSucc
  have hU := h.memLp_noise n
  have h1 : ∫ ω, X n ω ^ 2 ∂μ = (c.β n * Δt n) ^ 2 * c.errVar n.castSucc := by
    rw [← hgap, ← integral_const_mul]
    exact integral_congr_ae ((hr n).1.mono fun ω h1 ↦ by simp only [h1]; ring)
  have i1 : Integrable (fun ω ↦ X n ω ^ 2) μ := (hX n).2.integrable_sq
  have i2 : Integrable (fun ω ↦ 2 * (X n ω * U n ω)) μ := ((hX n).2.integrable_mul hU).const_mul 2
  have i3 : Integrable (fun ω ↦ U n ω ^ 2) μ := hU.integrable_sq
  have i12 : Integrable (fun ω ↦ X n ω ^ 2 + 2 * (X n ω * U n ω)) μ := i1.add i2
  have h2 : ∫ ω, (X n ω + U n ω) ^ 2 ∂μ
      = (c.β n * Δt n) ^ 2 * c.errVar n.castSucc + σ_u ^ 2 * Δt n := by
    calc _ = ∫ ω, (X n ω ^ 2 + 2 * (X n ω * U n ω) + U n ω ^ 2) ∂μ := by congr 1 with ω; ring
      _ = _ := by
        rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul,
          h.integral_mul_noise (hXm n), h1, h.integral_noise_sq]
        ring
  have hS := (hc.errVar_pos h.σ_v_pos n.castSucc).ne'
  have hu := h.σ_u_pos
  have e1 := hc.lam_eq n
  rw [eq_div_iff (by positivity)] at e1
  have e2 := hc.errVar_eq n
  rw [h1, h2, e2, mul_div_assoc, div_self hS]
  rw [e2] at e1
  linear_combination -c.β n * Δt n ^ 2 * e1

/-- **Kyle's Theorem 2: the sequential auction equilibrium with prices affine in the current order
flow exists and is unique.** In Kyle's model with `N` auctions of lengths `Δt n > 0` there is
exactly one system `c` of coefficients that solves the difference equations with their boundary and
second-order conditions, and

* the linear rule `p_n = p₀ + ∑_{k ≤ n} λ_k y_k` is part of an equilibrium;
* in every equilibrium whose price is affine in the current order flow, with constant slope and an
  arbitrary Borel dependence on the past order flow, almost surely the insider orders
  `β_n Δt_n (V − p_{n−1})`, the price moves by `λ_n` times the order flow, the conditional variance
  of the value after the auction is `Σ_n`, and the conditional expected profit from auction `n` on
  is `α_{n−1} (V − p_{n−1})² + δ_{n−1}`;
* the rule of such an equilibrium is the rule above at Lebesgue-almost every order flow, and at
  every order flow if it is linear.

The orders are square-integrable functions of the value and the past prices. -/
theorem kyleSequentialEquilibrium :
    ∃ c : KyleCoefficients N, (∀ c', c'.IsSolution σ_v σ_u Δt ↔ c' = c) ∧
      (∃ X, IsKyleSequentialEquilibrium μ V U p₀ (linearRule p₀ c.lam) X) ∧
      ∀ P X, IsAffineInFlow P → IsKyleSequentialEquilibrium μ V U p₀ P X →
        (∀ n : Fin N,
          (X n =ᵐ[μ] fun ω ↦ c.β n * Δt n * (V ω - price p₀ P (X + U) n.castSucc ω)) ∧
          (price p₀ P (X + U) n.succ =ᵐ[μ]
            fun ω ↦ price p₀ P (X + U) n.castSucc ω + c.lam n * (X n ω + U n ω)) ∧
          (Var[V; μ | flowInfo (X + U) n.succ] =ᵐ[μ] fun _ ↦ c.errVar n.succ) ∧
          μ[profit V (price p₀ P (X + U)) X n | insiderInfo V (price p₀ P (X + U)) n] =ᵐ[μ]
            fun ω ↦ c.α n.castSucc * (V ω - price p₀ P (X + U) n.castSucc ω) ^ 2
              + c.δ n.castSucc) ∧
        (∀ n, P n =ᵐ[volume] linearRule p₀ c.lam n) ∧
        (IsLinearRule P → P = linearRule p₀ c.lam) := by
  obtain ⟨c, hc, huniq⟩ :=
    KyleCoefficients.existsUnique_isSolution h.σ_v_pos h.σ_u_pos h.Δt_pos
  obtain ⟨X₀, hX₀, -⟩ := exists_isKyleSequentialEquilibrium h hc
  refine ⟨c, fun c' ↦ ⟨huniq c', fun h ↦ h ▸ hc⟩, ⟨X₀, hX₀⟩, fun P X hP he ↦ ?_⟩
  obtain ⟨hX, hr⟩ := (isKyleSequentialEquilibrium_iff h hc hP).1 he
  obtain ⟨h1, h2⟩ := he.condVar_and_condExp_profit h hc hP
  have h3 := ((isKyleSequentialEquilibrium_iff_ae_eq h hc hP).1 he).1
  exact ⟨fun n ↦ ⟨(hr n).1, (hr n).2, h1 n.succ, h2 n⟩, h3, fun hl ↦ (ae_eq_linearRule_iff hl).1 h3⟩

end Model

/-- The hypotheses of the model are satisfiable: the coordinates of a product of normal laws. -/
theorem kyleSequentialModel_pi (p₀ : ℝ) {σ_v σ_u : ℝ} {Δt : Fin N → ℝ} (hv : 0 < σ_v)
    (hu : 0 < σ_u) (hΔ : ∀ n, 0 < Δt n) :
    KyleSequentialModel (Measure.pi (Fin.cons (gaussianReal p₀ (σ_v ^ 2).toNNReal)
        fun n ↦ gaussianReal 0 (σ_u ^ 2 * Δt n).toNNReal : Fin (N + 1) → Measure ℝ))
      (fun x : Fin (N + 1) → ℝ ↦ x 0) (fun n x ↦ x n.succ) p₀ σ_v σ_u Δt := by
  set ν : Fin (N + 1) → Measure ℝ := Fin.cons (gaussianReal p₀ (σ_v ^ 2).toNNReal)
    fun n ↦ gaussianReal 0 (σ_u ^ 2 * Δt n).toNNReal
  have (i : Fin (N + 1)) : IsProbabilityMeasure (ν i) := by
    cases i using Fin.cases <;> simp only [ν, Fin.cons_zero, Fin.cons_succ] <;> infer_instance
  have key (i : Fin (N + 1)) {m : ℝ} {s : ℝ} (hs : 0 ≤ s) (hi : ν i = gaussianReal m s.toNNReal) :
      HasGaussianLaw (fun x : Fin (N + 1) → ℝ ↦ x i) (Measure.pi ν) ∧
        ∫ x, x i ∂Measure.pi ν = m ∧ Var[fun x : Fin (N + 1) → ℝ ↦ x i; Measure.pi ν] = s := by
    have hl : (Measure.pi ν).map (fun x ↦ x i) = gaussianReal m s.toNNReal :=
      (measurePreserving_eval ν i).map_eq.trans hi
    have hm : AEMeasurable (fun x : Fin (N + 1) → ℝ ↦ x i) (Measure.pi ν) :=
      (measurable_pi_apply i).aemeasurable
    refine ⟨HasLaw.hasGaussianLaw ⟨hm, hl⟩, ?_, ?_⟩
    · rw [← integral_map (f := fun y : ℝ ↦ y) hm (by fun_prop), hl, integral_id_gaussianReal]
    · have h1 := variance_map (X := fun y : ℝ ↦ y) (by fun_prop) hm
      rw [hl, variance_fun_id_gaussianReal, Real.coe_toNNReal _ hs] at h1
      exact h1.symm
  have k0 := key 0 (sq_nonneg σ_v) rfl
  have k1 (n : Fin N) := key n.succ (mul_pos (pow_pos hu 2) (hΔ n)).le rfl
  refine ⟨hv, hu, hΔ, measurable_pi_apply 0, fun n ↦ measurable_pi_apply _, k0.1, fun n ↦ (k1 n).1,
    ?_, k0.2.1, k0.2.2, fun n ↦ (k1 n).2.1, fun n ↦ (k1 n).2.2⟩
  convert iIndepFun_pi (μ := ν) (X := fun _ y ↦ y) fun i ↦ aemeasurable_id' using 1
  funext i
  cases i using Fin.cases <;> rfl

section OneAuction

variable {μ : Measure Ω} {V U : Ω → ℝ} {p₀ σ_v σ_u : ℝ} {P : Fin 1 → (Fin 1 → ℝ) → ℝ}
  {X : Fin 1 → Ω → ℝ}

/-- **The one-period model is the model with a single auction** of length `1`. -/
theorem kyleSequentialModel_one_iff : KyleSequentialModel μ V (fun _ : Fin 1 ↦ U) p₀ σ_v σ_u
    (fun _ ↦ 1) ↔ KyleModel μ V U p₀ σ_v σ_u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨h.σ_v_pos, h.σ_u_pos, h.v_meas, h.u_meas 0, h.v_gaussian, h.u_gaussian 0,
      h.indep.indepFun (i := 0) (j := 1) (by simp), h.mean_v, h.var_v, h.mean_u 0,
      by simpa using h.var_u 0⟩
  · have := h.v_gaussian.isProbabilityMeasure
    refine ⟨h.σ_v_pos, h.σ_u_pos, fun _ ↦ one_pos, h.v_meas, fun _ ↦ h.u_meas, h.v_gaussian,
      fun _ ↦ h.u_gaussian, ?_, h.mean_v, h.var_v, fun _ ↦ h.mean_u, fun _ ↦ by simp [h.var_u]⟩
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s hs
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · obtain rfl : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      simpa using h.indep.measure_inter_preimage_eq_mul _ _ (hs 0 h0) (hs 1 h1)
    · obtain rfl : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      simp
    · obtain rfl : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      simp
    · obtain rfl : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      simp

/-- For a single auction, affine in the current order flow means linear. -/
lemma isAffineInFlow_one_iff : IsAffineInFlow P ↔ IsLinearRule P := by
  refine ⟨fun ⟨lam, g, _, hg⟩ ↦ ⟨fun n ↦ g n fun _ ↦ 0, fun n _ ↦ lam n, fun n y ↦ ?_⟩,
    IsLinearRule.isAffineInFlow⟩
  obtain rfl : n = 0 := Subsingleton.elim _ _
  have h1 : (fun k : Set.Iio (0 : Fin 1) ↦ y k) = fun _ ↦ 0 :=
    funext fun k ↦ absurd k.2 (by simp)
  have h2 : Iic (0 : Fin 1) = {0} := by decide
  rw [hg, h1, h2, sum_singleton]

/-- **A single auction**: the case `N = 1` of `isKyleSequentialEquilibrium_linear_iff`. For a rule
that is affine in the order flow, the rule and `X` form an equilibrium if and only if the price is
`p₀ + σ_v / (2σ_u)` times the order flow, at every order flow, and `X` is a strategy with the order
`(σ_u / σ_v)(V − p₀)`, almost surely. -/
theorem isKyleSequentialEquilibrium_one_iff (h : KyleModel μ V U p₀ σ_v σ_u)
    (hP : IsAffineInFlow P) :
    IsKyleSequentialEquilibrium μ V (fun _ ↦ U) p₀ P X ↔
      (∀ y, P 0 y = p₀ + σ_v / (2 * σ_u) * y 0) ∧ IsStrategy μ V (fun _ ↦ U) p₀ P X ∧
        X 0 =ᵐ[μ] fun ω ↦ σ_u / σ_v * (V ω - p₀) := by
  rw [isKyleSequentialEquilibrium_linear_iff (kyleSequentialModel_one_iff.2 h)
    ((KyleCoefficients.isSolution_one_iff h.σ_v_pos h.σ_u_pos one_pos).2 rfl)
    (isAffineInFlow_one_iff.1 hP), Fin.forall_fin_one]
  have h1 : Iic (0 : Fin 1) = {0} := by decide
  have h2 : P = linearRule p₀ ![σ_v / (2 * σ_u)] ↔ ∀ y, P 0 y = p₀ + σ_v / (2 * σ_u) * y 0 := by
    rw [funext_iff, Fin.forall_fin_one, funext_iff]
    simp [linearRule, h1]
  simp [h2]

/-- **For a single auction the two notions of equilibrium agree, almost surely.** A strategy and a
pricing rule that is affine in the order flow form a sequential equilibrium with one auction if and
only if they agree almost surely with an equilibrium `(φ, p)` of the one-period model, in which
`φ v` maximises the expected profit at every value `v`, `p` is a Borel function and the price is
efficient. The proof uses `kyleEquilibrium_iff`. -/
theorem isKyleSequentialEquilibrium_one_iff_exists (h : KyleModel μ V U p₀ σ_v σ_u)
    (hP : IsAffineInFlow P) (hX : IsStrategy μ V (fun _ ↦ U) p₀ P X) :
    IsKyleSequentialEquilibrium μ V (fun _ ↦ U) p₀ P X ↔
      ∃ φ p : ℝ → ℝ, Measurable φ ∧ Measurable p ∧
        ((∀ v x : ℝ, ∫ ω, (v - p (x + U ω)) * x ∂μ ≤ ∫ ω, (v - p (φ v + U ω)) * φ v ∂μ) ∧
          (fun ω ↦ p (φ (V ω) + U ω)) =ᵐ[μ]
            μ[V | MeasurableSpace.comap (fun ω ↦ φ (V ω) + U ω) inferInstance]) ∧
        (X 0 =ᵐ[μ] fun ω ↦ φ (V ω)) ∧
        (fun ω ↦ P 0 fun _ ↦ X 0 ω + U ω) =ᵐ[μ] fun ω ↦ p (φ (V ω) + U ω) := by
  have := h.v_gaussian.isProbabilityMeasure
  have hVl : μ.map V = gaussianReal p₀ (σ_v.toNNReal ^ 2) := by
    rw [h.v_gaussian.map_eq_gaussianReal, h.mean_v, h.var_v, Real.toNNReal_pow h.σ_v_pos.le]
  have hUl : μ.map U = gaussianReal 0 (σ_u.toNNReal ^ 2) := by
    rw [h.u_gaussian.map_eq_gaussianReal, h.mean_u, h.var_u, Real.toNNReal_pow h.σ_u_pos.le]
  have hiff {φ p : ℝ → ℝ} (hφ : Measurable φ) (hp : Measurable p) :=
    kyleEquilibrium_iff μ p₀ (Real.toNNReal_pos.2 h.σ_v_pos) (Real.toNNReal_pos.2 h.σ_u_pos)
      h.v_meas h.u_meas hVl hUl h.indep hφ hp
  simp only [Real.coe_toNNReal _ h.σ_v_pos.le, Real.coe_toNNReal _ h.σ_u_pos.le] at hiff
  constructor
  · intro he
    obtain ⟨h2, -, h1⟩ := (isKyleSequentialEquilibrium_one_iff h hP).1 he
    refine ⟨fun v ↦ σ_u / σ_v * (v - p₀), fun y ↦ p₀ + σ_v / (2 * σ_u) * y, by fun_prop,
      by fun_prop, (hiff (φ := fun v ↦ σ_u / σ_v * (v - p₀))
        (p := fun y ↦ p₀ + σ_v / (2 * σ_u) * y) (by fun_prop) (by fun_prop)).2
        ⟨fun _ ↦ rfl, .rfl⟩, h1, ?_⟩
    filter_upwards [h1] with ω h3
    rw [h2, h3]
  · rintro ⟨φ, p, hφ, hp, he, h1, h2⟩
    obtain ⟨h3, h4⟩ := (hiff hφ hp).1 he
    refine (isKyleSequentialEquilibrium_iff (kyleSequentialModel_one_iff.2 h)
      ((KyleCoefficients.isSolution_one_iff h.σ_v_pos h.σ_u_pos one_pos).2 rfl) hP).2
      ⟨hX, Fin.forall_fin_one.2 ⟨?_, ?_⟩⟩
    · filter_upwards [h1] with ω h5
      simp [h5, h3]
    · have h6 : price p₀ P (X + fun _ ↦ U) 1 = fun ω ↦ P 0 fun _ ↦ X 0 ω + U ω := by
        funext ω; exact congrArg (P 0) (funext fun k ↦ by rw [Subsingleton.elim k 0]; rfl)
      filter_upwards [h1, h2, h4] with ω h5 h7 h8
      rw [h8, ← h5] at h7
      simpa [h6] using h7

end OneAuction

end KyleSequential

end MathFinLib
