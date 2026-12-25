/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# An insider with three auctions before the news

The question: a stock is worth `V ~ N(100, 4²)`, and one trader knows `V`. There are three auctions
before the value is published. Noise traders submit independent orders with variances of 3, 8/3 and
2 million squared shares, so with standard deviations of about 1,730, 1,630 and 1,410 shares. In
each auction a market maker sees the total order and sets the price at the conditional expectation
of `V`. How does the insider split the trade, how much of the order flow is informed, and how far
does each share move the price?

In every equilibrium whose price is affine in the order of the current auction (`three_auctions`):

| | auction 1 | auction 2 | auction 3 |
|---|---|---|---|
| price impact of 1,000 shares | 1 | 1 | 1 |
| insider's order per unit of mispricing | 250 | 333 1/3 | 500 |
| insider's share of the order variance | 1/4 | 1/3 | 1/2 |
| variance of the value left afterwards | 12 | 8 | 4 |

The insider starts slowly, behind three times as much noise variance, and trades hardest in the last
auction, where no later profit is at stake. Given the value, the expected profit is
`375 (V - 100)² + 1666 2/3`, about 7,667 when the stock is worth 104. The three auctions reveal
three quarters of the variance of the value.

The price impact is the same in the three auctions because the noise falls in the right proportion.
`steady_isSolution` proves this for any number `N` of auctions: when the noise variance with `m`
auctions to go is `(N + 1) m / (m + 1)` times a constant, the price impact is the same in every
auction, and every auction removes the same amount of variance. So a constant market depth does not
show that the informed share of the order flow is constant: here that share doubles.

The figures are illustrative. The model has one risk-neutral insider, competitive market makers and
normal laws, without inventory, fees or a second insider.

## References

* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985], Theorem 2

## Tags

Kyle model, sequential auctions, price impact, market depth, informed trading, JEL G14, JEL D82
-/

@[expose] public section

namespace MathFinLib.Examples.ThreeAuctionInsider

open MeasureTheory ProbabilityTheory Finset KyleSequential

/-- Noise that falls towards the last auction: with `m` auctions to go, the length is
`(N + 1) m / (m + 1)`. -/
noncomputable def steadyLength (N : ℕ) (n : Fin N) : ℝ := (N + 1) * (N - n) / (N - n + 1)

/-- The solution of Kyle's equations for this noise: the price impact is the same in every auction,
and the error variance falls in equal steps. -/
noncomputable def steady (N : ℕ) (σ_v σ_u : ℝ) : KyleCoefficients N where
  lam _ := σ_v / ((N + 1) * σ_u)
  β n := σ_u / (σ_v * (N - n))
  α j := (N + 1) * σ_u / (2 * σ_v) * ((N - j) / (N - j + 1))
  δ j := σ_v * σ_u / 2 * ∑ k ∈ range (N - j), (k : ℝ) / (k + 2)
  errVar j := σ_v ^ 2 * ((N + 1 - j) / (N + 1))

/-- **Constant depth.** When the noise variance with `m` auctions to go is
`σ_u² (N + 1) m / (m + 1)`, the coefficients `steady` solve Kyle's equations: the price impact is
`σ_v / ((N + 1) σ_u)` in every auction, and every auction removes the variance `σ_v² / (N + 1)`. -/
theorem steady_isSolution {N : ℕ} {σ_v σ_u : ℝ} (hv : 0 < σ_v) (hu : 0 < σ_u) :
    (steady N σ_v σ_u).IsSolution σ_v σ_u (steadyLength N) := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hm (n : Fin N) : ∃ m : ℝ, 0 ≤ m ∧ (N : ℝ) = n + 1 + m := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt n.isLt)
    exact ⟨m, m.cast_nonneg, by exact_mod_cast hm⟩
  constructor
  case alpha_last => simp [steady]
  case delta_last => simp [steady]
  case errVar_zero => simp only [steady, Fin.val_zero]; push_cast; field_simp; ring
  case delta_eq =>
    intro n
    have h1 : N - (n : ℕ) = N - (n + 1) + 1 := by have := n.isLt; omega
    have h2 : ((N - (n + 1) : ℕ) : ℝ) = N - (n + 1) := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt n.isLt)]; push_cast; rfl
    simp only [steady, steadyLength, Fin.val_castSucc, Fin.val_succ, h1, sum_range_succ, h2]
    obtain ⟨m, hm0, hm⟩ := hm n
    push_cast
    have e1 : (N : ℝ) - n = m + 1 := by rw [hm]; ring
    have e2 : (N : ℝ) - (n + 1) = m := by rw [hm]; ring
    rw [e1, e2]
    field_simp
    ring
  all_goals
    intro n
    obtain ⟨m, hm0, hm⟩ := hm n
    have e1 : (N : ℝ) - n = m + 1 := by rw [hm]; ring
    have e2 : (N : ℝ) - (n + 1) = m := by rw [hm]; ring
    have e3 : (N : ℝ) + 1 - n = m + 2 := by rw [hm]; ring
    have e4 : (N : ℝ) + 1 - (n + 1) = m + 1 := by rw [hm]; ring
    have e5 : 1 - (N + 1) * σ_u / (2 * σ_v) * (m / (m + 1)) * (σ_v / ((N + 1) * σ_u))
        = (m + 2) / (2 * (m + 1)) := by field_simp; ring
    simp only [steady, steadyLength, Fin.val_castSucc, Fin.val_succ]
    push_cast
    simp only [e1, e2, e3, e4, e5]
  case alpha_eq => field_simp; ring
  case beta_eq => field_simp; ring
  case lam_eq => field_simp
  case errVar_eq => field_simp; ring
  case secondOrder => positivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {V : Ω → ℝ} {U X : Fin 3 → Ω → ℝ}
  {P : Fin 3 → (Fin 3 → ℝ) → ℝ}

/-- **The table of the module docstring**, for every equilibrium whose price is affine in the
current order: price impact, trading intensity, informed share of the order variance, variance of
the value that is left, and the expected profit given the value. Orders are in shares. -/
theorem three_auctions (h : KyleSequentialModel μ V U 100 4 1000 ![3, 8 / 3, 2])
    (hP : IsAffineInFlow P) (he : IsKyleSequentialEquilibrium μ V U 100 P X) :
    (∀ n : Fin 3, price 100 P (X + U) n.succ =ᵐ[μ]
      fun ω ↦ price 100 P (X + U) n.castSucc ω + 1 / 1000 * (X n ω + U n ω)) ∧
    (∀ n : Fin 3, X n =ᵐ[μ]
      fun ω ↦ ![250, 1000 / 3, 500] n * (V ω - price 100 P (X + U) n.castSucc ω)) ∧
    (∀ n : Fin 3, ∫ ω, X n ω ^ 2 ∂μ
      = ![1 / 4, 1 / 3, 1 / 2] n * ∫ ω, (X n ω + U n ω) ^ 2 ∂μ) ∧
    (∀ n : Fin 3, Var[V; μ | flowInfo (X + U) n.succ] =ᵐ[μ] fun _ ↦ ![12, 8, 4] n) ∧
    μ[profit V (price 100 P (X + U)) X 0 | insiderInfo V (price 100 P (X + U)) 0] =ᵐ[μ]
      fun ω ↦ 375 * (V ω - 100) ^ 2 + 5000 / 3 := by
  have hl : steadyLength 3 = ![3, 8 / 3, 2] := by
    funext n; fin_cases n <;> norm_num [steadyLength]
  have hc : (steady 3 4 1000).IsSolution 4 1000 ![3, 8 / 3, 2] :=
    hl ▸ steady_isSolution (by norm_num) (by norm_num)
  obtain ⟨-, hr⟩ := (isKyleSequentialEquilibrium_iff h hc hP).1 he
  obtain ⟨hvar, hval⟩ := he.condVar_and_condExp_profit h hc hP
  refine ⟨fun n ↦ (hr n).2.trans (.of_eq ?_), fun n ↦ (hr n).1.trans (.of_eq ?_), fun n ↦ ?_,
    fun n ↦ (hvar n.succ).trans (.of_eq ?_), (hval 0).trans (.of_eq ?_)⟩
  · funext ω; norm_num [steady]
  · funext ω; congr 1; fin_cases n <;> norm_num [steady]
  · rw [he.integral_order_sq h hc hP n]; congr 1; fin_cases n <;> norm_num [steady]
  · funext ω; fin_cases n <;> norm_num [steady]
  · funext ω; norm_num [steady, sum_range_succ]

/-- The model and an equilibrium with a linear price exist, so `three_auctions` is not empty. -/
theorem exists_equilibrium : ∃ (μ : Measure (Fin 4 → ℝ)) (V : (Fin 4 → ℝ) → ℝ)
    (U X : Fin 3 → (Fin 4 → ℝ) → ℝ) (P : Fin 3 → (Fin 3 → ℝ) → ℝ),
    KyleSequentialModel μ V U 100 4 1000 ![3, 8 / 3, 2] ∧ IsLinearRule P ∧
      IsKyleSequentialEquilibrium μ V U 100 P X := by
  have h := kyleSequentialModel_pi (N := 3) (Δt := ![3, 8 / 3, 2]) 100 (σ_v := 4) (σ_u := 1000)
    (by norm_num) (by norm_num) fun n ↦ by fin_cases n <;> norm_num
  obtain ⟨c, -, ⟨X, hX⟩, -⟩ := kyleSequentialEquilibrium h
  exact ⟨_, _, _, X, _, h, isLinearRule_linearRule _ _, hX⟩

end MathFinLib.Examples.ThreeAuctionInsider
