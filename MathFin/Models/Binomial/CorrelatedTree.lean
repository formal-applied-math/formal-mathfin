/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Binomial.Model
public import MathFin.Models.Binomial.PathMeasure
public import MathFin.Models.Binomial.SnellEnvelope
public import MathFin.Pricing.DiscreteMarket
public import MathFin.Pricing.Market
public import MathFin.Probability.Martingales.TimeChange
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The two-asset binomial tree with correlated moves

Work in progress: the correlated Bernoulli pair, the joint law on paths, the pricing measure,
and the price of an option on the joint moves.
-/

@[expose] public section

namespace MathFin

open MeasureTheory Finset

/-! ### The correlated Bernoulli pair -/

/-- The covariance scale of a Bernoulli pair with marginals `q1` and `q2`: the standard
deviation product $\sqrt{q_1 (1 - q_1) q_2 (1 - q_2)}$. -/
noncomputable def pairSd (q1 q2 : ℝ) : ℝ := Real.sqrt (q1 * (1 - q1) * q2 * (1 - q2))

/-- The joint up-mass excess of a Bernoulli pair with marginals `q1`, `q2` and correlation
coefficient `rho`: $\rho \sqrt{q_1 (1 - q_1) q_2 (1 - q_2)}$. -/
noncomputable def pairCov (q1 q2 rho : ℝ) : ℝ := rho * pairSd q1 q2

/-- The one-step joint mass table of the two-asset tree. Asset `1` moves up with probability
`q1` and asset `2` with probability `q2` (the marginals are Bernoulli, `pairMass_marginal`),
and the joint up-and-up mass carries the correlation term `pairCov q1 q2 rho`
(`pairMass_unique`: this is the unique table with those marginals and joint up-mass). -/
noncomputable def pairMass (q1 q2 rho : ℝ) : Bool × Bool → ℝ
  | (true, true) => q1 * q2 + pairCov q1 q2 rho
  | (true, false) => q1 * (1 - q2) - pairCov q1 q2 rho
  | (false, true) => (1 - q1) * q2 - pairCov q1 q2 rho
  | (false, false) => (1 - q1) * (1 - q2) + pairCov q1 q2 rho

@[simp] lemma pairMass_tt (q1 q2 rho : ℝ) :
    pairMass q1 q2 rho (true, true) = q1 * q2 + pairCov q1 q2 rho := rfl

@[simp] lemma pairMass_tf (q1 q2 rho : ℝ) :
    pairMass q1 q2 rho (true, false) = q1 * (1 - q2) - pairCov q1 q2 rho := rfl

@[simp] lemma pairMass_ft (q1 q2 rho : ℝ) :
    pairMass q1 q2 rho (false, true) = (1 - q1) * q2 - pairCov q1 q2 rho := rfl

@[simp] lemma pairMass_ff (q1 q2 rho : ℝ) :
    pairMass q1 q2 rho (false, false) = (1 - q1) * (1 - q2) + pairCov q1 q2 rho := rfl

/-- The table sums to one, for any parameters: the correlation terms cancel across the four
cells. -/
theorem pairMass_sum (q1 q2 rho : ℝ) : ∑ b : Bool × Bool, pairMass q1 q2 rho b = 1 := by
  simp only [Fintype.sum_prod_type]
  simp
  ring

/-- **The marginals are Bernoulli**: each row of the table sums to `q1` (the first asset's
up-probability) and each column to `q2`, for any parameters. -/
theorem pairMass_marginal_row (q1 q2 rho : ℝ) (x : Bool) :
    ∑ b : Bool, pairMass q1 q2 rho (x, b) = if x then q1 else 1 - q1 := by
  cases x <;> simp <;> ring

theorem pairMass_marginal_col (q1 q2 rho : ℝ) (y : Bool) :
    ∑ b : Bool, pairMass q1 q2 rho (b, y) = if y then q2 else 1 - q2 := by
  cases y <;> simp <;> ring

/-- **The table is the unique one with its marginals and joint up-mass.** A mass table on the
two assets' one-step moves is determined by its two marginal laws and the joint up-and-up
mass: the three remaining cells follow by differencing the marginals against the joint up
mass. -/
theorem pairMass_unique {q1 q2 : ℝ} {c : ℝ} {m : Bool × Bool → ℝ}
    (h1 : ∀ x, ∑ b : Bool, m (x, b) = if x then q1 else 1 - q1)
    (h2 : ∀ x, ∑ b : Bool, m (b, x) = if x then q2 else 1 - q2)
    (hj : m (true, true) = q1 * q2 + c) :
    m (true, false) = q1 * (1 - q2) - c
      ∧ m (false, true) = (1 - q1) * q2 - c
      ∧ m (false, false) = (1 - q1) * (1 - q2) + c := by
  have hcol1 : m (true, true) + m (true, false) = q1 := by simpa using h1 true
  have hcol2 : m (true, true) + m (false, true) = q2 := by simpa using h2 true
  have hrow2 : m (true, false) + m (false, false) = 1 - q2 := by simpa using h2 false
  rw [hj] at hcol1 hcol2
  have htf' : m (true, false) = q1 - (q1 * q2 + c) := by linarith
  have hft' : m (false, true) = q2 - (q1 * q2 + c) := by linarith
  rw [htf'] at hrow2
  constructor
  · rw [htf']; ring
  constructor
  · rw [hft']; ring
  · have hff : m (false, false) = 1 - q2 - (q1 - (q1 * q2 + c)) := by linarith
    rw [hff]
    ring

/-- The covariance scale is nonnegative. -/
lemma pairSd_nonneg (q1 q2 : ℝ) : 0 ≤ pairSd q1 q2 := Real.sqrt_nonneg _

/-- The covariance scale is positive when both marginals lie strictly inside `[0, 1]`. -/
lemma pairSd_pos {q1 q2 : ℝ} (h1 : 0 < q1) (h1' : q1 < 1) (h2 : 0 < q2) (h2' : q2 < 1) :
    0 < pairSd q1 q2 := by
  have h : 0 < q1 * (1 - q1) * q2 * (1 - q2) :=
    mul_pos (mul_pos (mul_pos h1 (sub_pos.2 h1')) h2) (sub_pos.2 h2')
  rw [pairSd]
  exact Real.sqrt_pos.2 h

/-- **Feasibility of the correlated Bernoulli pair (Fréchet–Hoeffding on the two-point grid).**
Every cell of the table is nonnegative exactly when the correlation term
`pairCov q1 q2 rho` lies between the two bounds `-min (q1 q2) ((1-q1) (1-q2))` and
`min (q1 (1-q2)) ((1-q1) q2)`. For marginals strictly inside `[0, 1]` (`pairSd_pos`, so the
bounds are nonzero multiples of `rho`), the upper end is the comonotone joint law (up-up mass
`min (q1, q2)`) and the lower end the countermonotone one: the classical sharp bounds on a
joint law with given marginals (Tankov, eq. (2)). -/
theorem pairMass_nonneg_iff (q1 q2 rho : ℝ) :
    (∀ b, 0 ≤ pairMass q1 q2 rho b) ↔
      pairCov q1 q2 rho ∈ Set.Icc (-(min (q1 * q2) ((1 - q1) * (1 - q2))))
        (min (q1 * (1 - q2)) ((1 - q1) * q2)) := by
  constructor
  · intro hall
    have htt := hall (true, true)
    have htf := hall (true, false)
    have hft := hall (false, true)
    have hff := hall (false, false)
    simp only [pairMass_tt, pairMass_tf, pairMass_ft, pairMass_ff] at htt htf hft hff
    refine ⟨?_, ?_⟩
    · rw [← neg_neg (pairCov q1 q2 rho), neg_le_neg_iff, le_min_iff]
      constructor <;> linarith
    · rw [le_min_iff]
      constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    rw [← neg_neg (pairCov q1 q2 rho), neg_le_neg_iff, le_min_iff] at hlo
    rw [le_min_iff] at hhi
    intro b
    obtain ⟨x, y⟩ := b
    cases x <;> cases y <;> simp only [pairMass_tt, pairMass_tf, pairMass_ft, pairMass_ff]
      <;> linarith

/-- **The covariance of the move indicators.** Over the table, the joint moment of the two
up-moves exceeds the product of the marginals by exactly the correlation term: with the
indicator convention $E[\mathbb{1}_1 \mathbb{1}_2] - E[\mathbb{1}_1] E[\mathbb{1}_2]
= \rho \sqrt{q_1 (1 - q_1) q_2 (1 - q_2)}$, so `rho` is the correlation coefficient whenever
both marginals lie strictly inside `[0, 1]` (where `pairSd` is the product of the indicator
standard deviations, `pairSd_pos`). -/
theorem pairMass_covariance (q1 q2 rho : ℝ) :
    (∑ b : Bool × Bool, pairMass q1 q2 rho b * ((if b.1 then 1 else 0) * (if b.2 then 1 else 0)))
      - (∑ b : Bool × Bool, pairMass q1 q2 rho b * if b.1 then 1 else 0)
        * (∑ b : Bool × Bool, pairMass q1 q2 rho b * if b.2 then 1 else 0)
      = pairCov q1 q2 rho := by
  simp only [Fintype.sum_prod_type]
  simp
  ring

/-- The correlated Bernoulli pair as a mass function, for a feasible correlation:
`pairMass_nonneg_iff` says when the hypothesis holds. -/
noncomputable def pairPMF (q1 q2 rho : ℝ) (h : ∀ b, 0 ≤ pairMass q1 q2 rho b) :
    PMF (Bool × Bool) :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (pairMass q1 q2 rho b))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i ↦ pairMass q1 q2 rho i)
        (fun i (_ : i ∈ Finset.univ) ↦ h i), pairMass_sum q1 q2 rho]
      simp)

/-- The point masses of the pair mass function. -/
lemma pairPMF_apply (q1 q2 rho : ℝ) (h : ∀ b, 0 ≤ pairMass q1 q2 rho b) (b : Bool × Bool) :
    pairPMF q1 q2 rho h b = ENNReal.ofReal (pairMass q1 q2 rho b) := rfl
end MathFin
