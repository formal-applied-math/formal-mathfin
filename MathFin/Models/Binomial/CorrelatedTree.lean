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

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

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

/-! ### The joint law on paths -/

/-- The joint law of the two assets' step moves: every step draws a pair from the correlated
Bernoulli pair `pairPMF`, independently across steps. -/
noncomputable def pairFlipMeasure (q1 q2 rho : ℝ) (h : ∀ b, 0 ≤ pairMass q1 q2 rho b) :
    Measure (ℕ → Bool × Bool) :=
  Measure.infinitePi fun _ ↦ (pairPMF q1 q2 rho h).toMeasure

instance (q1 q2 rho : ℝ) (h : ∀ b, 0 ≤ pairMass q1 q2 rho b) :
    IsProbabilityMeasure (pairFlipMeasure q1 q2 rho h) := by
  unfold pairFlipMeasure
  infer_instance

/-- The one-step row sum of the pair mass function: the first asset's move under the pair
mass function has total mass `q1`, its Bernoulli marginal. -/
private lemma pairPMF_row_fst (q1 q2 : ℝ≥0) (rho : ℝ) (hq1 : q1 ≤ 1)
    (h : ∀ b, 0 ≤ pairMass (q1 : ℝ) (q2 : ℝ) rho b) (x : Bool) :
    (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure {(x, true)}
        + (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure {(x, false)}
      = if x then (q1 : ℝ≥0∞) else 1 - (q1 : ℝ≥0∞) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pairPMF_apply, pairPMF_apply]
  cases x
  · simp only [pairMass_ft, pairMass_ff]
    have e1 : 0 ≤ (1 - (q1 : ℝ)) * (q2 : ℝ) - pairCov (q1 : ℝ) (q2 : ℝ) rho := by
      simpa using h (false, true)
    have e2 : 0 ≤ (1 - (q1 : ℝ)) * (1 - (q2 : ℝ)) + pairCov (q1 : ℝ) (q2 : ℝ) rho := by
      simpa using h (false, false)
    rw [← ENNReal.ofReal_add e1 e2,
      show (1 - (q1 : ℝ)) * (q2 : ℝ) - pairCov (q1 : ℝ) (q2 : ℝ) rho
          + ((1 - (q1 : ℝ)) * (1 - (q2 : ℝ)) + pairCov (q1 : ℝ) (q2 : ℝ) rho)
        = 1 - (q1 : ℝ) by ring]
    show ((1 : ℝ≥0) : ℝ≥0∞) - (q1 : ℝ≥0∞) = ENNReal.ofReal (1 - (q1 : ℝ))
    rw [← ENNReal.coe_sub, ENNReal.coe_nnreal_eq (1 - q1), NNReal.coe_sub hq1]
    rfl
  · simp only [pairMass_tt, pairMass_tf]
    have e1 : 0 ≤ (q1 : ℝ) * (q2 : ℝ) + pairCov (q1 : ℝ) (q2 : ℝ) rho := by
      simpa using h (true, true)
    have e2 : 0 ≤ (q1 : ℝ) * (1 - (q2 : ℝ)) - pairCov (q1 : ℝ) (q2 : ℝ) rho := by
      simpa using h (true, false)
    rw [← ENNReal.ofReal_add e1 e2,
      show (q1 : ℝ) * (q2 : ℝ) + pairCov (q1 : ℝ) (q2 : ℝ) rho
          + ((q1 : ℝ) * (1 - (q2 : ℝ)) - pairCov (q1 : ℝ) (q2 : ℝ) rho) = (q1 : ℝ) by ring]
    simp

/-- The one-step column sum of the pair mass function: the second asset's move under the pair
mass function has total mass `q2`, its Bernoulli marginal. -/
private lemma pairPMF_col_snd (q1 q2 : ℝ≥0) (rho : ℝ) (hq2 : q2 ≤ 1)
    (h : ∀ b, 0 ≤ pairMass (q1 : ℝ) (q2 : ℝ) rho b) (y : Bool) :
    (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure {(true, y)}
        + (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure {(false, y)}
      = if y then (q2 : ℝ≥0∞) else 1 - (q2 : ℝ≥0∞) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pairPMF_apply, pairPMF_apply]
  cases y
  · simp only [pairMass_tf, pairMass_ff]
    have e1 : 0 ≤ (q1 : ℝ) * (1 - (q2 : ℝ)) - pairCov (q1 : ℝ) (q2 : ℝ) rho := by
      simpa using h (true, false)
    have e2 : 0 ≤ (1 - (q1 : ℝ)) * (1 - (q2 : ℝ)) + pairCov (q1 : ℝ) (q2 : ℝ) rho := by
      simpa using h (false, false)
    rw [← ENNReal.ofReal_add e1 e2,
      show (q1 : ℝ) * (1 - (q2 : ℝ)) - pairCov (q1 : ℝ) (q2 : ℝ) rho
          + ((1 - (q1 : ℝ)) * (1 - (q2 : ℝ)) + pairCov (q1 : ℝ) (q2 : ℝ) rho)
        = 1 - (q2 : ℝ) by ring]
    show ((1 : ℝ≥0) : ℝ≥0∞) - (q2 : ℝ≥0∞) = ENNReal.ofReal (1 - (q2 : ℝ))
    rw [← ENNReal.coe_sub, ENNReal.coe_nnreal_eq (1 - q2), NNReal.coe_sub hq2]
    rfl
  · simp only [pairMass_tt, pairMass_ft]
    have e1 : 0 ≤ (q1 : ℝ) * (q2 : ℝ) + pairCov (q1 : ℝ) (q2 : ℝ) rho := by
      simpa using h (true, true)
    have e2 : 0 ≤ (1 - (q1 : ℝ)) * (q2 : ℝ) - pairCov (q1 : ℝ) (q2 : ℝ) rho := by
      simpa using h (false, true)
    rw [← ENNReal.ofReal_add e1 e2,
      show (q1 : ℝ) * (q2 : ℝ) + pairCov (q1 : ℝ) (q2 : ℝ) rho
          + ((1 - (q1 : ℝ)) * (q2 : ℝ) - pairCov (q1 : ℝ) (q2 : ℝ) rho) = (q2 : ℝ) by ring]
    simp

/-- The one-step law of the first asset under the pair mass function is `Bernoulli(q1)`. -/
theorem pairPMF_toMeasure_map_fst (q1 q2 : ℝ≥0) (rho : ℝ) (hq1 : q1 ≤ 1)
    (h : ∀ b, 0 ≤ pairMass (q1 : ℝ) (q2 : ℝ) rho b) :
    (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure.map (fun b : Bool × Bool ↦ b.1)
      = coinMeasure q1 hq1 := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  show (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure.map Prod.fst {b} = coinMeasure q1 hq1 {b}
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b),
    measure_preimage_fst_singleton_eq_sum, coinMeasure_singleton q1 hq1 b]
  simpa using pairPMF_row_fst q1 q2 rho hq1 h b

/-- The one-step law of the second asset under the pair mass function is `Bernoulli(q2)`. -/
theorem pairPMF_toMeasure_map_snd (q1 q2 : ℝ≥0) (rho : ℝ) (hq2 : q2 ≤ 1)
    (h : ∀ b, 0 ≤ pairMass (q1 : ℝ) (q2 : ℝ) rho b) :
    (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure.map (fun b : Bool × Bool ↦ b.2)
      = coinMeasure q2 hq2 := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  show (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure.map Prod.snd {b} = coinMeasure q2 hq2 {b}
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b),
    measure_preimage_snd_singleton_eq_sum, coinMeasure_singleton q2 hq2 b]
  simpa using pairPMF_col_snd q1 q2 rho hq2 h b

/-- The first `N` step-pairs of a path. -/
def pairFlips (N : ℕ) (ω : ℕ → Bool × Bool) : Fin N → Bool × Bool := fun i ↦ ω i

lemma measurable_pairFlips (N : ℕ) : Measurable (pairFlips N) :=
  .of_eval fun i ↦ measurable_pi_apply (i : ℕ)

/-- **The marginals are the coin-flip laws.** The first asset's moves along the joint law are
i.i.d. `Bernoulli(q1)` flips: pushing the joint law forward under the first asset's move
sequence gives the one-asset coin-flip measure `coinFlipMeasure q1`. -/
theorem pairFlipMeasure_map_fst (q1 q2 : ℝ≥0) (rho : ℝ) (hq1 : q1 ≤ 1)
    (h : ∀ b, 0 ≤ pairMass (q1 : ℝ) (q2 : ℝ) rho b) :
    (pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h).map (fun ω n ↦ (ω n).1)
      = coinFlipMeasure q1 hq1 := by
  have hind : iIndepFun (fun (n : ℕ) (ω : ℕ → Bool × Bool) ↦ (ω n).1)
      (pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h) :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : Bool × Bool) ↦ x.1) (fun _ ↦ by fun_prop)
  rw [iIndepFun.map_fun_eq_infinitePi_map (fun _ ↦ by fun_prop) hind, coinFlipMeasure]
  refine congrArg Measure.infinitePi (funext fun n ↦ ?_)
  show (pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h).map
      (Function.comp (fun x : Bool × Bool ↦ x.1) (fun ω : ℕ → Bool × Bool ↦ ω n))
    = coinMeasure q1 hq1
  rw [← Measure.map_map
      (by fun_prop : Measurable (fun x : Bool × Bool ↦ x.1))
      (by fun_prop : Measurable (fun ω : ℕ → Bool × Bool ↦ ω n)), pairFlipMeasure]
  rw [congrArg (Measure.map (fun x : Bool × Bool ↦ x.1)) (Measure.infinitePi_map_eval _ n)]
  exact pairPMF_toMeasure_map_fst q1 q2 rho hq1 h

/-- The marginals are the coin-flip laws, second asset: the second asset's moves along the
joint law are i.i.d. `Bernoulli(q2)` flips. -/
theorem pairFlipMeasure_map_snd (q1 q2 : ℝ≥0) (rho : ℝ) (hq2 : q2 ≤ 1)
    (h : ∀ b, 0 ≤ pairMass (q1 : ℝ) (q2 : ℝ) rho b) :
    (pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h).map (fun ω n ↦ (ω n).2)
      = coinFlipMeasure q2 hq2 := by
  have hind : iIndepFun (fun (n : ℕ) (ω : ℕ → Bool × Bool) ↦ (ω n).2)
      (pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h) :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : Bool × Bool) ↦ x.2) (fun _ ↦ by fun_prop)
  rw [iIndepFun.map_fun_eq_infinitePi_map (fun _ ↦ by fun_prop) hind, coinFlipMeasure]
  refine congrArg Measure.infinitePi (funext fun n ↦ ?_)
  show (pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h).map
      (Function.comp (fun x : Bool × Bool ↦ x.2) (fun ω : ℕ → Bool × Bool ↦ ω n))
    = coinMeasure q2 hq2
  rw [← Measure.map_map
      (by fun_prop : Measurable (fun x : Bool × Bool ↦ x.2))
      (by fun_prop : Measurable (fun ω : ℕ → Bool × Bool ↦ ω n)), pairFlipMeasure]
  rw [congrArg (Measure.map (fun x : Bool × Bool ↦ x.2)) (Measure.infinitePi_map_eval _ n)]
  exact pairPMF_toMeasure_map_snd q1 q2 rho hq2 h

/-- The joint mass of the first `N` step-pairs is the product of the one-step masses. -/
theorem pairFlipMeasure_flips_preimage (q1 q2 : ℝ≥0) (rho : ℝ)
    (h : ∀ b, 0 ≤ pairMass (q1 : ℝ) (q2 : ℝ) rho b)
    (N : ℕ) (x : Fin N → Bool × Bool) :
    pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h (pairFlips N ⁻¹' {x})
      = ∏ i, ENNReal.ofReal (pairMass (q1 : ℝ) (q2 : ℝ) rho (x i)) := by
  set xext : ℕ → Bool × Bool := fun k ↦ if hh : k < N then x ⟨k, hh⟩ else (true, true)
    with hxext
  have hpi : pairFlips N ⁻¹' {x} = Set.pi (Finset.range N : Finset ℕ) fun k ↦ {xext k} := by
    ext ω
    constructor
    · intro hall k hk
      refine Set.mem_singleton_iff.2 ?_
      simp only [hxext]
      rw [dite_eq_left (mem_range.1 hk)]
      exact congrFun (Set.mem_singleton_iff.1 hall) ⟨k, mem_range.1 hk⟩
    · intro hall
      refine Set.mem_singleton_iff.2 (funext fun i ↦ ?_)
      have hp := hall i.1 (mem_range.2 i.2)
      rw [Set.mem_singleton_iff] at hp
      simp only [hxext] at hp
      rw [dite_eq_left i.2] at hp
      exact hp
  rw [pairFlipMeasure, hpi, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _),
    Finset.prod_range
      (fun k : ℕ ↦ (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure {xext k})]
  exact prod_congr rfl fun i _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pairPMF_apply]
    simp only [hxext]
    rw [dite_eq_left i.2]
end MathFin
