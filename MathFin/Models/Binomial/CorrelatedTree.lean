/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.Binomial.Model
public import MathFin.Models.Binomial.PathMeasure
public import MathFin.Models.Binomial.Binomial
public import MathFin.Models.Binomial.SnellEnvelope
public import MathFin.Pricing.DiscreteMarket
public import MathFin.Pricing.Market
public import MathFin.Probability.Martingales.TimeChange
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The two-asset binomial tree with correlated moves

Two assets on the same step grid, each moving up or down by its own factors, with the joint
one-step law carrying their correlation. The joint move of one step is the **correlated
Bernoulli pair** `pairMass q1 q2 rho`: the four cell masses with Bernoulli marginals `q1`, `q2`
and joint up-and-up mass exceeding the independent product by the correlation term
`rho * pairSd q1 q2` (`pairCov`). The table is the unique one with those marginals and joint
up mass (`pairMass_unique`: for a free joint up-mass the marginals determine the other three
cells). The covariance of the two move indicators is exactly `pairCov` (`pairMass_covariance`),
and `rho` is defined as that covariance over `pairSd`, the product of the indicator standard
deviations for marginals strictly inside `[0, 1]`. A correlated pair exists exactly when
`pairCov` lies between the two sharp bounds of `pairMass_nonneg_iff`: at the upper bound the
joint law is comonotone (up-up mass `min q1 q2`) and at the lower bound countermonotone, the
two-point grid instance of the classical sharp bounds on a joint law with given marginals
(Tankov).

The path machinery for the step-pair alphabet `Bool × Bool` (`PairAdaptedAt`, `pairFiltration`,
`condExp_pairFiltration_succ`, `martingale_pair_of_oneStep`) parallels `PathAdaptedAt`,
`flipFiltration` and `martingale_of_oneStep` of the one-asset tree; generalising both to a
finite alphabet is a follow-up.

On the paths `omega : Nat → Bool × Bool` of step-pairs drawn i.i.d. from that pair
(`pairFlipMeasure`), each asset's own moves are i.i.d. Bernoulli: pushing the joint law forward
under either asset's move sequence gives the one-asset coin-flip measure
`coinFlipMeasure q1`, `coinFlipMeasure q2` (`pairFlipMeasure_map_fst`,
`pairFlipMeasure_map_snd`), which is what makes the marginals of the two-asset tree the
one-asset tree's marginals. The **two-asset market** `twoAssetMarket` trades both spots
(`twoSpot1`, `twoSpot2`, each a `spotPath` read off one flip of each step-pair) against the
money market `e^{r n}`. Under no-arbitrage for each asset, the joint law with marginals the two
risk-neutral up-probabilities `crrUpProb (u i) (d i) r` and a strictly feasible correlation is a
pricing measure of the market at every horizon
(`isPricingMeasure_pairFlipMeasure`): each deflated spot is a pair-filtration martingale
(`martingale_pair_discountedSpot1`, `martingale_pair_discountedSpot2`), because the four-cell
node average of one asset's discounted spot collapses to that asset's two-cell average
(`pairMass_firstCoordMoment`, `pairMass_secondCoordMoment`), and the joint law and the physical
law are equivalent on the information of the horizon
(`pairFlipMeasure_trim_equiv`).

An option on the joint moves is priced by the finite sum over the `2^N` step-pair patterns
weighted by the products of the one-step masses (`integral_comp_pairFlips`,
`price_twoAssetMarket_pay`), and at one step the discounted price is the discounted four-cell
table (`twoAssetPrice_oneStep`). Incompleteness is visible in the statement: the pricing measure
is a one-parameter family indexed by the feasible correlation, so options on the joint moves
have a correlation spread the single-asset tree does not.

Hull's three approaches to modeling two correlated variables on a tree are transforming to
uncorrelated variables, adjusting the node positions, and adjusting the probabilities
(OFOD 11th ed., §27.7); this module formalizes the third: the marginals stay the CRR
one-asset probabilities and the correlation enters the joint probabilities.

## Main definitions

* `pairMass q1 q2 rho`: the one-step joint mass table of the two assets' moves.
* `pairSd`, `pairCov`: the covariance scale and the correlation term of a Bernoulli pair.
* `pairPMF`, `pairFlipMeasure`: the pair as a mass function on `Bool × Bool`, and its i.i.d.
  product as the joint law on the step-pair paths.
* `pairFiltration`, `PairAdaptedAt`: the pair-step filtration and adaptedness on it.
* `twoSpot1`, `twoSpot2`: the two assets' spot paths along the step-pairs.
* `twoAssetMarket`: the two-asset binomial market as a `Market (Fin 2)`.

## Main results

* `pairMass_marginal_row`, `pairMass_marginal_col`, `pairMass_sum`: marginals are Bernoulli,
  for any parameters.
* `pairMass_unique`: the table is the unique one with its marginals and joint up mass.
* `pairMass_covariance`: the move indicators' covariance is `pairCov`, that is `rho` times
  `pairSd`.
* `pairMass_nonneg_iff`: feasibility ↔ `rho` between the comonotone and countermonotone
  bounds (Fréchet–Hoeffding on the two-point grid).
* `pairFlipMeasure_map_fst`, `pairFlipMeasure_map_snd`: each asset's moves alone are the
  one-asset coin-flip law.
* `martingale_pair_discountedSpot1`, `martingale_pair_discountedSpot2`: each deflated spot is a
  joint-law martingale.
* `isPricingMeasure_pairFlipMeasure`: the joint law with CRR marginals prices the two-asset
  market.
* `integral_comp_pairFlips`, `twoAssetPrice_oneStep`, `price_twoAssetMarket_pay`: the price of
  an option on the joint moves.

## References

* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], §27.7 (Modeling Two
  Correlated Variables Using a 3-Dimensional Tree; cited for the three-approaches framing only,
  the formulas of that section were not consulted and the joint probabilities here are derived
  in this module)
* [P. Tankov, *Improved Frechet bounds and model-free pricing of multi-asset options*][Tankov2010],
  (the classical Fréchet–Hoeffding bounds this feasibility theorem instantiates)
* [J. C. Cox, S. A. Ross and M. Rubinstein, *Option pricing: a simplified
  approach*][CoxRossRubinstein1979]
* [S. E. Shreve, *Stochastic Calculus for Finance I: The Binomial Asset Pricing Model*][ShreveSCFI],
  ch. 1-2

## Tags

two-asset tree, correlated Bernoulli pair, Fréchet–Hoeffding bounds, joint move,
pricing measure, multi-asset binomial, MSC 91G20, MSC 60G42, JEL G13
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
`q1` and asset `2` with probability `q2` (the marginals are Bernoulli,
`pairMass_marginal_row`, `pairMass_marginal_col`), and the joint up-and-up mass carries the
correlation term `pairCov q1 q2 rho`
(`pairMass_unique`: the marginals and a free joint up-mass determine the table). -/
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

/-- **The row/column sums.** Each row of the table sums to `q1` and each column to `q2`, for
any parameters; for `q1, q2 ∈ [0, 1]` these are the Bernoulli marginals of the two assets'
moves (outside that range the sums are the same identities, but no longer marginals of
anything). -/
theorem pairMass_marginal_row (q1 q2 rho : ℝ) (x : Bool) :
    ∑ b : Bool, pairMass q1 q2 rho (x, b) = if x then q1 else 1 - q1 := by
  cases x <;> simp <;> ring

/-- The column sums of the table are the Bernoulli marginal of the second asset. -/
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
= \rho \sqrt{q_1 (1 - q_1) q_2 (1 - q_2)}$. For marginals strictly inside `[0, 1]`, `pairSd` is
the product of the indicator standard deviations (`pairSd_pos`), and `rho` is defined as the
covariance over that product. -/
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
    change ((1 : ℝ≥0) : ℝ≥0∞) - (q1 : ℝ≥0∞) = ENNReal.ofReal (1 - (q1 : ℝ))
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
    change ((1 : ℝ≥0) : ℝ≥0∞) - (q2 : ℝ≥0∞) = ENNReal.ofReal (1 - (q2 : ℝ))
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
  change (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure.map Prod.fst {b} = coinMeasure q1 hq1 {b}
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b),
    measure_preimage_fst_singleton_eq_sum, coinMeasure_singleton q1 hq1 b]
  simpa using pairPMF_row_fst q1 q2 rho hq1 h b

/-- The one-step law of the second asset under the pair mass function is `Bernoulli(q2)`. -/
theorem pairPMF_toMeasure_map_snd (q1 q2 : ℝ≥0) (rho : ℝ) (hq2 : q2 ≤ 1)
    (h : ∀ b, 0 ≤ pairMass (q1 : ℝ) (q2 : ℝ) rho b) :
    (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure.map (fun b : Bool × Bool ↦ b.2)
      = coinMeasure q2 hq2 := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  change (pairPMF (q1 : ℝ) (q2 : ℝ) rho h).toMeasure.map Prod.snd {b} = coinMeasure q2 hq2 {b}
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b),
    measure_preimage_snd_singleton_eq_sum, coinMeasure_singleton q2 hq2 b]
  simpa using pairPMF_col_snd q1 q2 rho hq2 h b

/-- The first `N` step-pairs of a path. -/
def pairFlips (N : ℕ) (ω : ℕ → Bool × Bool) : Fin N → Bool × Bool := fun i ↦ ω i

/-- The first-`N`-step-pairs map is measurable. -/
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
  change (pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h).map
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
  change (pairFlipMeasure (q1 : ℝ) (q2 : ℝ) rho h).map
      (Function.comp (fun x : Bool × Bool ↦ x.2) (fun ω : ℕ → Bool × Bool ↦ ω n))
    = coinMeasure q2 hq2
  rw [← Measure.map_map
      (by fun_prop : Measurable (fun x : Bool × Bool ↦ x.2))
      (by fun_prop : Measurable (fun ω : ℕ → Bool × Bool ↦ ω n)), pairFlipMeasure]
  rw [congrArg (Measure.map (fun x : Bool × Bool ↦ x.2)) (Measure.infinitePi_map_eval _ n)]
  exact pairPMF_toMeasure_map_snd q1 q2 rho hq2 h

/-- The joint mass of the first `N` step-pairs is the product of the one-step masses. -/
theorem pairFlipMeasure_flips_preimage {q1 q2 rho : ℝ}
    (h : ∀ b, 0 ≤ pairMass q1 q2 rho b)
    (N : ℕ) (x : Fin N → Bool × Bool) :
    pairFlipMeasure q1 q2 rho h (pairFlips N ⁻¹' {x})
      = ∏ i, ENNReal.ofReal (pairMass q1 q2 rho (x i)) := by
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
      (fun k : ℕ ↦ (pairPMF q1 q2 rho h).toMeasure {xext k})]
  exact prod_congr rfl fun i _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pairPMF_apply]
    simp only [hxext]
    rw [dite_eq_left i.2]

/-! ### The pair filtration and the martingale property -/

/-- A real function of a two-asset flip path is **`n`-adapted** when it depends only on the
first `n` step-pairs. -/
def PairAdaptedAt (n : ℕ) (X : (ℕ → Bool × Bool) → ℝ) : Prop :=
  ∀ ω ω' : ℕ → Bool × Bool, (∀ i, i < n → ω i = ω' i) → X ω = X ω'

/-- Fixing the `n`-th step-pair of a function of the first `n + 1` leaves a function of the
first `n`. -/
lemma PairAdaptedAt.fixFlip {n : ℕ} {f : (ℕ → Bool × Bool) → ℝ} (hf : PairAdaptedAt (n + 1) f)
    (b : Bool × Bool) : PairAdaptedAt n fun ω ↦ f (Function.update ω n b) := fun ω ω' h ↦
  hf _ _ fun i hi ↦ by
    rcases eq_or_ne i n with rfl | hin
    · simp
    · rw [Function.update_of_ne hin, Function.update_of_ne hin]
      exact h i (by omega)

/-- A function of the first `m` step-pairs is a function of the first `n`, for `m ≤ n`. -/
lemma PairAdaptedAt.mono {m n : ℕ} {X : (ℕ → Bool × Bool) → ℝ} (hmn : m ≤ n) :
    PairAdaptedAt m X → PairAdaptedAt n X :=
  fun h ω ω' hω ↦ h ω ω' fun i hi ↦ hω i (hi.trans_le hmn)

/-- A pointwise scalar multiple of an adapted function is adapted. -/
lemma PairAdaptedAt.const_mul {n : ℕ} {f : (ℕ → Bool × Bool) → ℝ} (c : ℝ) (hf : PairAdaptedAt n f) :
    PairAdaptedAt n fun ω ↦ c * f ω := fun ω ω' h ↦ by
  change c * f ω = c * f ω'
  rw [hf ω ω' h]

/-- The natural filtration of the step-pairs, `𝓕ₙ = σ(ω₀, …, ω_{n−1})`. -/
def pairFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool × Bool)) where
  seq n := MeasurableSpace.comap (pairFlips n) inferInstance
  mono' m n hmn := by
    have : pairFlips m
        = (fun x : Fin n → Bool × Bool ↦ fun i : Fin m ↦ x (Fin.castLE hmn i)) ∘ pairFlips n :=
      rfl
    dsimp only
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  le' n := (measurable_pairFlips n).comap_le

/-- An `n`-adapted function factors through the first `n` step-pairs. -/
lemma PairAdaptedAt.eq_comp_pairFlips {n : ℕ} {f : (ℕ → Bool × Bool) → ℝ} (hf : PairAdaptedAt n f) :
    f = (fun x : Fin n → Bool × Bool ↦
          f fun k : ℕ ↦ if hk : k < n then x ⟨k, hk⟩ else (true, true)) ∘ pairFlips n :=
  funext fun ω ↦ hf _ _ fun i hi ↦ by simp [pairFlips, hi]

/-- **The measurable functions of the pair filtration are the adapted ones.** -/
theorem stronglyMeasurable_pairFiltration_iff {n : ℕ} {f : (ℕ → Bool × Bool) → ℝ} :
    StronglyMeasurable[pairFiltration n] f ↔ PairAdaptedAt n f := by
  constructor
  · intro hf ω ω' h
    obtain ⟨t, -, ht⟩ := hf.measurable (measurableSet_singleton (f ω))
    have hω : pairFlips n ω ∈ t := by
      have : ω ∈ f ⁻¹' {f ω} := rfl
      rwa [← ht] at this
    have hfl : pairFlips n ω' = pairFlips n ω := funext fun i ↦ (h i i.2).symm
    have hω' : ω' ∈ f ⁻¹' {f ω} := by
      rw [← ht]
      exact (show pairFlips n ω' ∈ t by rw [hfl]; exact hω)
    exact hω'.symm
  · intro hf
    rw [hf.eq_comp_pairFlips]
    exact ((measurable_of_countable _).comp (comap_measurable (pairFlips n))).stronglyMeasurable


/-! ### The node average -/

section NodeAverage

variable {q1 q2 rho : ℝ} (h : ∀ b, 0 ≤ pairMass q1 q2 rho b)

/-- An adapted function of the step-pairs is integrable: it takes finitely many values. -/
lemma PairAdaptedAt.integrable {n : ℕ} {f : (ℕ → Bool × Bool) → ℝ} (hf : PairAdaptedAt n f) :
    Integrable f (pairFlipMeasure q1 q2 rho h) := by
  rw [hf.eq_comp_pairFlips]
  exact Integrable.of_finite.comp_measurable (measurable_pairFlips n)

/-- The `n`-th step-pair is independent of the first `n` step-pairs. -/
lemma indep_pairFlip_pairFiltration (n : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → Bool × Bool ↦ ω n) inferInstance) (pairFiltration n)
      (pairFlipMeasure q1 q2 rho h) := by
  have hInd : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool × Bool) ↦ ω i)
      (pairFlipMeasure q1 q2 rho h) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ (pairPMF q1 q2 rho h).toMeasure)
      (X := fun (_ : ℕ) (x : Bool × Bool) ↦ x) (fun _ ↦ by fun_prop)
  exact (hInd.indepFun_finset {n} (range n) (by simp) fun i ↦ measurable_pi_apply i).comp
    (φ := fun x : ↥({n} : Finset ℕ) → Bool × Bool ↦ x (Subtype.mk n (mem_singleton_self n)))
    (ψ := fun x : ↥(range n) → Bool × Bool ↦ fun i : Fin n ↦
      x (Subtype.mk (i : ℕ) (mem_range.2 i.2)))
    (measurable_pi_apply (X := fun _ : ↥({n} : Finset ℕ) ↦ Bool × Bool)
      ⟨n, mem_singleton_self n⟩)
    (by fun_prop)

/-- The expected value of the `n`-th step-pair's indicator is its one-step mass. -/
lemma integral_pairFlip_indicator (n : ℕ) (b : Bool × Bool) :
    ∫ ω, (if ω n = b then (1 : ℝ) else 0) ∂pairFlipMeasure q1 q2 rho h
      = pairMass q1 q2 rho b := by
  have hmap : (pairFlipMeasure q1 q2 rho h).map (fun ω ↦ ω n)
      = (pairPMF q1 q2 rho h).toMeasure :=
    Measure.infinitePi_map_eval _ n
  have hI := integral_map (μ := pairFlipMeasure q1 q2 rho h)
    (φ := fun ω : ℕ → Bool × Bool ↦ ω n)
    (f := fun x : Bool × Bool ↦ if x = b then (1 : ℝ) else 0)
    (measurable_pi_apply n).aemeasurable (measurable_of_countable _).aestronglyMeasurable
  rw [hmap] at hI
  refine hI.symm.trans ?_
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, pairPMF_apply, ENNReal.toReal_ofReal (h b), Finset.sum_ite_eq']

/-- Finitely many almost-sure equalities add up to one between the sums. -/
lemma eventualSum_congr {ι : Type*} {s : Finset ι} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : ι → Ω → ℝ} (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.EventuallyEq.rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The conditional expectation given the first `n` step-pairs of an `(n + 1)`-adapted function
is the four-cell node average of its children under the joint law. -/
theorem condExp_pairFiltration_succ {n : ℕ} {f : (ℕ → Bool × Bool) → ℝ}
    (hf : PairAdaptedAt (n + 1) f) :
    (pairFlipMeasure q1 q2 rho h)[f | pairFiltration n] =ᵐ[pairFlipMeasure q1 q2 rho h]
      fun ω ↦ ∑ b : Bool × Bool, pairMass q1 q2 rho b * f (Function.update ω n b) := by
  set μ := pairFlipMeasure q1 q2 rho h with hμ
  have hA (b : Bool × Bool) : PairAdaptedAt n fun ω ↦ f (Function.update ω n b) := hf.fixFlip b
  have hdec : f = ∑ b : Bool × Bool,
      (fun ω ↦ f (Function.update ω n b)) *
        (fun ω ↦ (if ω n = b then (1 : ℝ) else 0)) := by
    funext ω
    rw [Finset.sum_apply]
    rcases hωn : ω n with ⟨c1, c2⟩
    have hup : Function.update ω n ⟨c1, c2⟩ = ω := by
      rw [← hωn]
      simp
    simp only [Pi.mul_apply, mul_ite, mul_one, mul_zero, hωn]
    have hzero : ∀ b ∈ (Finset.univ : Finset (Bool × Bool)), b ≠ (c1, c2) →
        ((if (c1, c2) = b then f (Function.update ω n b) else (0 : ℝ)) = 0) := by
      intro b _ hb
      have hnb : ¬((c1, c2) = b) := fun hc ↦ hb hc.symm
      simp [hnb]
    rw [Finset.sum_eq_single (c1, c2) hzero (by simp)]
    simp [hup]
  have hind_sm (b : Bool × Bool) :
      StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool × Bool ↦ ω n) inferInstance]
        (fun ω : ℕ → Bool × Bool ↦ (if ω n = b then (1 : ℝ) else 0)) :=
    ((measurable_of_countable
        (fun x : Bool × Bool ↦ if x = b then (1 : ℝ) else 0)).comp
      (comap_measurable fun ω : ℕ → Bool × Bool ↦ ω n)).stronglyMeasurable
  have hind_int (b : Bool × Bool) :
      Integrable (fun ω : ℕ → Bool × Bool ↦ (if ω n = b then (1 : ℝ) else 0)) μ :=
    Integrable.of_finite.comp_measurable
      (g := fun x : Bool × Bool ↦ if x = b then (1 : ℝ) else 0) (measurable_pi_apply n)
  have hind_cond (b : Bool × Bool) :
      μ[(fun ω : ℕ → Bool × Bool ↦ (if ω n = b then (1 : ℝ) else 0)) | pairFiltration n]
        =ᵐ[μ] fun _ ↦ pairMass q1 q2 rho b :=
      (condExp_indep_eq (measurable_pi_apply n).comap_le (pairFiltration.le n) (hind_sm b)
        (indep_pairFlip_pairFiltration h n)).trans
        (by rw [integral_pairFlip_indicator h n b])
  have hterm_adapted (b : Bool × Bool) :
      PairAdaptedAt (n + 1)
        ((fun ω ↦ f (Function.update ω n b)) *
          (fun ω ↦ (if ω n = b then (1 : ℝ) else 0))) := by
    intro ω ω' hω
    have heq := PairAdaptedAt.mono (n.le_succ) (hf.fixFlip b) ω ω' hω
    simp only [Pi.mul_apply, heq, hω n (Nat.lt_succ_self n)]
  refine (condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrFun hdec ω)).trans ?_
  refine (condExp_finsetSum (fun b _ ↦ (hterm_adapted b).integrable h) _).trans ?_
  refine (eventualSum_congr
    (g := fun b ω ↦ f (Function.update ω n b) * pairMass q1 q2 rho b)
    (fun b _ ↦ ?_)).trans ?_
  · refine (condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_pairFiltration_iff.2 (hA b))
        ((hterm_adapted b).integrable h) (hind_int b)
        (m := pairFiltration n)).trans ?_
    filter_upwards [hind_cond b] with ω hω
    exact congrArg (fun c : ℝ ↦ f (Function.update ω n b) * c) hω
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    change (∑ i : Bool × Bool,
      fun ω' ↦ f (Function.update ω' n i) * pairMass q1 q2 rho i) ω
        = ∑ b : Bool × Bool, pairMass q1 q2 rho b * f (Function.update ω n b)
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

end NodeAverage


/-- **One-step node averages make a pair-space martingale.** A path process adapted to the
step-pairs whose node averages close up,
`∑_b pairMass(b) · M_{n+1}(ω with flip n replaced by b) = M_n(ω)`, is a Mathlib `Martingale` for
the pair filtration under the joint law. -/
theorem martingale_pair_of_oneStep {q1 q2 rho : ℝ} (h : ∀ b, 0 ≤ pairMass q1 q2 rho b)
    {M : ℕ → (ℕ → Bool × Bool) → ℝ}
    (hM : ∀ n, PairAdaptedAt n (M n))
    (hstep : ∀ n ω, ∑ b : Bool × Bool, pairMass q1 q2 rho b * M (n + 1) (Function.update ω n b)
      = M n ω) :
    Martingale M pairFiltration (pairFlipMeasure q1 q2 rho h) :=
  martingale_nat (fun n ↦ stronglyMeasurable_pairFiltration_iff.2 (hM n))
    (fun n ↦ (hM n).integrable h) fun n ↦
      ((condExp_pairFiltration_succ h (hM (n + 1))).trans
        (ae_of_all _ (hstep n))).symm

/-! ### The two-asset tree -/

/-- The weighted one-step moment of the first asset's move. -/
lemma pairMass_firstCoordMoment (q1 q2 rho a b : ℝ) :
    ∑ x : Bool × Bool, pairMass q1 q2 rho x * (if x.1 then a else b)
      = q1 * a + (1 - q1) * b := by
  simp only [Fintype.sum_prod_type]
  simp
  ring

/-- The weighted one-step moment of the second asset's move. -/
lemma pairMass_secondCoordMoment (q1 q2 rho a b : ℝ) :
    ∑ x : Bool × Bool, pairMass q1 q2 rho x * (if x.2 then a else b)
      = q2 * a + (1 - q2) * b := by
  simp only [Fintype.sum_prod_type]
  simp
  ring

/-- The spot of the first asset (reading the first flip of each step-pair) after `k` steps. -/
noncomputable def twoSpot1 (S₀ u d : Fin 2 → ℝ) (k : ℕ) (ω : ℕ → Bool × Bool) : ℝ :=
  spotPath (S₀ 0) (u 0) (d 0) k (fun n ↦ (ω n).1)

/-- The spot of the second asset (reading the second flip of each step-pair). -/
noncomputable def twoSpot2 (S₀ u d : Fin 2 → ℝ) (k : ℕ) (ω : ℕ → Bool × Bool) : ℝ :=
  spotPath (S₀ 1) (u 1) (d 1) k (fun n ↦ (ω n).2)

/-- Updating step `n` of the path changes the first asset's spot at step `n + 1` by one factor. -/
lemma twoSpot1_update_succ (S₀ u d : Fin 2 → ℝ) (n : ℕ) (ω : ℕ → Bool × Bool) (b : Bool × Bool) :
    twoSpot1 S₀ u d (n + 1) (Function.update ω n b)
      = twoSpot1 S₀ u d n ω * (if b.1 then u 0 else d 0) := by
  have hproj : (fun m ↦ (Function.update ω n b m).1)
      = Function.update (fun m ↦ (ω m).1) n b.1 := by
    funext m
    by_cases h : m = n
    · subst h
      simp
    · simp [Function.update_of_ne h]
  change spotPath (S₀ 0) (u 0) (d 0) (n + 1) (fun m ↦ (Function.update ω n b m).1)
      = spotPath (S₀ 0) (u 0) (d 0) n (fun m ↦ (ω m).1) * (if b.1 then u 0 else d 0)
  rw [hproj, spotPath_update_succ]

/-- Updating step `n` of the path changes the second asset's spot at step `n + 1` by one factor. -/
lemma twoSpot2_update_succ (S₀ u d : Fin 2 → ℝ) (n : ℕ) (ω : ℕ → Bool × Bool) (b : Bool × Bool) :
    twoSpot2 S₀ u d (n + 1) (Function.update ω n b)
      = twoSpot2 S₀ u d n ω * (if b.2 then u 1 else d 1) := by
  have hproj : (fun m ↦ (Function.update ω n b m).2)
      = Function.update (fun m ↦ (ω m).2) n b.2 := by
    funext m
    by_cases h : m = n
    · subst h
      simp
    · simp [Function.update_of_ne h]
  change spotPath (S₀ 1) (u 1) (d 1) (n + 1) (fun m ↦ (Function.update ω n b m).2)
      = spotPath (S₀ 1) (u 1) (d 1) n (fun m ↦ (ω m).2) * (if b.2 then u 1 else d 1)
  rw [hproj, spotPath_update_succ]

/-- The first asset's spot at step `k` is `k`-adapted. -/
lemma pairAdaptedAt_twoSpot1 (S₀ u d : Fin 2 → ℝ) (k : ℕ) :
    PairAdaptedAt k (twoSpot1 S₀ u d k) := by
  intro ω ω' hω
  exact pathAdaptedAt_spotPath (S₀ 0) (u 0) (d 0) k (fun n ↦ (ω n).1) (fun n ↦ (ω' n).1)
    (fun m hm ↦ by simp [hω m hm])

/-- The second asset's spot at step `k` is `k`-adapted. -/
lemma pairAdaptedAt_twoSpot2 (S₀ u d : Fin 2 → ℝ) (k : ℕ) :
    PairAdaptedAt k (twoSpot2 S₀ u d k) := by
  intro ω ω' hω
  exact pathAdaptedAt_spotPath (S₀ 1) (u 1) (d 1) k (fun n ↦ (ω n).2) (fun n ↦ (ω' n).2)
    (fun m hm ↦ by simp [hω m hm])


/-! ### The two-asset martingale property -/

section NodeAverage

variable {q1 q2 rho : ℝ} (h : ∀ b, 0 ≤ pairMass q1 q2 rho b)

/-- **The discounted spot of the first asset is a martingale** of the pair filtration under the
joint law, when `q1` is the first asset's risk-neutral up-probability: the node average over the
four joint moves collapses to the first asset's node average (`pairMass_firstCoordMoment`,
`crrUpProb_mul_up_add`). -/
theorem martingale_pair_discountedSpot1 (S₀ u d : Fin 2 → ℝ) (r : ℝ)
    (hna : BinomialNoArb (u 0) (d 0) r) (hqcrr : crrUpProb (u 0) (d 0) r = (q1 : ℝ)) :
    Martingale (fun (n : ℕ) ω ↦ Real.exp (-(r * n)) * twoSpot1 S₀ u d n ω)
      pairFiltration (pairFlipMeasure q1 q2 rho h) := by
  refine martingale_pair_of_oneStep h (fun n ↦ PairAdaptedAt.const_mul _
    (pairAdaptedAt_twoSpot1 S₀ u d n)) (fun n ω ↦ ?_)
  have hspot : ∀ b : Bool × Bool,
      twoSpot1 S₀ u d (n + 1) (Function.update ω n b)
        = twoSpot1 S₀ u d n ω * (if b.1 then u 0 else d 0) := twoSpot1_update_succ S₀ u d n ω
  have hstep : ∀ b : Bool × Bool,
      pairMass q1 q2 rho b * (Real.exp (-(r * ((n + 1 : ℕ) : ℝ))) * twoSpot1 S₀ u d (n + 1)
          (Function.update ω n b))
        = Real.exp (-(r * ((n + 1 : ℕ) : ℝ))) * twoSpot1 S₀ u d n ω
          * (pairMass q1 q2 rho b * (if b.1 then u 0 else d 0)) := by
    intro b
    rw [hspot b]
    ring
  refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ hstep b) ?_
  rw [← Finset.mul_sum, pairMass_firstCoordMoment (q1 : ℝ) (q2 : ℝ) rho (u 0) (d 0), ← hqcrr,
    crrUpProb_mul_up_add (u 0) (d 0) r hna]
  rw [show -(r * (n + 1 : ℕ)) = -(r * n) + -r by push_cast; ring, Real.exp_add]
  have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp (-(r * n)) * (twoSpot1 S₀ u d n ω * he)

/-- **The discounted spot of the second asset is a martingale** of the pair filtration under the
joint law, when `q2` is the second asset's risk-neutral up-probability. -/
theorem martingale_pair_discountedSpot2 (S₀ u d : Fin 2 → ℝ) (r : ℝ)
    (hna : BinomialNoArb (u 1) (d 1) r) (hqcrr : crrUpProb (u 1) (d 1) r = (q2 : ℝ)) :
    Martingale (fun (n : ℕ) ω ↦ Real.exp (-(r * n)) * twoSpot2 S₀ u d n ω)
      pairFiltration (pairFlipMeasure q1 q2 rho h) := by
  refine martingale_pair_of_oneStep h (fun n ↦ PairAdaptedAt.const_mul _
    (pairAdaptedAt_twoSpot2 S₀ u d n)) (fun n ω ↦ ?_)
  have hspot : ∀ b : Bool × Bool,
      twoSpot2 S₀ u d (n + 1) (Function.update ω n b)
        = twoSpot2 S₀ u d n ω * (if b.2 then u 1 else d 1) := twoSpot2_update_succ S₀ u d n ω
  have hstep : ∀ b : Bool × Bool,
      pairMass q1 q2 rho b * (Real.exp (-(r * ((n + 1 : ℕ) : ℝ))) * twoSpot2 S₀ u d (n + 1)
          (Function.update ω n b))
        = Real.exp (-(r * ((n + 1 : ℕ) : ℝ))) * twoSpot2 S₀ u d n ω
          * (pairMass q1 q2 rho b * (if b.2 then u 1 else d 1)) := by
    intro b
    rw [hspot b]
    ring
  refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ hstep b) ?_
  rw [← Finset.mul_sum, pairMass_secondCoordMoment (q1 : ℝ) (q2 : ℝ) rho (u 1) (d 1), ← hqcrr,
    crrUpProb_mul_up_add (u 1) (d 1) r hna]
  rw [show -(r * (n + 1 : ℕ)) = -(r * n) + -r by push_cast; ring, Real.exp_add]
  have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp (-(r * n)) * (twoSpot2 S₀ u d n ω * he)

end NodeAverage

/-! ### The two-asset market and its pricing measure -/

/-- **The two-asset binomial market**: both spots move along the step-pairs of the same path,
asset `0` reading the first flip of each pair and asset `1` the second, discounted at `r` per
step. -/
noncomputable def twoAssetMarket (P : Measure (ℕ → Bool × Bool)) (S₀ u d : Fin 2 → ℝ)
    (r h : ℝ) (hh : 0 ≤ h) : Market (Fin 2) (ℕ → Bool × Bool) where
  P := P
  𝓕 := pairFiltration.comp (Contracts.Binomial.monotone_floor_div hh)
  asset := fun i t ω ↦
    if i = 0 then twoSpot1 S₀ u d ⌊(t : ℝ) / h⌋₊ ω else twoSpot2 S₀ u d ⌊(t : ℝ) / h⌋₊ ω
  numeraire t _ := Real.exp (r * ⌊(t : ℝ) / h⌋₊)
  numeraire_pos _ _ := Real.exp_pos _
  asset_adapted i t := by
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact stronglyMeasurable_pairFiltration_iff.2
        (pairAdaptedAt_twoSpot1 S₀ u d ⌊(t : ℝ) / h⌋₊)
    · exact stronglyMeasurable_pairFiltration_iff.2
        (pairAdaptedAt_twoSpot2 S₀ u d ⌊(t : ℝ) / h⌋₊)
  numeraire_adapted _ := stronglyMeasurable_const

/-- The deflated spot of each asset of the two-asset market is the discounted spot along the
step count. -/
theorem twoAssetMarket_deflated (P : Measure (ℕ → Bool × Bool)) (S₀ u d : Fin 2 → ℝ) (r h : ℝ)
    (hh : 0 ≤ h) (i : Fin 2) (t : ℝ≥0) :
    (twoAssetMarket P S₀ u d r h hh).deflated i t
      = fun ω ↦ Real.exp (-(r * ⌊(t : ℝ) / h⌋₊)) *
          (if i = 0 then twoSpot1 S₀ u d ⌊(t : ℝ) / h⌋₊ ω
            else twoSpot2 S₀ u d ⌊(t : ℝ) / h⌋₊ ω) := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> funext ω <;>
    simp [Market.deflated, twoAssetMarket, div_eq_inv_mul, Real.exp_neg]

/-- With every cell mass positive, each pattern of the first `N` step-pairs has positive
probability under the joint law. -/
theorem pairFlipMeasure_flips_preimage_pos {q1 q2 rho : ℝ}
    (hpos : ∀ b, 0 < pairMass q1 q2 rho b) (N : ℕ) (x : Fin N → Bool × Bool) :
    0 < pairFlipMeasure q1 q2 rho (fun b ↦ le_of_lt (hpos b)) (pairFlips N ⁻¹' {x}) := by
  rw [pairFlipMeasure_flips_preimage,
    ← ENNReal.ofReal_prod_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦ le_of_lt (hpos (x i)))]
  exact ENNReal.ofReal_pos.2 (prod_pos fun i _ ↦ hpos (x i))

/-- **Strictly positive pairs are equivalent on the flips made by the horizon.** When every
one-step mass is strictly positive under both pairs, the laws of the first `n` step-pairs are
mutually absolutely continuous. -/
theorem map_pairFlips_equiv {p1 p2 q1 q2 rhoP rho : ℝ}
    (hposP : ∀ b, 0 < pairMass p1 p2 rhoP b) (hposQ : ∀ b, 0 < pairMass q1 q2 rho b) (n : ℕ) :
    (pairFlipMeasure q1 q2 rho (fun b ↦ le_of_lt (hposQ b))).map (pairFlips n)
        ≪ (pairFlipMeasure p1 p2 rhoP (fun b ↦ le_of_lt (hposP b))).map (pairFlips n)
      ∧ (pairFlipMeasure p1 p2 rhoP (fun b ↦ le_of_lt (hposP b))).map (pairFlips n)
        ≪ (pairFlipMeasure q1 q2 rho (fun b ↦ le_of_lt (hposQ b))).map (pairFlips n) := by
  have hs1 : ∀ x : Fin n → Bool × Bool,
      0 < (pairFlipMeasure p1 p2 rhoP (fun b ↦ le_of_lt (hposP b))).map (pairFlips n) {x} := by
    intro x
    rw [Measure.map_apply (measurable_pairFlips n) (measurableSet_singleton x)]
    exact pairFlipMeasure_flips_preimage_pos hposP n x
  have hs2 : ∀ x : Fin n → Bool × Bool,
      0 < (pairFlipMeasure q1 q2 rho (fun b ↦ le_of_lt (hposQ b))).map (pairFlips n) {x} := by
    intro x
    rw [Measure.map_apply (measurable_pairFlips n) (measurableSet_singleton x)]
    exact pairFlipMeasure_flips_preimage_pos hposQ n x
  have hempty (S : Set (Fin n → Bool × Bool)) (nu : Measure (ℕ → Bool × Bool))
      (hpos : ∀ x : Fin n → Bool × Bool, 0 < nu.map (pairFlips n) {x})
      (h0 : nu.map (pairFlips n) S = 0) : S = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ : S.Nonempty := Set.nonempty_iff_ne_empty.2 hne
    have hxpos : 0 < nu.map (pairFlips n) {x} := hpos x
    have hle : nu.map (pairFlips n) {x} ≤ nu.map (pairFlips n) S :=
      measure_mono (Set.singleton_subset_iff.2 hx)
    rw [h0] at hle
    have hzx : nu.map (pairFlips n) {x} = 0 := le_antisymm hle (by positivity)
    rw [hzx] at hxpos
    exact absurd hxpos (by simp)
  refine ⟨Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_,
    Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_⟩
  · rw [hempty S _ hs1 h0, measure_empty]
  · rw [hempty S _ hs2 h0, measure_empty]

/-- **Strictly positive pairs are mutually absolutely continuous on the information of the
first `n` step-pairs.** -/
theorem pairFlipMeasure_trim_equiv {p1 p2 q1 q2 rhoP rho : ℝ}
    (hposP : ∀ b, 0 < pairMass p1 p2 rhoP b) (hposQ : ∀ b, 0 < pairMass q1 q2 rho b) (n : ℕ) :
    (pairFlipMeasure q1 q2 rho (fun b ↦ le_of_lt (hposQ b))).trim (pairFiltration.le n)
        ≪ (pairFlipMeasure p1 p2 rhoP (fun b ↦ le_of_lt (hposP b))).trim (pairFiltration.le n)
      ∧ (pairFlipMeasure p1 p2 rhoP (fun b ↦ le_of_lt (hposP b))).trim (pairFiltration.le n)
        ≪ (pairFlipMeasure q1 q2 rho (fun b ↦ le_of_lt (hposQ b))).trim (pairFiltration.le n) := by
  have key {mu nu : Measure (ℕ → Bool × Bool)}
      (hmx : mu.map (pairFlips n) ≪ nu.map (pairFlips n)) :
      mu.trim (pairFiltration.le n) ≪ nu.trim (pairFiltration.le n) := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
    obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
    rw [trim_measurableSet_eq _ hA, ← Measure.map_apply (measurable_pairFlips n) hS] at h0
    rw [trim_measurableSet_eq _ hA, ← Measure.map_apply (measurable_pairFlips n) hS]
    exact hmx h0
  obtain ⟨h₁, h₂⟩ := map_pairFlips_equiv hposP hposQ n
  exact ⟨key h₁, key h₂⟩


/-- **The joint law with the CRR marginals prices the two-asset market.** Under no-arbitrage
for each asset, i.i.d. step-pairs drawn from the correlated Bernoulli pair whose marginals are
the two risk-neutral up-probabilities and whose correlation is strictly feasible are a pricing
measure of the two-asset market at every horizon, for a physical law of i.i.d. step-pairs drawn
from any correlated Bernoulli pair with strictly positive masses: the deflated
spot of each asset is the discounted spot along the step count, a martingale of the pair
filtration (`martingale_pair_discountedSpot1`, `martingale_pair_discountedSpot2`) and so of its
time change, and the two laws are equivalent on the step-pairs made by the horizon
(`pairFlipMeasure_trim_equiv`). -/
theorem isPricingMeasure_pairFlipMeasure {q1 q2 rho p1 p2 rhoP : ℝ}
    (S₀ u d : Fin 2 → ℝ) (r h : ℝ) (hh : 0 ≤ h)
    (hna1 : BinomialNoArb (u 0) (d 0) r) (hna2 : BinomialNoArb (u 1) (d 1) r)
    (hq1crr : crrUpProb (u 0) (d 0) r = (q1 : ℝ))
    (hq2crr : crrUpProb (u 1) (d 1) r = (q2 : ℝ))
    (hposQ : ∀ b, 0 < pairMass q1 q2 rho b)
    (hposP : ∀ b, 0 < pairMass p1 p2 rhoP b)
    (T : ℝ≥0) :
    (twoAssetMarket (pairFlipMeasure p1 p2 rhoP (fun b ↦ le_of_lt (hposP b)))
        S₀ u d r h hh).IsPricingMeasure T
      (pairFlipMeasure q1 q2 rho (fun b ↦ le_of_lt (hposQ b))) := by
  have hM : ∀ i : Fin 2,
      Martingale
        (fun t ↦ (twoAssetMarket (pairFlipMeasure p1 p2 rhoP
              (fun b ↦ le_of_lt (hposP b))) S₀ u d r h hh).deflated i t)
        (twoAssetMarket (pairFlipMeasure p1 p2 rhoP
            (fun b ↦ le_of_lt (hposP b))) S₀ u d r h hh).𝓕
        (pairFlipMeasure q1 q2 rho (fun b ↦ le_of_lt (hposQ b))) := by
    intro i
    simp only [twoAssetMarket_deflated]
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact (martingale_pair_discountedSpot1 (fun b ↦ le_of_lt (hposQ b)) S₀ u d r hna1 hq1crr).comp
        (Contracts.Binomial.monotone_floor_div hh)
    · exact (martingale_pair_discountedSpot2 (fun b ↦ le_of_lt (hposQ b)) S₀ u d r hna2 hq2crr).comp
        (Contracts.Binomial.monotone_floor_div hh)
  obtain ⟨hac, hac'⟩ := pairFlipMeasure_trim_equiv hposP hposQ ⌊(T : ℝ) / h⌋₊
  exact ⟨inferInstance, hac, hac', fun i ↦ martingale_min_of_martingale (hM i) T⟩


/-! ### The price of an option on the joint moves -/

open MathFin.Contracts

/-- The joint-move expectation as a finite sum over the `2^N` step-pair patterns, weighted by
the product of the one-step masses. -/
theorem integral_comp_pairFlips {q1 q2 rho : ℝ} (h : ∀ b, 0 ≤ pairMass q1 q2 rho b)
    (N : ℕ) (F : (Fin N → Bool × Bool) → ℝ) :
    ∫ ω, F (pairFlips N ω) ∂pairFlipMeasure q1 q2 rho h
      = ∑ x, (∏ i, pairMass q1 q2 rho (x i)) * F x := by
  rw [← integral_map (measurable_pairFlips N).aemeasurable
      (measurable_of_countable F).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply (measurable_pairFlips N)
    (measurableSet_singleton x), pairFlipMeasure_flips_preimage h N x, ENNReal.toReal_prod]
  congr 1
  exact prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (h (x i))

/-- The first asset's spot after one step. -/
lemma twoSpot1_one (S₀ u d : Fin 2 → ℝ) (ω : ℕ → Bool × Bool) :
    twoSpot1 S₀ u d 1 ω = S₀ 0 * (if (ω 0).1 then u 0 else d 0) := by
  simp [twoSpot1, spotPath]

/-- The second asset's spot after one step. -/
lemma twoSpot2_one (S₀ u d : Fin 2 → ℝ) (ω : ℕ → Bool × Bool) :
    twoSpot2 S₀ u d 1 ω = S₀ 1 * (if (ω 0).2 then u 1 else d 1) := by
  simp [twoSpot2, spotPath]

/-- **The price of an option on the first joint move is the discounted four-cell table.** For
a payoff `g` of the two spots after one step, the discounted expectation under the joint law is
the discounted sum of the four joint-move masses times the payoff at the four joint nodes. -/
theorem twoAssetPrice_oneStep {q1 q2 rho : ℝ} (h : ∀ b, 0 ≤ pairMass q1 q2 rho b)
    (S₀ u d : Fin 2 → ℝ) (r : ℝ) (g : ℝ → ℝ → ℝ) :
    Real.exp (-r) * ∫ ω, g (twoSpot1 S₀ u d 1 ω) (twoSpot2 S₀ u d 1 ω)
        ∂pairFlipMeasure q1 q2 rho h
      = Real.exp (-r) * (pairMass q1 q2 rho (true, true) * g (S₀ 0 * u 0) (S₀ 1 * u 1)
          + pairMass q1 q2 rho (true, false) * g (S₀ 0 * u 0) (S₀ 1 * d 1)
          + pairMass q1 q2 rho (false, true) * g (S₀ 0 * d 0) (S₀ 1 * u 1)
          + pairMass q1 q2 rho (false, false) * g (S₀ 0 * d 0) (S₀ 1 * d 1)) := by
  have hmap : (pairFlipMeasure q1 q2 rho h).map (fun ω ↦ ω 0)
      = (pairPMF q1 q2 rho h).toMeasure :=
    Measure.infinitePi_map_eval _ 0
  have hφ : AEMeasurable (fun ω : ℕ → Bool × Bool ↦ ω 0) (pairFlipMeasure q1 q2 rho h) :=
    (measurable_pi_apply 0).aemeasurable
  simp only [twoSpot1_one, twoSpot2_one]
  change Real.exp (-r) * ∫ ω,
      (fun x : Bool × Bool ↦ g (S₀ 0 * (if x.1 = true then u 0 else d 0))
        (S₀ 1 * (if x.2 = true then u 1 else d 1))) (ω 0)
    ∂pairFlipMeasure q1 q2 rho h = _
  rw [← integral_map hφ
      (f := fun x : Bool × Bool ↦ g (S₀ 0 * (if x.1 = true then u 0 else d 0))
        (S₀ 1 * (if x.2 = true then u 1 else d 1)))
      (measurable_of_countable _).aestronglyMeasurable, hmap,
    integral_fintype Integrable.of_finite]
  simp only [measureReal_def, Fintype.sum_prod_type]
  simp [pairPMF_apply, ENNReal.toReal_ofReal (h _), pairMass_tt, pairMass_tf, pairMass_ft,
    pairMass_ff]
  ring

/-- **The two-asset market's price of a fixed-dated contract** is the contract's value with the
step discount and the two spot processes. -/
theorem price_twoAssetMarket (P Q : Measure (ℕ → Bool × Bool)) (S₀ u d : Fin 2 → ℝ) (r h : ℝ)
    (hh : 0 ≤ h) {c : Contract (Fin 2)} (hc : c.FixedDated)
    (hgrid : ∀ t ∈ c.dates, ∃ n : ℕ, (t : ℝ) / h = n) :
    (twoAssetMarket P S₀ u d r h hh).price Q c
      = c.value Q (fun t _ ↦ Real.exp (-(r * (t / h))))
          (fun i t ω ↦ if i = 0 then twoSpot1 S₀ u d ⌊(t : ℝ) / h⌋₊ ω
            else twoSpot2 S₀ u d ⌊(t : ℝ) / h⌋₊ ω) := by
  simp only [Market.price, Contract.value]
  refine integral_congr_ae (.of_forall fun ω ↦ c.pathPV_congr hc (fun t ht ↦ ?_) fun _ _ ↦ rfl)
  obtain ⟨n, hn⟩ := hgrid t ht
  simp [Market.deflator, twoAssetMarket, hn, Real.exp_neg]


/-- **The two-asset market prices an option on the joint moves at its tree sum.** A cash flow at
`T` on step `N` paying `g` of the two spots is priced by the market, under any feasible joint
law (in particular the one with the CRR marginals, `isPricingMeasure_pairFlipMeasure`), at the
discounted sum over the `2^N` step-pair patterns of the product of the one-step masses times
the payoff at the joint node. -/
theorem price_twoAssetMarket_pay (P : Measure (ℕ → Bool × Bool)) (S₀ u d : Fin 2 → ℝ)
    (r h : ℝ) (hh : 0 ≤ h) {q1 q2 rho : ℝ} (hpos : ∀ b, 0 ≤ pairMass q1 q2 rho b)
    {T : ℝ≥0} {N : ℕ} (hTN : (T : ℝ) / h = N) {a : Payoff (Fin 2)} {g : ℝ → ℝ → ℝ}
    (hg : ∀ s : Scenario (Fin 2), a.eval s = g (s 0 T) (s 1 T)) :
    (twoAssetMarket P S₀ u d r h hh).price (pairFlipMeasure q1 q2 rho hpos) (.pay T a)
      = Real.exp (-(r * N)) * ∑ x : Fin N → Bool × Bool,
          (∏ i, pairMass q1 q2 rho (x i))
            * g (spotPath (S₀ 0) (u 0) (d 0) N
                  (fun n ↦ if hn : n < N then (x ⟨n, hn⟩).1 else true))
                (spotPath (S₀ 1) (u 1) (d 1) N
                  (fun n ↦ if hn : n < N then (x ⟨n, hn⟩).2 else true)) := by
  rw [price_twoAssetMarket P _ S₀ u d r h hh (c := .pay T a) trivial
    (fun t ht ↦ ⟨N, by rw [show t = T by simpa [Contract.dates] using ht]; exact hTN⟩),
    Contract.value_pay]
  have hfl : ⌊(T : ℝ) / h⌋₊ = N := by rw [hTN, Nat.floor_natCast]
  have hassets : ∀ ω : ℕ → Bool × Bool,
      g ((fun i t ω ↦ if i = 0 then twoSpot1 S₀ u d ⌊(t : ℝ) / h⌋₊ ω
            else twoSpot2 S₀ u d ⌊(t : ℝ) / h⌋₊ ω) 0 T ω)
        ((fun i t ω ↦ if i = 0 then twoSpot1 S₀ u d ⌊(t : ℝ) / h⌋₊ ω
            else twoSpot2 S₀ u d ⌊(t : ℝ) / h⌋₊ ω) 1 T ω)
        = g (twoSpot1 S₀ u d N ω) (twoSpot2 S₀ u d N ω) := by
    intro ω
    simp only [hfl]
    congr 2
  have hint : ∫ ω, Real.exp (-(r * ((T : ℝ) / h))) *
        g (twoSpot1 S₀ u d N ω) (twoSpot2 S₀ u d N ω) ∂pairFlipMeasure q1 q2 rho hpos
      = Real.exp (-(r * N)) * ∑ x : Fin N → Bool × Bool,
          (∏ i, pairMass q1 q2 rho (x i))
            * g (spotPath (S₀ 0) (u 0) (d 0) N
                  (fun n ↦ if hn : n < N then (x ⟨n, hn⟩).1 else true))
                (spotPath (S₀ 1) (u 1) (d 1) N
                  (fun n ↦ if hn : n < N then (x ⟨n, hn⟩).2 else true)) := by
    have hsum := integral_comp_pairFlips hpos N
      (F := fun x : Fin N → Bool × Bool ↦
        g (spotPath (S₀ 0) (u 0) (d 0) N
              (fun n ↦ if hn : n < N then (x ⟨n, hn⟩).1 else true))
            (spotPath (S₀ 1) (u 1) (d 1) N
              (fun n ↦ if hn : n < N then (x ⟨n, hn⟩).2 else true)))
    rw [hTN, integral_const_mul]
    refine congrArg (fun y : ℝ ↦ Real.exp (-(r * N)) * y) ?_
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) hsum
    simp only [twoSpot1, twoSpot2]
    rw [pathAdaptedAt_spotPath (S₀ 0) (u 0) (d 0) N
        (fun n ↦ (ω n).1)
        (fun n ↦ if hn : n < N then ((pairFlips N ω) ⟨n, hn⟩).1 else true)
        (fun m hm ↦ by simp [pairFlips, hm]),
      pathAdaptedAt_spotPath (S₀ 1) (u 1) (d 1) N
        (fun n ↦ (ω n).2)
        (fun n ↦ if hn : n < N then ((pairFlips N ω) ⟨n, hn⟩).2 else true)
        (fun m hm ↦ by simp [pairFlips, hm])]
  rw [hTN] at hint
  simp only [hg, scenarioAt, show ((T : ℝ) / h : ℝ) = N from hTN, Nat.floor_natCast,
    Fin.isValue, one_ne_zero, reduceIte]
  exact hint

end MathFin
