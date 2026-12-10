/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Choice.Portfolio.CAPMEquilibrium
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Risk-parity portfolios from the log-barrier Lagrangian (first-principles)

The pre-existing `Choice/Portfolio/RiskParity.lean` states the 2-asset closed form
`w_1^{RP} = σ_2 / (σ_1 + σ_2)` and verifies the equal-risk-contribution
identity algebraically (no derivation from a variational principle).

This file derives the N-asset risk-parity / risk-budget conditions from the
first-order condition of the canonical convex programme used in the
risk-parity literature (Roncalli 2014, Maillard-Roncalli-Teïletche 2010):

  `min_w  (1/2) · w^T Σ w − ∑_i b_i · log(w_i)`,    `w_i > 0`.

The FOC is

  `(Σw)_i = b_i / w_i`,                              for every `i`,

equivalently `w_i · (Σw)_i = b_i` (risk contribution `RC_i` equals the
prescribed risk budget `b_i`). Risk parity is the special case `b_i = c`
constant — all assets contribute equally to variance.

## Why this is "first principles"

Risk parity was previously stated as an algebraic identity at closed-form
weights. This file shows it as the *output of an optimisation*: critical
points of the log-barrier-regularised variance minimisation satisfy the
risk-budget property. The 2-asset closed form `σ_2 / (σ_1 + σ_2)` has equal
risk contributions (`RiskParity.lean`; `isRiskParity_two_iff` shows it is the
only long-only budget portfolio that does), so it satisfies this FOC with the
uniform budget `b_i = RC_i = Var(w)/2`. For the budget `b_i = 1/N` the solution
is that portfolio rescaled, since `RC_i(t·w) = t²·RC_i(w)`; the rescaling is not
formalized here.

## Main definitions

* `riskContribution`: the contribution `wᵢ (Σw)ᵢ` of asset `i` to the portfolio variance.
* `IsRiskParity`: all assets have the same risk contribution.
* `IsRiskBudgetPortfolio`: each asset's risk contribution equals a prescribed budget `bᵢ`.
* `logBarrierObj`: the log-barrier objective `(1/2) wᵀ Σ w − ∑ᵢ bᵢ log wᵢ` whose critical points
  are the risk-budget portfolios.

## Main results

* `sum_riskContribution_eq_variance`: `∑ RC_i = w^T Σ w`.
* `isRiskBudget_of_log_barrier_FOC` (forward derivation): FOC `(Σw)_i =
  b_i / w_i` ⟹ risk-budget property.
* `isRiskParity_of_uniform_log_barrier_FOC`: specialisation with uniform
  budget ⟹ risk parity.
* `isRiskParity_iff_cross_product`: equivalent cross-product
  characterisation.
* `existsUnique_isRiskParity_budget`: for a positive definite covariance matrix there is exactly
  one long-only budget portfolio (`wᵢ > 0`, `∑ wᵢ = 1`) with equal risk contributions. Existence:
  the log-barrier objective in the coordinates `xᵢ = exp uᵢ` is continuous and coercive, so it
  has a minimiser, whose stationarity is `xᵢ (Σx)ᵢ = 1`; normalise to the budget. Uniqueness:
  two solutions of `xᵢ (Σx)ᵢ = 1` differ by `d` with
  `dᵀΣd = −∑ dᵢ² / (xᵢ yᵢ) ≤ 0`, so `d = 0` (`eq_of_riskContribution_eq_one`); a risk-parity
  portfolio rescales to such a solution.

## References

* [Maillard, Roncalli and Teïletche, *The properties of equally weighted risk contribution
  portfolios*][MaillardRoncalliTeiletche2010], §2

## Tags

risk parity, risk budgeting, log-barrier, equal risk contribution, Roncalli, first-order condition,
convex programme, MSC 91G10, MSC 90C25, JEL G11
-/

@[expose] public section

namespace MathFin

open Finset

/-- **Risk contribution of asset `i`** in portfolio `w` under covariance
matrix `Sg`: `RC_i := w_i · (Σw)_i`. The sum of risk contributions equals
the portfolio variance. -/
def riskContribution {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ)
    (w : ι → ℝ) (i : ι) : ℝ :=
  w i * marginalVariance s Sg w i

/-- **Sum-of-risk-contributions identity**: `∑_i RC_i = Var(w) = w · (Σw)`. -/
lemma sum_riskContribution_eq_variance
    {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ) (w : ι → ℝ) :
    ∑ i ∈ s, riskContribution s Sg w i = portfolioVarN s w Sg := by
  rw [portfolioVarN_eq_sum_mul_marginalVariance]
  rfl

/-- **Equal-risk-contribution property ("risk parity")**: all assets
contribute the same amount of risk to portfolio variance, i.e., `RC_i = RC_j`
for every pair `(i, j) ∈ s × s`. -/
def IsRiskParity {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ)
    (w : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s,
    riskContribution s Sg w i = riskContribution s Sg w j

/-- **Risk-budget portfolio**: each asset's risk contribution matches a
prescribed budget `b_i`. Risk parity is the uniform-budget specialisation. -/
def IsRiskBudgetPortfolio {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ)
    (w b : ι → ℝ) : Prop :=
  ∀ i ∈ s, riskContribution s Sg w i = b i

/-- **Forward derivation: risk-budget property from log-barrier Lagrangian
FOC**. The critical-point condition

  `(Σw)_i = b_i / w_i` for all `i ∈ s` with `w_i ≠ 0`,

(which is the FOC of `(1/2) w^T Σ w − ∑_i b_i log(w_i)`) implies the
risk-budget identity `w_i · (Σw)_i = b_i`. -/
theorem isRiskBudget_of_log_barrier_FOC
    {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ)
    (w b : ι → ℝ)
    (h_pos : ∀ i ∈ s, w i ≠ 0)
    (h_FOC : ∀ i ∈ s, marginalVariance s Sg w i = b i / w i) :
    IsRiskBudgetPortfolio s Sg w b := by
  intro i hi
  unfold riskContribution
  rw [h_FOC i hi, mul_div_assoc', mul_comm, mul_div_assoc, div_self (h_pos i hi), mul_one]

/-- **Risk parity from uniform-budget log-barrier FOC**: if the FOC holds
with the *same* constant `c` for every asset (uniform risk budget), then
the portfolio satisfies the equal-risk-contribution property. -/
theorem isRiskParity_of_uniform_log_barrier_FOC
    {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ)
    (w : ι → ℝ) (c : ℝ)
    (h_pos : ∀ i ∈ s, w i ≠ 0)
    (h_FOC : ∀ i ∈ s, marginalVariance s Sg w i = c / w i) :
    IsRiskParity s Sg w := by
  intro i hi j hj
  unfold riskContribution
  rw [h_FOC i hi, h_FOC j hj,
      mul_div_assoc', mul_comm (w i) c, mul_div_assoc, div_self (h_pos i hi), mul_one,
      mul_div_assoc', mul_comm (w j) c, mul_div_assoc, div_self (h_pos j hj), mul_one]

/-- **Cross-product characterisation of risk parity**: `RC_i = RC_j` is
literally `w_i · (Σw)_i = w_j · (Σw)_j`. This is the form used in numerical
solvers (project onto the equal-contribution hyperplane). -/
theorem isRiskParity_iff_cross_product
    {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ) (w : ι → ℝ) :
    IsRiskParity s Sg w ↔
      ∀ i ∈ s, ∀ j ∈ s,
        w i * marginalVariance s Sg w i = w j * marginalVariance s Sg w j := by
  unfold IsRiskParity riskContribution
  rfl

/-- **Risk parity implies each `RC_i = Var(w) / |s|`**: at a risk-parity
portfolio, every asset contributes `1/N`-th of the total variance. -/
theorem riskContribution_eq_variance_div_card_of_riskParity
    {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ)
    (w : ι → ℝ) (i : ι) (hi : i ∈ s) (hs : s.Nonempty)
    (h_RP : IsRiskParity s Sg w) :
    riskContribution s Sg w i =
      portfolioVarN s w Sg / (s.card : ℝ) := by
  have h_card_pos : 0 < (s.card : ℝ) := by exact_mod_cast s.card_pos.mpr hs
  have h_card_ne : (s.card : ℝ) ≠ 0 := h_card_pos.ne'
  -- ∑ RC_j = card · RC_i (since all are equal)
  have h_sum : ∑ j ∈ s, riskContribution s Sg w j =
               (s.card : ℝ) * riskContribution s Sg w i := by
    have h_all_eq : ∀ j ∈ s,
        riskContribution s Sg w j = riskContribution s Sg w i := fun j hj ↦ h_RP j hj i hi
    rw [Finset.sum_congr rfl h_all_eq, Finset.sum_const, nsmul_eq_mul]
  rw [sum_riskContribution_eq_variance] at h_sum
  field_simp
  linarith

/-- **Log-barrier risk-parity objective**. The canonical convex programme whose
critical points are the risk-budget portfolios:

  `L(w) = (1/2) · wᵀ Σ w − ∑_i b_i · log(w_i)`.

Minimising `L` subject to `w > 0` is the standard risk-parity formulation
(Maillard–Roncalli–Teïletche 2010, Roncalli 2014). -/
noncomputable def logBarrierObj {ι : Type*} (s : Finset ι) (Sg : ι → ι → ℝ)
    (b w : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * portfolioVarN s w Sg - ∑ i ∈ s, b i * Real.log (w i)

/-- **Directional derivative of the log-barrier objective** along coordinate
`j`. Freezing all weights except `w_j` and differentiating `L` in `w_j` at the
base point yields

  `∂L/∂w_j = (Σw)_j − b_j / w_j`.

The quadratic term contributes `(Σw)_j` (its `w_j`-gradient is `2·(Σw)_j` by
symmetry of `Σ`, halved), and the log-barrier term contributes `− b_j / w_j`. -/
theorem hasDerivAt_logBarrierObj_update
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (Sg : ι → ι → ℝ) (b w : ι → ℝ)
    (j : ι) (hj : j ∈ s) (hSg : ∀ a c, Sg a c = Sg c a) (hwj : w j ≠ 0) :
    HasDerivAt (fun x ↦ logBarrierObj s Sg b (Function.update w j x))
      (marginalVariance s Sg w j - b j / w j) (w j) := by
  -- === derivative of the quadratic term ===
  -- coordinate factor:  d/dx (update w j x) k = [k = j]
  have hu : ∀ k, HasDerivAt (fun x ↦ Function.update w j x k)
      (if k = j then (1 : ℝ) else 0) (w j) := by
    intro k
    by_cases hk : k = j
    · rw [ite_eq_left hk]
      have hfun : (fun x ↦ Function.update w j x k) = fun x ↦ x := by
        funext x; rw [hk, Function.update_self]
      rw [hfun]; exact hasDerivAt_id (w j)
    · rw [ite_eq_right hk]
      have hfun : (fun x ↦ Function.update w j x k) = fun _ ↦ w k := by
        funext x; rw [Function.update_of_ne hk]
      rw [hfun]; exact hasDerivAt_const (w j) (w k)
  -- inner marginal factor:  d/dx ∑_l Sg k l · (update w j x) l = Sg k j
  have hv : ∀ k, HasDerivAt (fun x ↦ ∑ l ∈ s, Sg k l * Function.update w j x l)
      (Sg k j) (w j) := by
    intro k
    have hterm : ∀ l, HasDerivAt (fun x ↦ Sg k l * Function.update w j x l)
        (if l = j then Sg k j else 0) (w j) := by
      intro l
      by_cases hl : l = j
      · rw [ite_eq_left hl]
        have hfun : (fun x ↦ Sg k l * Function.update w j x l)
            = fun x ↦ Sg k l * x := by funext x; rw [hl, Function.update_self]
        rw [hfun, hl]
        simpa using (hasDerivAt_id (w j)).const_mul (Sg k j)
      · rw [ite_eq_right hl]
        have hfun : (fun x ↦ Sg k l * Function.update w j x l)
            = fun _ ↦ Sg k l * w l := by funext x; rw [Function.update_of_ne hl]
        rw [hfun]; exact hasDerivAt_const (w j) (Sg k l * w l)
    have hsum : HasDerivAt (fun x ↦ ∑ l ∈ s, Sg k l * Function.update w j x l)
        (∑ l ∈ s, if l = j then Sg k j else 0) (w j) :=
      HasDerivAt.fun_sum (fun l (_ : l ∈ s) ↦ hterm l)
    rw [Finset.sum_ite_eq' s j, ite_eq_left hj] at hsum
    exact hsum
  -- product rule per outer index k
  have hF : ∀ k, HasDerivAt
      (fun x ↦ Function.update w j x k * ∑ l ∈ s, Sg k l * Function.update w j x l)
      ((if k = j then (1 : ℝ) else 0)
          * (∑ l ∈ s, Sg k l * Function.update w j (w j) l)
        + Function.update w j (w j) k * Sg k j) (w j) :=
    fun k ↦ (hu k).mul (hv k)
  -- sum over k: derivative of the whole quadratic (pre-simplification)
  have hsum : HasDerivAt
      (fun x ↦ ∑ k ∈ s,
        Function.update w j x k * ∑ l ∈ s, Sg k l * Function.update w j x l)
      (∑ k ∈ s, ((if k = j then (1 : ℝ) else 0)
          * (∑ l ∈ s, Sg k l * Function.update w j (w j) l)
        + Function.update w j (w j) k * Sg k j)) (w j) :=
    HasDerivAt.fun_sum (fun k (_ : k ∈ s) ↦ hF k)
  -- identify that sum with `portfolioVarN ∘ update`
  have hfun : (fun x ↦ portfolioVarN s (Function.update w j x) Sg)
      = (fun x ↦ ∑ k ∈ s,
          Function.update w j x k * ∑ l ∈ s, Sg k l * Function.update w j x l) := by
    funext x; rw [portfolioVarN_eq_sum_mul_marginalVariance]; rfl
  -- simplify the derivative sum to `2 · (Σw)_j`
  have hderiv_eq :
      (∑ k ∈ s, ((if k = j then (1 : ℝ) else 0)
          * (∑ l ∈ s, Sg k l * Function.update w j (w j) l)
        + Function.update w j (w j) k * Sg k j))
        = 2 * marginalVariance s Sg w j := by
    simp only [Function.update_eq_self]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ k ∈ s, (if k = j then (1 : ℝ) else 0) * ∑ l ∈ s, Sg k l * w l)
        = marginalVariance s Sg w j := by
      have hcongr : ∀ k ∈ s,
          (if k = j then (1 : ℝ) else 0) * (∑ l ∈ s, Sg k l * w l)
            = if k = j then (∑ l ∈ s, Sg k l * w l) else 0 := by
        intro k _; by_cases hk : k = j <;> simp [hk]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' s j, ite_eq_left hj]
      rfl
    have h2 : (∑ k ∈ s, w k * Sg k j) = marginalVariance s Sg w j := by
      unfold marginalVariance
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [hSg k j]; ring
    rw [h1, h2]; ring
  -- assemble: half the quadratic derivative
  have hPV : HasDerivAt (fun x ↦ portfolioVarN s (Function.update w j x) Sg)
      (2 * marginalVariance s Sg w j) (w j) := by
    rw [hfun, ← hderiv_eq]; exact hsum
  have hHalf : HasDerivAt
      (fun x ↦ (1 / 2 : ℝ) * portfolioVarN s (Function.update w j x) Sg)
      (marginalVariance s Sg w j) (w j) := by
    have h := hPV.const_mul (1 / 2 : ℝ)
    have he : (1 / 2 : ℝ) * (2 * marginalVariance s Sg w j)
        = marginalVariance s Sg w j := by ring
    rwa [he] at h
  -- === derivative of the log-barrier term ===
  have hLog : HasDerivAt
      (fun x ↦ ∑ i ∈ s, b i * Real.log (Function.update w j x i))
      (b j / w j) (w j) := by
    have hterm : ∀ i, HasDerivAt (fun x ↦ b i * Real.log (Function.update w j x i))
        (if i = j then b j / w j else 0) (w j) := by
      intro i
      by_cases hi : i = j
      · rw [ite_eq_left hi]
        have hfun : (fun x ↦ b i * Real.log (Function.update w j x i))
            = fun x ↦ b i * Real.log x := by
          funext x; rw [hi, Function.update_self]
        rw [hfun, hi, div_eq_mul_inv]
        exact (Real.hasDerivAt_log hwj).const_mul (b j)
      · rw [ite_eq_right hi]
        have hfun : (fun x ↦ b i * Real.log (Function.update w j x i))
            = fun _ ↦ b i * Real.log (w i) := by
          funext x; rw [Function.update_of_ne hi]
        rw [hfun]; exact hasDerivAt_const (w j) (b i * Real.log (w i))
    have hsumLog : HasDerivAt
        (fun x ↦ ∑ i ∈ s, b i * Real.log (Function.update w j x i))
        (∑ i ∈ s, if i = j then b j / w j else 0) (w j) :=
      HasDerivAt.fun_sum (fun i (_ : i ∈ s) ↦ hterm i)
    rw [Finset.sum_ite_eq' s j, ite_eq_left hj] at hsumLog
    exact hsumLog
  -- === combine ===
  unfold logBarrierObj
  exact hHalf.sub hLog

/-- **Critical-point characterisation of risk budgeting**: the log-barrier
objective is stationary in the `w_j`-direction (`HasDerivAt … 0`) *iff* the
risk-parity FOC `(Σw)_j = b_j / w_j` holds. This is the first-principles
statement — the FOC *assumed* in `isRiskBudget_of_log_barrier_FOC` is exactly
the condition for `w` to be a critical point of `L`. -/
theorem logBarrierObj_critical_iff_FOC
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (Sg : ι → ι → ℝ) (b w : ι → ℝ)
    (j : ι) (hj : j ∈ s) (hSg : ∀ a c, Sg a c = Sg c a) (hwj : w j ≠ 0) :
    HasDerivAt (fun x ↦ logBarrierObj s Sg b (Function.update w j x)) 0 (w j) ↔
      marginalVariance s Sg w j = b j / w j := by
  have hd := hasDerivAt_logBarrierObj_update s Sg b w j hj hSg hwj
  constructor
  · intro h0
    have h := hd.unique h0
    linarith [h]
  · intro hfoc
    have hz : marginalVariance s Sg w j - b j / w j = 0 := by rw [hfoc]; ring
    rwa [hz] at hd

/-! ### N assets: existence and uniqueness of the long-only risk-parity portfolio -/

section NAsset

open Matrix Filter Topology

variable {ι : Type*} [Fintype ι] {Sg : Matrix ι ι ℝ}

/-- **Risk contributions are quadratic in the scale**: `RCᵢ(r w) = r² RCᵢ(w)`. -/
lemma riskContribution_smul (Sg : Matrix ι ι ℝ) (r : ℝ) (w : ι → ℝ) (i : ι) :
    riskContribution Finset.univ Sg (r • w) i = r ^ 2 * riskContribution Finset.univ Sg w i := by
  have h : marginalVariance Finset.univ Sg (r • w) i =
      r * marginalVariance Finset.univ Sg w i := by
    simp only [marginalVariance, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [riskContribution, Pi.smul_apply, smul_eq_mul, h]
  ring

/-- A positive definite matrix is bounded below by a multiple of the Euclidean norm: there is
`l > 0` with `l ∑ xᵢ² ≤ xᵀΣx` for every `x`, from the minimum of the quadratic form on the
compact set `{∑ xᵢ² = 1}` and homogeneity. -/
lemma exists_pos_mul_sum_sq_le_dotProduct_mulVec [Nonempty ι] (hSg : Sg.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : ι → ℝ, l * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Sg *ᵥ x) := by
  have hq : Continuous fun x : ι → ℝ ↦ x ⬝ᵥ (Sg *ᵥ x) := by
    change Continuous fun x : ι → ℝ ↦ ∑ i, x i * ∑ j, Sg i j * x j
    fun_prop
  have hS : IsCompact {x : ι → ℝ | ∑ i, x i ^ 2 = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun x hx ↦ ?_
    have hx' : ∑ i, x i ^ 2 = 1 := hx
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    calc x i ^ 2 ≤ ∑ j, x j ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := hx'
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  classical
  have hne : {x : ι → ℝ | ∑ i, x i ^ 2 = 1}.Nonempty :=
    ⟨Pi.single i₀ 1, by simp [Pi.single_apply]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne hq.continuousOn
  have hx₀ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀
  have hpos : 0 < x₀ ⬝ᵥ (Sg *ᵥ x₀) := by simpa using hSg.dotProduct_mulVec_pos hx₀ne
  refine ⟨_, hpos, fun x ↦ ?_⟩
  rcases (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)).eq_or_lt with h0 | hs
  · rw [← h0, mul_zero]
    simpa using hSg.posSemidef.dotProduct_mulVec_nonneg x
  · set s := ∑ i, x i ^ 2
    have hy : (√s)⁻¹ • x ∈ {x : ι → ℝ | ∑ i, x i ^ 2 = 1} := by
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
        inv_pow, Real.sq_sqrt hs.le]
      exact inv_mul_cancel₀ hs.ne'
    have h : x₀ ⬝ᵥ (Sg *ᵥ x₀) ≤ ((√s)⁻¹ • x) ⬝ᵥ (Sg *ᵥ ((√s)⁻¹ • x)) :=
      isMinOn_iff.1 hmin _ hy
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
    calc x₀ ⬝ᵥ (Sg *ᵥ x₀) * s = x₀ ⬝ᵥ (Sg *ᵥ x₀) * (√s * √s) := by
          rw [Real.mul_self_sqrt hs.le]
      _ ≤ (√s)⁻¹ * ((√s)⁻¹ * (x ⬝ᵥ (Sg *ᵥ x))) * (√s * √s) :=
          mul_le_mul_of_nonneg_right h (mul_self_nonneg _)
      _ = x ⬝ᵥ (Sg *ᵥ x) := by
          have : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
          field_simp

/-- The per-coordinate bound behind the coercivity of the log-barrier objective in the
coordinates `x = exp u`: `|t| − 1/l ≤ ½ l e^{2t} − t`. -/
lemma abs_sub_inv_le_half_mul_exp_sq_sub {l : ℝ} (hl : 0 < l) (t : ℝ) :
    |t| - l⁻¹ ≤ 1 / 2 * l * Real.exp t ^ 2 - t := by
  have hE : Real.exp t ^ 2 = Real.exp (2 * t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, hE]
    have h2 := mul_le_mul_of_nonneg_left
      (Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * t)) hl.le
    have h3 : 0 ≤ (l * t - 1) ^ 2 / l := by positivity
    have h4 : (l * t - 1) ^ 2 / l = l * t ^ 2 - 2 * t + l⁻¹ := by field_simp; ring
    nlinarith [mul_nonneg hl.le ht]
  · rw [abs_of_nonpos ht, hE]
    have : 0 < 1 / 2 * l * Real.exp (2 * t) := by positivity
    have : 0 < l⁻¹ := inv_pos.2 hl
    linarith

/-- **The log-barrier objective has a minimiser in the coordinates `x = exp u`.** For a positive
definite `Σ`, `u ↦ L(exp u)` with `L(w) = ½ wᵀΣw − ∑ log wᵢ` is continuous on `ℝⁿ` and grows at
least like `‖u‖` (`exists_pos_mul_sum_sq_le_dotProduct_mulVec` and
`abs_sub_inv_le_half_mul_exp_sq_sub`), so it attains its minimum. -/
lemma exists_forall_logBarrierObj_exp_le [Nonempty ι] (hSg : Sg.PosDef) :
    ∃ u : ι → ℝ, ∀ v : ι → ℝ,
      logBarrierObj Finset.univ Sg (fun _ ↦ 1) (fun i ↦ Real.exp (u i)) ≤
        logBarrierObj Finset.univ Sg (fun _ ↦ 1) (fun i ↦ Real.exp (v i)) := by
  obtain ⟨l, hl, hql⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hSg
  have hG (u : ι → ℝ) : logBarrierObj Finset.univ Sg (fun _ ↦ 1) (fun i ↦ Real.exp (u i)) =
      1 / 2 * ((fun i ↦ Real.exp (u i)) ⬝ᵥ (Sg *ᵥ fun i ↦ Real.exp (u i))) - ∑ i, u i := by
    simp only [logBarrierObj, Real.log_exp, one_mul]
    rw [portfolioVarN_univ]
  have hc : Continuous fun u : ι → ℝ ↦
      logBarrierObj Finset.univ Sg (fun _ ↦ 1) (fun i ↦ Real.exp (u i)) := by
    simp only [hG]
    change Continuous fun u : ι → ℝ ↦
      1 / 2 * (∑ i, Real.exp (u i) * ∑ j, Sg i j * Real.exp (u j)) - ∑ i, u i
    fun_prop
  have hlb (u : ι → ℝ) : ‖u‖ + -(Fintype.card ι * l⁻¹) ≤
      logBarrierObj Finset.univ Sg (fun _ ↦ 1) (fun i ↦ Real.exp (u i)) := by
    rw [hG]
    have h1 := hql fun i ↦ Real.exp (u i)
    have h2 : ∑ i, (|u i| - l⁻¹) ≤ ∑ i, (1 / 2 * l * Real.exp (u i) ^ 2 - u i) :=
      Finset.sum_le_sum fun i _ ↦ abs_sub_inv_le_half_mul_exp_sq_sub hl _
    have h3 : ‖u‖ ≤ ∑ i, |u i| :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)).2 fun i ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun j ↦ |u j|) (fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at h2
    linarith
  exact hc.exists_forall_le <|
    tendsto_atTop_mono hlb (tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop)

/-- **The unit-risk-contribution system has a positive solution.** For positive definite `Σ`
there is `x > 0` with `xᵢ (Σx)ᵢ = 1` for every `i`. The minimiser `x = exp u` of the log-barrier
objective (`exists_forall_logBarrierObj_exp_le`) minimises it over all `y > 0`
(`y = exp (log y)`), hence is stationary in each coordinate
(`hasDerivAt_logBarrierObj_update`), which reads `(Σx)ⱼ = 1 / xⱼ`. -/
lemma exists_pos_riskContribution_eq_one [Nonempty ι] (hSg : Sg.PosDef) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, riskContribution Finset.univ Sg x i = 1 := by
  classical
  obtain ⟨u, hu⟩ := exists_forall_logBarrierObj_exp_le hSg
  have hmin (y : ι → ℝ) (hy : ∀ i, 0 < y i) :
      logBarrierObj Finset.univ Sg (fun _ ↦ 1) (fun i ↦ Real.exp (u i)) ≤
        logBarrierObj Finset.univ Sg (fun _ ↦ 1) y := by
    have := hu fun i ↦ Real.log (y i)
    rwa [show (fun i ↦ Real.exp (Real.log (y i))) = y from
      funext fun i ↦ Real.exp_log (hy i)] at this
  have hSymm (a c : ι) : Sg a c = Sg c a := (hSg.isHermitian.isSymm.apply a c).symm
  refine ⟨fun i ↦ Real.exp (u i), fun i ↦ Real.exp_pos _, fun j ↦ ?_⟩
  have hloc : IsLocalMin (fun t ↦ logBarrierObj Finset.univ Sg (fun _ ↦ 1)
      (Function.update (fun i ↦ Real.exp (u i)) j t)) (Real.exp (u j)) := by
    filter_upwards [Ioi_mem_nhds (Real.exp_pos (u j))] with t ht
    have hy (i : ι) : 0 < Function.update (fun i ↦ Real.exp (u i)) j t i := by
      rcases eq_or_ne i j with rfl | h
      · rw [Function.update_self]; exact ht
      · rw [Function.update_of_ne h]; exact Real.exp_pos _
    have hx : Function.update (fun i ↦ Real.exp (u i)) j (Real.exp (u j)) =
        fun i ↦ Real.exp (u i) := Function.update_eq_self j _
    change logBarrierObj Finset.univ Sg (fun _ ↦ 1)
        (Function.update (fun i ↦ Real.exp (u i)) j (Real.exp (u j))) ≤ _
    rw [hx]
    exact hmin _ hy
  have hd := hasDerivAt_logBarrierObj_update Finset.univ Sg (fun _ ↦ (1 : ℝ))
    (fun i ↦ Real.exp (u i)) j (Finset.mem_univ j) hSymm (Real.exp_pos _).ne'
  have h0 : marginalVariance Finset.univ Sg (fun i ↦ Real.exp (u i)) j =
      (Real.exp (u j))⁻¹ := by
    simpa [sub_eq_zero] using hloc.hasDerivAt_eq_zero hd
  change Real.exp (u j) * marginalVariance Finset.univ Sg (fun i ↦ Real.exp (u i)) j = 1
  rw [h0]
  exact mul_inv_cancel₀ (Real.exp_pos _).ne'

/-- **Uniqueness of the unit-risk-contribution solution.** For positive definite `Σ`, two
positive vectors with `xᵢ (Σx)ᵢ = 1 = yᵢ (Σy)ᵢ` coincide. With `d = x − y`,
`dᵀΣd = ∑ dᵢ ((Σx)ᵢ − (Σy)ᵢ) = −∑ dᵢ² / (xᵢ yᵢ) ≤ 0`, while `dᵀΣd > 0` unless `d = 0`: the
strict convexity of the log-barrier objective, as an identity. -/
lemma eq_of_riskContribution_eq_one (hSg : Sg.PosDef) {x y : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (hx1 : ∀ i, riskContribution Finset.univ Sg x i = 1)
    (hy1 : ∀ i, riskContribution Finset.univ Sg y i = 1) : x = y := by
  by_contra hne
  have hpos := hSg.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  simp only [star_trivial] at hpos
  have hle : (x - y) ⬝ᵥ (Sg *ᵥ (x - y)) ≤ 0 := by
    rw [mulVec_sub]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hax : x i * (Sg *ᵥ x) i = 1 := hx1 i
    have hby : y i * (Sg *ᵥ y) i = 1 := hy1 i
    simp only [Pi.sub_apply]
    have h : (x i - y i) * ((Sg *ᵥ x) i - (Sg *ᵥ y) i) * (x i * y i) = -(x i - y i) ^ 2 := by
      linear_combination (x i - y i) * y i * hax - (x i - y i) * x i * hby
    exact le_of_mul_le_mul_right (by rw [h, zero_mul]; exact neg_nonpos.2 (sq_nonneg _))
      (mul_pos (hx i) (hy i))
  exact absurd hpos (not_lt.2 hle)

/-- **Existence of a long-only risk-parity portfolio.** For positive definite `Σ` there are
weights `wᵢ > 0` with `∑ wᵢ = 1` and equal risk contributions: normalise the solution of
`exists_pos_riskContribution_eq_one`, whose risk contributions are all `1`, so those of
`(∑ x)⁻¹ • x` are all `(∑ x)⁻²`. -/
theorem exists_isRiskParity_budget [Nonempty ι] (hSg : Sg.PosDef) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ IsRiskParity Finset.univ Sg w := by
  obtain ⟨x, hx, hrc⟩ := exists_pos_riskContribution_eq_one hSg
  have hs : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  refine ⟨(∑ i, x i)⁻¹ • x, fun i ↦ mul_pos (inv_pos.2 hs) (hx i), ?_, fun i _ j _ ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · rw [riskContribution_smul, riskContribution_smul, hrc, hrc]

/-- A positive risk-parity portfolio rescales to the unit-risk-contribution solution: with `c`
its common risk contribution (positive: `n c = wᵀΣw > 0`), `(√c)⁻¹ • w` has all risk
contributions `1`. -/
lemma exists_smul_riskContribution_eq_one [Nonempty ι] (hSg : Sg.PosDef) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hrp : IsRiskParity Finset.univ Sg w) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, riskContribution Finset.univ Sg (r • w) i = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hvar : 0 < portfolioVarN Finset.univ w Sg := by
    rw [portfolioVarN_univ]
    have := hSg.dotProduct_mulVec_pos (fun h : w = 0 ↦ (hw i₀).ne' (congr_fun h i₀))
    simp only [star_trivial] at this
    exact this
  have hc : 0 < riskContribution Finset.univ Sg w i₀ := by
    rw [riskContribution_eq_variance_div_card_of_riskParity _ _ w i₀ (Finset.mem_univ _)
      Finset.univ_nonempty hrp, Finset.card_univ]
    exact div_pos hvar (by exact_mod_cast Fintype.card_pos)
  refine ⟨(√(riskContribution Finset.univ Sg w i₀))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hc),
    fun i ↦ ?_⟩
  rw [riskContribution_smul, hrp i (Finset.mem_univ _) i₀ (Finset.mem_univ _), inv_pow,
    Real.sq_sqrt hc.le]
  exact inv_mul_cancel₀ hc.ne'

/-- **The N-asset risk-parity portfolio exists and is unique.** For a positive definite
covariance matrix `Σ` there is exactly one long-only budget portfolio (`wᵢ > 0`, `∑ wᵢ = 1`)
with equal risk contributions `wᵢ (Σw)ᵢ`. Existence is `exists_isRiskParity_budget` (the
minimiser of the log-barrier objective), uniqueness is `eq_of_riskContribution_eq_one`
(strict convexity) applied to the rescalings `(√c)⁻¹ • w` of two risk-parity portfolios, whose
common sum `∑ wᵢ = 1` forces equal scales. Positive definiteness of `Σ` is the hypothesis
(the proof uses it for coercivity and for strict convexity; it is not claimed necessary). -/
theorem existsUnique_isRiskParity_budget [Nonempty ι] (hSg : Sg.PosDef) :
    ∃! w : ι → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ IsRiskParity Finset.univ Sg w := by
  obtain ⟨w, hw⟩ := exists_isRiskParity_budget hSg
  refine ⟨w, hw, fun w' hw' ↦ ?_⟩
  obtain ⟨r, hr, hr1⟩ := exists_smul_riskContribution_eq_one hSg hw.1 hw.2.2
  obtain ⟨r', hr', hr1'⟩ := exists_smul_riskContribution_eq_one hSg hw'.1 hw'.2.2
  have heq := eq_of_riskContribution_eq_one hSg (x := r • w) (y := r' • w')
    (fun i ↦ mul_pos hr (hw.1 i)) (fun i ↦ mul_pos hr' (hw'.1 i)) hr1 hr1'
  have hsum (v : ι → ℝ) (s : ℝ) (hv : ∑ i, v i = 1) : ∑ i, (s • v) i = s := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv, mul_one]
  have hrr : r = r' :=
    calc r = ∑ i, (r • w) i := (hsum w r hw.2.1).symm
      _ = ∑ i, (r' • w') i := by rw [heq]
      _ = r' := hsum w' r' hw'.2.1
  subst hrr
  exact funext fun i ↦ (mul_left_cancel₀ hr.ne' (congr_fun heq i)).symm

end NAsset

end MathFin
