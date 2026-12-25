/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# How fast should a firm with a capped dividend pay out?

A firm earns `m` a year with the volatility `σ`, and is closed when its surplus is used up. The
owners discount at the rate `δ > 0` and may take out dividends at any rate between `0` and `K`, for
example because a covenant or a supervisor caps the rate. A dividend now is worth more than a
dividend later, but it brings the end closer. How should they decide?

**The answer when the business is risky.** If

`2 m K ≤ δ σ²`,

the owners should always take the full rate `K`, however small the surplus is
(`isGreatest_dividends`). The condition holds for every business without a profit on average. No
policy that uses the past is better, and every other policy is worse, unless it differs from the
full rate before the closure only on a null set of times and paths (`dividend_ae_eq_full`). Their
claim is worth `(K / δ) (1 - exp (-β x))` at the surplus `x`, where `β > 0` solves
`σ² β² / 2 = (m - K) β + δ`. This is the value of the dividend for ever, `K / δ`, less what is
expected to be lost by the end of the firm.

**Every constant rate** `a` has the value `(a / δ) (1 - exp (-β x))`, where `β > 0` solves
`σ² β² / 2 = (m - a) β + δ` (`expectedReward_const`). This needs no condition on `m` and `K`. If
`m ≥ 0`, no policy is worth more than `x + m / δ`, the surplus and the earnings for ever, whatever
the cap is (`expectedReward_le_add`).

**When the full rate is wrong** (`five_better_than_eleven`). A firm earns 4 a year with the
volatility 10 and may pay out 11 a year; the discount rate is 7.5%. Here `2 m K = 88` is larger than
`δ σ² = 7.5`. From every surplus up to 25 the constant rate 5 is worth more than the full rate 11:
the full rate closes the firm too early.

**Example** (`isGreatest_example`). With earnings of 1 a year, a volatility of 10, a cap of 2 a year
and a discount rate of 7.5% the condition reads `4 ≤ 7.5`. The firm pays out twice its earnings, and
the claim is worth `(80/3) (1 - exp (-0.03 x))`.

**The proof.** The problem has an infinite horizon and ends at a random time, the first time without
a surplus. The value solves the stationary Hamilton-Jacobi-Bellman equation, and what a rate `a`
falls short of the maximum is `(K - a) (1 - (K β / δ) exp (-β y))` at the surplus `y`
(`sub_hamiltonian_value`). This is nonnegative for all `y > 0` exactly if `K β ≤ δ`, which is the
condition above (`mul_decayRate_le_iff`).

## What the library supplies

* `StochasticControl.ControlProblem.IsStationarySupersolution.isGreatest_of_bounded`: verification
  for a discounted problem on an infinite horizon with a bounded value function.
* `StochasticControl.ControlProblem.IsStationarySupersolution.hamiltonian_ae_eq`: an optimal control
  attains the maximum in the equation at almost all times.
* `StochasticControl.ControlProblem.IsPerpetualControl.expectedReward_discount_eq`: the value of a
  given control, optimal or not.
* `StochasticControl.ControlProblem.IsStationarySupersolution.expectedReward_le_of_nonneg`: an upper
  bound by a nonnegative function, which may be unbounded.

## What it does not supply

The best policy in the case `2 m K > δ σ²`. It is known to pay nothing while the surplus is below a
threshold and the full rate above it; that is not shown here. The dividends have a rate, so a
payment of a lump sum is not a policy here, and the owners cannot put money in. The mean and the
volatility of the earnings are constant.

The numbers are illustrative.

## References

* [S. Asmussen and M. Taksar, *Controlled diffusion models for optimal dividend
  pay-out*][AsmussenTaksar1997], for the subject; the paper was not read.

## Tags

dividend policy, ruin, surplus, stochastic control, Hamilton-Jacobi-Bellman equation, infinite
horizon, JEL G32, MSC 93E20, MSC 91G50
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.CappedDividends

open MathFinLib MathFinLib.StochasticControl MathFinLib.FilteredIto.CommonNoise
open MathFinLib.FilteredIto.CommonIto MathFinLib.ItoIntegralL2
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The problem of the firm: the surplus `y` has the differential `(m - a) dt + σ dB` if dividends
are paid at the rate `a ∈ [0, K]`, the reward is the dividend, and the firm is closed when the
surplus is `0`. -/
def dividendProblem (m σ K : ℝ) : ControlProblem Unit Unit (Icc (0 : ℝ) K) where
  drift _ _ _ a := m - a
  noise _ _ _ _ _ := σ
  running _ _ a := a
  payoff _ _ := 0
  domain := {y | 0 < y ()}
  states := {y | 0 ≤ y ()}
  horizon := 0
  isOpen_domain := isOpen_lt continuous_const (continuous_apply ())
  domain_subset y hy := show (0 : ℝ) ≤ y () from le_of_lt hy
  measurable_drift _ := by fun_prop
  measurable_noise _ _ := measurable_const
  measurable_running := by fun_prop
  measurable_payoff := measurable_const

/-- The rate `β > 0` with `σ²β²/2 = (m - K) β + δ` at which the value approaches `K / δ`. -/
def decayRate (m σ K δ : ℝ) : ℝ := (m - K + √((m - K) ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2

theorem decayRate_pos (m K : ℝ) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ) : 0 < decayRate m σ K δ := by
  refine div_pos ?_ (by positivity)
  have h : |m - K| < √((m - K) ^ 2 + 2 * σ ^ 2 * δ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
  linarith [neg_abs_le (m - K)]

theorem decayRate_eq (m K : ℝ) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ) :
    σ ^ 2 / 2 * decayRate m σ K δ ^ 2 = (m - K) * decayRate m σ K δ + δ := by
  have h := Real.sq_sqrt (show 0 ≤ (m - K) ^ 2 + 2 * σ ^ 2 * δ by positivity)
  rw [decayRate]
  generalize √((m - K) ^ 2 + 2 * σ ^ 2 * δ) = s at *
  field_simp
  linear_combination h

/-- The dividend limit times the decay rate is at most the discount rate if and only if
`2 m K ≤ δ σ²`. -/
theorem mul_decayRate_le_iff (m : ℝ) {σ K δ : ℝ} (hσ : σ ≠ 0) (hK : 0 < K) (hδ : 0 < δ) :
    K * decayRate m σ K δ ≤ δ ↔ 2 * m * K ≤ δ * σ ^ 2 := by
  have hβ := decayRate_pos m K hσ hδ
  have h := decayRate_eq m K hσ hδ
  have hs : 0 < σ ^ 2 := by positivity
  set β := decayRate m σ K δ
  have e : δ * (δ * σ ^ 2 - 2 * m * K)
      = (δ - K * β) * (σ ^ 2 * (δ + K * β) - 2 * K * (m - K)) := by
    linear_combination (2 * K ^ 2) * h
  have hp : 0 < σ ^ 2 * (δ + K * β) - 2 * K * (m - K) := by
    have h1 : β * (σ ^ 2 * β - 2 * (m - K)) = 2 * δ := by linear_combination 2 * h
    have h2 : 0 < σ ^ 2 * β - 2 * (m - K) := pos_of_mul_pos_right (h1 ▸ by positivity) hβ.le
    nlinarith [mul_pos hK h2, mul_pos hs hδ]
  constructor
  · intro h1
    have h2 := e ▸ mul_nonneg (sub_nonneg.2 h1) hp.le
    linarith [nonneg_of_mul_nonneg_right h2 hδ]
  · intro h1
    have h2 := e ▸ mul_nonneg hδ.le (sub_nonneg.2 h1)
    linarith [nonneg_of_mul_nonneg_left h2 hp]

/-- The mean of the discounted dividends if they are paid at the constant rate `K` until the firm is
closed, as a function of the surplus. -/
def value (δ K β : ℝ) (y : Unit → ℝ) : ℝ := K / δ * (1 - Real.exp (-(β * y ())))

/-- The value function, with its derivatives. -/
theorem value_derivatives (δ K β : ℝ) (D : Set (Unit → ℝ)) (hD : IsOpen D) :
    ContDiffOn ℝ 2 (value δ K β) D ∧
      (∀ y ∈ D, pd (value δ K β) () y = K / δ * β * Real.exp (-(β * y ()))) ∧
      ∀ y ∈ D, pd2 (value δ K β) () () y = -(K / δ * β ^ 2 * Real.exp (-(β * y ()))) := by
  have hline {g : ℝ → ℝ} {g' : ℝ} (y : Unit → ℝ) (h : HasDerivAt g g' (y ())) (i : Unit) :
      HasLineDerivAt ℝ (fun y : Unit → ℝ ↦ g (y ())) g' y (Pi.single i 1) := by
    have h1 : HasDerivAt (fun s ↦ g (y () + s)) g' 0 :=
      HasDerivAt.comp_const_add (y ()) 0 (by rwa [add_zero])
    simpa [HasLineDerivAt] using h1
  have he (z : ℝ) : HasDerivAt (fun z ↦ Real.exp (-(β * z))) (Real.exp (-(β * z)) * -(β * 1)) z :=
    ((hasDerivAt_id z).const_mul β).neg.exp
  obtain ⟨h1, h2, h3⟩ := contDiffOn_two_of_hasLineDerivAt (g := value δ K β)
    (g' := fun _ y ↦ K / δ * β * Real.exp (-(β * y ())))
    (g'' := fun _ _ y ↦ -(K / δ * β ^ 2 * Real.exp (-(β * y ())))) hD
    (fun i y _ ↦ hline y (g := fun z ↦ K / δ * (1 - Real.exp (-(β * z))))
      ((((he (y ())).const_sub 1).const_mul (K / δ)).congr_deriv (by ring)) i)
    (fun _ ↦ by fun_prop)
    (fun _ i y _ ↦ hline y (g := fun z ↦ K / δ * β * Real.exp (-(β * z)))
      (((he (y ())).const_mul (K / δ * β)).congr_deriv (by ring)) i) fun _ _ ↦ by fun_prop
  exact ⟨h1, fun y hy ↦ h2 () y hy, fun y hy ↦ h3 () () y hy⟩

variable {m σ K δ x b : ℝ}

/-- What a dividend rate `a` falls short of the reward in the stationary equation for the value of
the constant rate `b`. There is no condition on `K` and `b`. -/
theorem sub_hamiltonian_value (hσ : σ ≠ 0) (hδ : 0 < δ) (b : ℝ) (t : ℝ≥0) {y : Unit → ℝ}
    (hy : y ∈ (dividendProblem m σ K).domain) (a : Icc (0 : ℝ) K) :
    δ * value δ b (decayRate m σ b δ) y
      - (dividendProblem m σ K).hamiltonian (fun i p ↦ pd (value δ b (decayRate m σ b δ)) i p.2)
        (fun i k p ↦ pd2 (value δ b (decayRate m σ b δ)) i k p.2) t y a
      = (b - a) * (1 - b * decayRate m σ b δ / δ * Real.exp (-(decayRate m σ b δ * y ()))) := by
  obtain ⟨-, h1, h2⟩ := value_derivatives δ b (decayRate m σ b δ) (dividendProblem m σ K).domain
    (dividendProblem m σ K).isOpen_domain
  have h := decayRate_eq m b hσ hδ
  simp only [ControlProblem.hamiltonian, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, h1 y hy, h2 y hy]
  simp only [dividendProblem, value]
  field_simp
  linear_combination b * Real.exp (-(decayRate m σ b δ * y ())) * 2 * h

private theorem one_sub_pos (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K) (h : 2 * m * K ≤ δ * σ ^ 2)
    {z : ℝ} (hz : 0 < z) :
    0 < 1 - K * decayRate m σ K δ / δ * Real.exp (-(decayRate m σ K δ * z)) := by
  have h1 : K * decayRate m σ K δ / δ ≤ 1 :=
    (div_le_one hδ).2 ((mul_decayRate_le_iff m hσ hK hδ).2 h)
  have h2 : Real.exp (-(decayRate m σ K δ * z)) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (decayRate_pos m K hσ hδ) hz))
  linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(decayRate m σ K δ * z))).le]

/-- The value is a supersolution of the stationary equation, if `2 m K ≤ δ σ²`. -/
theorem isStationarySupersolution_value (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K)
    (h : 2 * m * K ≤ δ * σ ^ 2) :
    (dividendProblem m σ K).IsStationarySupersolution δ (value δ K (decayRate m σ K δ)) where
  contDiffOn := (value_derivatives δ K _ _ (dividendProblem m σ K).isOpen_domain).1
  continuousOn := by unfold value; fun_prop
  hamiltonian_le t y hy a := by
    rw [← sub_nonneg, sub_hamiltonian_value hσ hδ K t hy a]
    exact mul_nonneg (sub_nonneg.2 a.2.2) (one_sub_pos hσ hδ hK h hy).le
  payoff_le t y (hy : 0 ≤ y ()) (hy' : ¬0 < y ()) := by
    simp [dividendProblem, value, le_antisymm (not_lt.1 hy') hy]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- The surplus if dividends are paid at the constant rate `K`. -/
def rateSurplus (m σ K x : ℝ) (B : ℝ≥0 → Ω → ℝ) (_ : Unit) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + (m - K) * t + σ * (B t ω - B 0 ω)

/-- Paying at a constant rate is an admissible control. -/
theorem isPerpetualControl_const (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (a : Icc (0 : ℝ) K) (hx : 0 ≤ x) :
    (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x)
      (fun _ _ ↦ a) (rateSurplus m σ a x B) := by
  have hc (i : Unit) (ω : Ω) : Continuous fun t ↦ rateSurplus m σ a x B i t ω := by
    have := hBc ω
    unfold rateSurplus
    fun_prop
  refine .of_hasItoDifferential measurable_const (fun _ t ↦ ?_) hc (fun _ _ ↦ by
    simp [rateSurplus]) (ae_of_all _ fun ω T ↦ ?_) (ae_of_all _ fun ω T ↦ ?_) fun T _ ↦ ?_
  · exact stronglyMeasurable_const.add (((hB.stronglyAdapted t).sub
      ((hB.stronglyAdapted 0).mono (ℱ.mono zero_le))).const_mul σ)
  · refine mem_of_le_exitCap (X := fun t ω i ↦ rateSurplus m σ a x B i t ω)
      (K := {y : Unit → ℝ | 0 ≤ y ()}) (continuous_pi fun i ↦ hc i ω)
      (isClosed_le continuous_const (continuous_apply ()))
      (dividendProblem m σ K).domain_subset ?_ le_rfl
    simpa [rateSurplus] using hx
  · exact integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
  · have h1 := (HasItoDifferential.const (T := T) (IsBrownianFamily.singleton hB) (fun _ ↦ hBc)
      x).add (HasItoDifferential.drift_add_brownian (.singleton hB) (fun _ ↦ hBc) T (m - a)
        fun _ ↦ σ) fun _ ↦ hBc
    refine h1.congr ?_ ?_ ?_
    · filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0 t _
      simp [rateSurplus, h0, add_assoc]
    · exact ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp [dividendProblem]
    · exact fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp [dividendProblem]

private theorem abs_value_le (hσ : σ ≠ 0) (hδ : 0 < δ) (hb : 0 ≤ b) :
    ∀ y ∈ (dividendProblem m σ K).states, |value δ b (decayRate m σ b δ) y| ≤ b / δ := fun y hy ↦ by
  have h1 : Real.exp (-(decayRate m σ b δ * y ())) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (decayRate_pos m b hσ hδ).le hy))
  have h2 := Real.exp_pos (-(decayRate m σ b δ * y ()))
  have h3 : 0 ≤ b / δ := by positivity
  rw [value, abs_of_nonneg (mul_nonneg h3 (sub_nonneg.2 h1))]
  exact mul_le_of_le_one_right h3 (by linarith)

/-- Along the surplus of a constant rate its value solves the equation of this rate. -/
private theorem hamiltonian_const (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (a : Icc (0 : ℝ) K)
    (hx : 0 ≤ x) :
    ∀ᵐ p ∂(timeMeasure.prod μ).restrict
        ((dividendProblem m σ K).activeSet 0 (rateSurplus m σ a x B)),
      (dividendProblem m σ K).hamiltonian (fun i p ↦ pd (value δ a (decayRate m σ a δ)) i p.2)
        (fun i k p ↦ pd2 (value δ a (decayRate m σ a δ)) i k p.2) p.1
        (fun k ↦ rateSurplus m σ a x B k p.1 p.2) a
      = δ * value δ a (decayRate m σ a δ) fun k ↦ rateSurplus m σ a x B k p.1 p.2 := by
  filter_upwards [ae_restrict_mem
    (isPerpetualControl_const hB hBc a hx).measurableSet_activeSet] with p hp
  have h1 := sub_hamiltonian_value (m := m) hσ hδ a p.1
    (ControlProblem.mem_domain_of_mem_activeSet hp) a
  rw [sub_self, zero_mul] at h1
  exact (sub_eq_zero.1 h1).symm

/-- When the firm is closed, the value of a constant rate is zero. -/
private theorem value_exit (β : ℝ) {a : ℝ≥0 → Ω → Icc (0 : ℝ) K} {X : Unit → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily (fun _ : Unit ↦ B) ℱ μ}
    (h : (dividendProblem m σ K).IsPerpetualControl hB 0 (fun _ ↦ x) a X) :
    ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, (dividendProblem m σ K).lifetime X ω = τ →
      (dividendProblem m σ K).payoff τ (fun k ↦ X k τ ω) = value δ b β fun k ↦ X k τ ω := by
  filter_upwards [ControlProblem.exit_mem_states h] with ω hω τ hτ
  obtain ⟨h1, h2⟩ := hω τ hτ
  have h3 : X () τ ω = 0 := le_antisymm (not_lt.1 h2) h1
  simp [value, h3, dividendProblem]

omit [IsProbabilityMeasure μ] in
private theorem expectedReward_ne_bot (a : ℝ≥0 → Ω → Icc (0 : ℝ) K) (X : Unit → ℝ≥0 → Ω → ℝ) :
    ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (ControlProblem.expectedReward_nonneg
    (fun t y a ↦ mul_nonneg (Real.exp_pos _).le a.2.1) fun t y ↦ by
      simp [ControlProblem.discount, dividendProblem])

/-- **The value of a constant rate.** If the dividends are paid at a constant rate `a ≤ K` until the
firm is closed, their discounted mean is `(a / δ) (1 - exp (-β x))` with the decay rate `β` that
belongs to `a`. The rate need not be the best one. -/
theorem expectedReward_const (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (a : Icc (0 : ℝ) K)
    (hx : 0 < x) :
    ((dividendProblem m σ K).discount δ).expectedReward μ 0 (fun _ _ ↦ a) (rateSurplus m σ a x B)
      = ((a / δ * (1 - Real.exp (-(decayRate m σ a δ * x))) : ℝ) : EReal) := by
  have hu := isPerpetualControl_const (m := m) (σ := σ) hB hBc a hx.le
  have hc : ContinuousOn (value δ a (decayRate m σ a δ)) (dividendProblem m σ K).states := by
    unfold value; fun_prop
  have hT := hu.isTransversal_discount hx hδ hc (abs_value_le hσ hδ a.2.1)
  exact hu.expectedReward_discount_eq (fun _ ↦ hBc) hx
    (value_derivatives δ a _ _ (dividendProblem m σ K).isOpen_domain).1 hc
    (hamiltonian_const hB hBc hσ hδ a hx.le) (value_exit _ hu) hT.1 hT.2 (expectedReward_ne_bot _ _)

/-- **Pay at the full rate until the firm is closed.** Let `2 m K ≤ δ σ²`. Among all predictable
dividend rates between `0` and `K`, with the surplus `x > 0` at the start, the greatest mean of the
discounted dividends up to the closure is `(K / δ) (1 - exp (-β x))`. -/
theorem isGreatest_dividends (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K) (hx : 0 < x)
    (h : 2 * m * K ≤ δ * σ ^ 2) :
    IsGreatest {r | ∃ a X, (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0
        (fun _ ↦ x) a X ∧ r = ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X}
      ((K / δ * (1 - Real.exp (-(decayRate m σ K δ * x))) : ℝ) : EReal) := by
  let a : Icc (0 : ℝ) K := ⟨K, hK.le, le_rfl⟩
  have hu := isPerpetualControl_const (m := m) (σ := σ) hB hBc a hx.le
  exact (isStationarySupersolution_value hσ hδ hK h).isGreatest_of_bounded (x := fun _ ↦ x) hδ
    (fun _ ↦ hBc) hx (abs_value_le hσ hδ hK.le) hu (hamiltonian_const hB hBc hσ hδ a hx.le)
    ((value_exit _ hu).mono fun _ hω τ hτ ↦ (hω τ hτ).ge) (expectedReward_ne_bot _ _)

/-- **No other policy is as good.** A dividend rate that reaches the greatest mean is `K` at almost
all times before the firm is closed. -/
theorem dividend_ae_eq_full (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hδ : 0 < δ) (hK : 0 < K) (hx : 0 < x)
    (h : 2 * m * K ≤ δ * σ ^ 2) {a : ℝ≥0 → Ω → Icc (0 : ℝ) K} {X : Unit → ℝ≥0 → Ω → ℝ}
    (ha : (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x) a X)
    (hopt : ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X
      = (K / δ * (1 - Real.exp (-(decayRate m σ K δ * x))) : ℝ)) :
    ∀ᵐ p ∂(timeMeasure.prod μ).restrict ((dividendProblem m σ K).activeSet 0 X),
      (a p.1 p.2 : ℝ) = K := by
  have hv := isStationarySupersolution_value hσ hδ hK h
  filter_upwards [hv.hamiltonian_ae_eq ha (fun _ ↦ hBc) hx
    (ha.isTransversal_discount hx hδ hv.continuousOn (abs_value_le hσ hδ hK.le)).1 hopt,
    ae_restrict_mem ha.measurableSet_activeSet] with p h1 hp
  have hy := ControlProblem.mem_domain_of_mem_activeSet hp
  have h2 := sub_hamiltonian_value (m := m) hσ hδ K p.1 hy (a p.1 p.2)
  rw [h1, sub_self] at h2
  have h3 := (mul_eq_zero.1 h2.symm).resolve_right (one_sub_pos hσ hδ hK h hy).ne'
  linarith

/-- **A bound for every cap.** If the earnings `m` are not negative, no dividend policy is worth
more than the surplus and the earnings for ever, `x + m / δ`. This function of the surplus is
unbounded, but it is nonnegative, and that is enough for the theorem. -/
theorem expectedReward_le_add (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hδ : 0 < δ) (hm : 0 ≤ m) (hx : 0 < x)
    {a : ℝ≥0 → Ω → Icc (0 : ℝ) K} {X : Unit → ℝ≥0 → Ω → ℝ}
    (ha : (dividendProblem m σ K).IsPerpetualControl (.singleton hB) 0 (fun _ ↦ x) a X) :
    ((dividendProblem m σ K).discount δ).expectedReward μ 0 a X ≤ ((x + m / δ : ℝ) : EReal) := by
  have hl (y : Unit → ℝ) (i : Unit) :
      HasLineDerivAt ℝ (fun y : Unit → ℝ ↦ y () + m / δ) 1 y (Pi.single i 1) := by
    simpa [HasLineDerivAt] using ((hasDerivAt_id (0 : ℝ)).const_add (y ())).add_const (m / δ)
  obtain ⟨h1, h2, h3⟩ := contDiffOn_two_of_hasLineDerivAt (g := fun y : Unit → ℝ ↦ y () + m / δ)
    (g' := fun _ _ ↦ 1) (g'' := fun _ _ _ ↦ 0) (dividendProblem m σ K).isOpen_domain
    (fun i y _ ↦ hl y i) (fun _ ↦ continuousOn_const)
    (fun _ i y _ ↦ by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
    fun _ _ ↦ continuousOn_const
  have h4 (y) (hy : y ∈ (dividendProblem m σ K).domain) : pd (fun y ↦ y () + m / δ) () y = 1 :=
    h2 () y hy
  have h5 (y) (hy : y ∈ (dividendProblem m σ K).domain) : pd2 (fun y ↦ y () + m / δ) () () y = 0 :=
    h3 () () y hy
  have hv : (dividendProblem m σ K).IsStationarySupersolution δ fun y ↦ y () + m / δ :=
    { contDiffOn := h1
      continuousOn := by fun_prop
      hamiltonian_le := fun t y hy a ↦ by
        simp only [ControlProblem.hamiltonian, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.sum_singleton, h4 y hy, h5 y hy]
        have h6 : 0 < δ * y () := mul_pos hδ hy
        have h7 : δ * (m / δ) = m := mul_div_cancel₀ m hδ.ne'
        simp only [dividendProblem]
        linarith
      payoff_le := fun _ y hy _ ↦ add_nonneg hy (by positivity) }
  exact hv.expectedReward_le_of_nonneg ha (fun _ ↦ hBc) hx fun y hy ↦ add_nonneg hy (by positivity)

/-- **The full rate is not always the best.** With earnings of 4 a year, the volatility 10,
dividends of at most 11 a year and the discount rate 7.5%, the constant rate 5 is worth more than
the full rate 11 from every surplus up to 25. -/
theorem five_better_than_eleven (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x) (hx' : x ≤ 25) :
    ((dividendProblem 4 10 11).discount 0.075).expectedReward μ 0
        (fun _ _ ↦ ⟨11, by norm_num⟩) (rateSurplus 4 10 11 x B)
      < ((dividendProblem 4 10 11).discount 0.075).expectedReward μ 0
        (fun _ _ ↦ ⟨5, by norm_num⟩) (rateSurplus 4 10 5 x B) := by
  have h1 : decayRate 4 10 11 0.075 = 0.01 := by
    rw [decayRate, show ((4 : ℝ) - 11) ^ 2 + 2 * 10 ^ 2 * 0.075 = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have h2 : decayRate 4 10 5 0.075 = 0.03 := by
    rw [decayRate, show ((4 : ℝ) - 5) ^ 2 + 2 * 10 ^ 2 * 0.075 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have h3 := expectedReward_const (m := 4) (σ := 10) (K := 11) (δ := 0.075) hB hBc (by norm_num)
    (by norm_num) ⟨11, by norm_num⟩ hx
  have h4 := expectedReward_const (m := 4) (σ := 10) (K := 11) (δ := 0.075) hB hBc (by norm_num)
    (by norm_num) ⟨5, by norm_num⟩ hx
  simp only [h1, h2] at h3 h4
  rw [h3, h4, EReal.coe_lt_coe_iff, show -(0.03 * x) = (3 : ℕ) * -(0.01 * x) by push_cast; ring,
    Real.exp_nat_mul]
  have h5 : 0.75 ≤ Real.exp (-(0.01 * x)) := by linarith [Real.add_one_le_exp (-(0.01 * x))]
  have h6 : Real.exp (-(0.01 * x)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  generalize Real.exp (-(0.01 * x)) = q at h5 h6
  -- `5 (1 - q³) - 11 (1 - q) = (1 - q) (5 q² + 5 q - 6)`
  have h7 : 0 < (1 - q) * (5 * q ^ 2 + 5 * q - 6) := mul_pos (by linarith) (by nlinarith)
  have h8 : 5 / 0.075 * (1 - q ^ 3) - 11 / 0.075 * (1 - q)
      = (1 - q) * (5 * q ^ 2 + 5 * q - 6) / 0.075 := by ring
  linarith [div_pos h7 (by norm_num : (0 : ℝ) < 0.075)]

/-- **The example**: earnings of 1 a year with the volatility 10, dividends of at most 2 a year, and
the discount rate 7.5%. The firm pays out twice its earnings, and the owners' claim is worth
`(80/3) (1 - exp (-0.03 x))`. -/
theorem isGreatest_example (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hx : 0 < x) :
    IsGreatest {r | ∃ a X, (dividendProblem 1 10 2).IsPerpetualControl (.singleton hB) 0
        (fun _ ↦ x) a X ∧ r = ((dividendProblem 1 10 2).discount 0.075).expectedReward μ 0 a X}
      ((80 / 3 * (1 - Real.exp (-(0.03 * x))) : ℝ) : EReal) := by
  have h1 : decayRate 1 10 2 0.075 = 0.03 := by
    rw [decayRate, show ((1 : ℝ) - 2) ^ 2 + 2 * 10 ^ 2 * 0.075 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have h2 := isGreatest_dividends (m := 1) (σ := 10) (K := 2) (δ := 0.075) hB hBc (by norm_num)
    (by norm_num) (by norm_num) hx (by norm_num)
  rwa [h1, show (2 : ℝ) / 0.075 = 80 / 3 by norm_num] at h2

end MathFinLib.Examples.CappedDividends
