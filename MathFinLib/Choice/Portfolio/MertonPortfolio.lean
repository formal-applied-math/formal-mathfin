/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.RiskAversion
public import MathFinLib.Pricing.SelfFinancingNumeraire
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
public import MathFinLib.Probability.Brownian.Ito.ItoProductRule
public import MathFinLib.Probability.Brownian.SDE.HJBVerification
public import MathFinLib.Probability.Gaussian.GaussianMoments

/-!
# Merton's portfolio problem

An investor with the wealth `w` at the time `t₀` holds the amount `φ_t` in a stock with the return
`m dt + σ dB`, and the rest in a bank account with the rate `r`. The wealth follows

`dX = (r X + φ (m - r)) dt + σ φ dB`,

and the investor maximises the expected utility `E[U(X_T)]` with constant relative risk aversion
`γ > 0`. The answer (Merton) is to hold the constant fraction `π* = (m - r) / (γ σ²)` of the wealth
in the stock, at every time and whatever the horizon.

A strategy (`IsWealth`) is any predictable process `φ` of finite energy whose wealth stays
nonnegative. No bound, no moment and no Markov form is asked, borrowing and short sales are allowed,
and the wealth may reach zero. Every constant fraction is one (`isWealth_fractionWealth`). The only
other condition is on the utility of zero wealth: if the utility tends to `-∞` at zero, as for
`γ ≥ 1`, the terminal wealth has to be positive, because the Lean functions `crraUtility γ` and
`Real.log` have the value `0` there.

The utility is a function `U` with `U'(z) = z ^ (-γ)` for `z > 0`: up to a constant `crraUtility γ`
or, for `γ = 1`, the logarithm. The value function is `U(x exp(κ (T - t)))` with
`κ = r + (m - r)² / (2 γ σ²)`. For `γ ≥ 1` it is not bounded below, and the integrable lower bound
that the verification theorem asks for is not known for a general strategy. So the theorem is
applied to `X` plus an amount `ε` in the bank account, which stays away from zero, and then `ε`
tends to zero. This works for all `γ > 0` at once. For `0 < γ < 1` the value function is bounded
below, and `isGreatest_integral_reward_crraUtility` takes the answer from the verification theorem
alone.

The wealth equation is the one of a self-financing portfolio: `Δ` shares and `ψ` units of the bank
account that are self-financing are the strategy that holds the amount `Δ S` in the stock
(`exists_isWealth_of_isSelfFinancingPortfolio`).

## Main definitions

* `MertonPortfolio.mertonFraction`: the fraction `(m - r) / (γ σ²)`.
* `MertonPortfolio.growthRate`: the certainty-equivalent growth rate of a constant fraction.
* `MertonPortfolio.investmentProblem`: the investment problem as a `ControlProblem`.
* `MertonPortfolio.IsWealth`: a strategy with its wealth.
* `MertonPortfolio.fractionWealth`: the wealth of a constant fraction, a geometric Brownian motion.

## Main results

* `MertonPortfolio.isGreatest_integral_utility`: the Merton fraction is optimal among all
  strategies; `isGreatest_integral_crraUtility` and `isGreatest_integral_log` are the two cases.
* `MertonPortfolio.IsWealth.ae_eq_mertonFraction_mul`: every optimal strategy holds the Merton
  fraction at almost all times.
* `MertonPortfolio.isMaxOn_integral_utility_fractionWealth_iff`: among the constant fractions the
  Merton fraction is the only maximiser.
* `MertonPortfolio.integral_utility_fractionWealth`: the certainty equivalent of a constant fraction
  is `w exp((r + π (m - r) - γ σ² π² / 2) (T - t₀))`.
* `MertonPortfolio.isGreatest_integral_reward_crraUtility`: the case `0 < γ < 1` as an instance of
  the verification theorem.
* `MertonPortfolio.exists_isWealth_of_isSelfFinancingPortfolio`: a self-financing portfolio with a
  nonnegative value is a strategy.
* `MertonPortfolio.isGreatest_hamiltonian_value`, `MertonPortfolio.gap_investmentProblem`: the
  value function solves the Hamilton–Jacobi–Bellman equation, and the shortfall of a strategy is a
  positive multiple of its squared distance from the Merton fraction of the wealth.

## References

* [R. C. Merton, *Lifetime portfolio selection under uncertainty: the continuous-time
  case*][Merton1969]
* [H. Pham, *Continuous-time Stochastic Control and Optimization with Financial
  Applications*][Pham2009], Chapter 3

## Tags

Merton problem, portfolio choice, CRRA utility, logarithmic utility, growth rate, Kelly criterion,
stochastic control, MSC 91G10, MSC 49L20, JEL G11, JEL C61
-/

@[expose] public section

noncomputable section
namespace MathFinLib.MertonPortfolio

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonIto MathFinLib.StochasticControl
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc timeMeasure_singleton)
open MathFinLib.ItoFormulaAdapted (exp_eq_one_add_driftPath)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open MathFinLib.ContinuousMarket
open scoped NNReal ENNReal

/-! ### The Merton fraction -/

/-- The Merton fraction `(m - r) / (γ σ²)`: the excess return of the stock over its variance, times
the risk tolerance `1 / γ`. -/
def mertonFraction (r m σ γ : ℝ) : ℝ := (m - r) / (γ * σ ^ 2)

/-- The certainty-equivalent growth rate `r + π (m - r) - γ σ² π² / 2` of an investor with relative
risk aversion `γ` who holds the constant fraction `π` of the wealth in the stock. -/
def growthRate (r m σ γ π : ℝ) : ℝ := r + π * (m - r) - γ * σ ^ 2 * π ^ 2 / 2

variable {r m σ γ : ℝ}

/-- The growth rate of a constant fraction falls short of the best one by `γ σ² (π - π*)² / 2`. -/
theorem growthRate_eq (hγ : γ ≠ 0) (hσ : σ ≠ 0) (π : ℝ) : growthRate r m σ γ π
    = growthRate r m σ γ (mertonFraction r m σ γ)
      - γ * σ ^ 2 / 2 * (π - mertonFraction r m σ γ) ^ 2 := by
  simp only [growthRate, mertonFraction]
  field_simp
  ring

/-- The best growth rate is `r + (m - r)² / (2 γ σ²)`. -/
theorem growthRate_mertonFraction (hγ : γ ≠ 0) (hσ : σ ≠ 0) :
    growthRate r m σ γ (mertonFraction r m σ γ) = r + (m - r) ^ 2 / (2 * γ * σ ^ 2) := by
  simp only [growthRate, mertonFraction]
  field_simp
  ring

/-! ### The control problem and its value function -/

/-- The investment problem as a control problem: the state is the wealth, the control is the amount
of money in the stock, and the reward is the utility `U` of the wealth at the horizon. The control
problem admits only wealth that stays positive. `IsWealth` also allows it to reach zero, and the
proofs then add a small bank deposit to stay inside the domain. -/
def investmentProblem (r m σ : ℝ) {U : ℝ → ℝ} (hU : Measurable U) (T : ℝ≥0) :
    ControlProblem Unit Unit ℝ where
  drift _ _ x a := r * x () + a * (m - r)
  noise _ _ _ _ a := σ * a
  running _ _ _ := 0
  payoff _ x := U (x ())
  domain := {x | 0 < x ()}
  states := {x | 0 < x ()}
  horizon := T
  isOpen_domain := isOpen_lt continuous_const (continuous_apply ())
  domain_subset := subset_rfl
  measurable_drift _ := by fun_prop
  measurable_noise _ _ := by fun_prop
  measurable_running := measurable_const
  measurable_payoff := hU.comp ((measurable_pi_apply ()).comp measurable_snd)

section Value

variable {U : ℝ → ℝ} {T : ℝ≥0}

/-- The value function of the investment problem: the utility of the wealth that grows at the
certainty-equivalent rate `κ` until the horizon. -/
def value (U : ℝ → ℝ) (κ T : ℝ) (t x : ℝ) : ℝ := U (x * Real.exp (κ * (T - t)))

/-- The time derivative of the value function. -/
def timeDerivValue (γ κ T : ℝ) (t x : ℝ) : ℝ :=
  (x * Real.exp (κ * (T - t))) ^ (-γ) * (x * (Real.exp (κ * (T - t)) * -κ))

/-- The derivative of the value function in the wealth. -/
def derivValue (γ κ T : ℝ) (t x : ℝ) : ℝ :=
  (x * Real.exp (κ * (T - t))) ^ (-γ) * Real.exp (κ * (T - t))

/-- The second derivative of the value function in the wealth. -/
def secondDerivValue (γ κ T : ℝ) (t x : ℝ) : ℝ :=
  -γ * (x * Real.exp (κ * (T - t))) ^ (-γ - 1) * Real.exp (κ * (T - t)) * Real.exp (κ * (T - t))

/-- For a utility with the marginal utility `z ^ (-γ)`, the value function is of class `C^{1,2}` on
the positive wealths. -/
theorem hasC12On_value (hU : ∀ z > 0, HasDerivAt U (z ^ (-γ)) z) (κ T : ℝ) :
    HasC12On (fun p : ℝ × (Unit → ℝ) ↦ value U κ T p.1 (p.2 ()))
      (fun p ↦ timeDerivValue γ κ T p.1 (p.2 ())) (fun _ p ↦ derivValue γ κ T p.1 (p.2 ()))
      (fun _ _ p ↦ secondDerivValue γ κ T p.1 (p.2 ())) {p | 0 < p.2 ()} := by
  have hpos {p : ℝ × ℝ} (hp : p ∈ {p : ℝ × ℝ | 0 < p.2}) :
      0 < p.2 * Real.exp (κ * (T - p.1)) := mul_pos hp (Real.exp_pos _)
  have hUc : ContinuousOn U (Ioi 0) := fun z hz ↦ (hU z hz).continuousAt.continuousWithinAt
  have hrc (q : ℝ) : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 * Real.exp (κ * (T - p.1))) ^ q)
      {p | 0 < p.2} := ContinuousOn.rpow_const (by fun_prop) fun p hp ↦ Or.inl (hpos hp).ne'
  refine HasC12On.of_scalar (U := {p | 0 < p.2}) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (hUc.comp (by fun_prop) fun p hp ↦ hpos hp) ((hrc _).mul (by fun_prop))
    ((hrc _).mul (by fun_prop)) (((continuousOn_const.mul (hrc _)).mul (by fun_prop)).mul
      (by fun_prop))
  · have h : HasDerivAt (fun s ↦ Real.exp (κ * (T - s))) (Real.exp (κ * (T - p.1)) * -κ) p.1 := by
      simpa using (((hasDerivAt_id' p.1).const_sub T).const_mul κ).exp
    exact (hU _ (hpos hp)).comp p.1 (h.const_mul p.2)
  · have h := (hU _ (hpos hp)).comp p.2 ((hasDerivAt_id' p.2).mul_const (Real.exp (κ * (T - p.1))))
    simpa [derivValue, value, Function.comp_def] using h
  · have h := ((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl (hpos hp).ne')).comp p.2
      ((hasDerivAt_id' p.2).mul_const (Real.exp (κ * (T - p.1))))).mul_const
        (Real.exp (κ * (T - p.1)))
    simpa [derivValue, secondDerivValue, Function.comp_def] using h

/-- The shortfall of the amount `a` in the stock in the Hamilton–Jacobi–Bellman equation is a
square: it vanishes exactly at the Merton fraction of the wealth. -/
theorem gap_investmentProblem (hUm : Measurable U) (hγ : γ ≠ 0) (hσ : σ ≠ 0) (T : ℝ≥0) (t : ℝ≥0)
    {x : Unit → ℝ} (hx : 0 < x ()) (a : ℝ) :
    let κ := growthRate r m σ γ (mertonFraction r m σ γ)
    (investmentProblem r m σ hUm T).gap (fun p ↦ timeDerivValue γ κ T p.1 (p.2 ()))
      (fun _ p ↦ derivValue γ κ T p.1 (p.2 ())) (fun _ _ p ↦ secondDerivValue γ κ T p.1 (p.2 ()))
      t x a
    = γ * σ ^ 2 / 2 * Real.exp (κ * (T - t)) * (x () * Real.exp (κ * (T - t))) ^ (-γ) / x ()
      * (a - mertonFraction r m σ γ * x ()) ^ 2 := by
  intro κ
  have hE := Real.exp_pos (κ * (T - t))
  have hκ : κ = r + (m - r) ^ 2 / (2 * γ * σ ^ 2) := growthRate_mertonFraction hγ hσ
  simp only [ControlProblem.gap, ControlProblem.hamiltonian, investmentProblem,
    timeDerivValue, derivValue, secondDerivValue, Finset.univ_unique, Finset.sum_singleton,
    Real.rpow_sub_one (mul_pos hx hE).ne',
    mertonFraction]
  generalize Real.exp (κ * (T - t)) = e at hE ⊢
  generalize (x () * e) ^ (-γ) = w
  rw [hκ]
  field_simp
  ring

/-- **The value function solves the Hamilton–Jacobi–Bellman equation** `∂ₜV + max_a H(a) = 0` of the
investment problem, and the Merton fraction of the wealth attains the maximum. -/
theorem isGreatest_hamiltonian_value (hUm : Measurable U) (hγ : 0 < γ) (hσ : σ ≠ 0) (T t : ℝ≥0)
    {x : Unit → ℝ} (hx : 0 < x ()) :
    let κ := growthRate r m σ γ (mertonFraction r m σ γ)
    IsGreatest (range ((investmentProblem r m σ hUm T).hamiltonian
      (fun _ p ↦ derivValue γ κ T p.1 (p.2 ())) (fun _ _ p ↦ secondDerivValue γ κ T p.1 (p.2 ()))
      t x))
      (-timeDerivValue γ κ T t (x ())) := by
  intro κ
  have h := gap_investmentProblem (r := r) (m := m) hUm hγ.ne' hσ T t hx
  simp only [ControlProblem.gap] at h
  refine ⟨⟨mertonFraction r m σ γ * x (), ?_⟩, ?_⟩
  · have h1 := h (mertonFraction r m σ γ * x ())
    rw [sub_self, zero_pow two_ne_zero, mul_zero] at h1
    linarith
  · rintro _ ⟨a, rfl⟩
    have h1 := h a
    have h2 := Real.rpow_pos_of_pos (mul_pos hx (Real.exp_pos (κ * (T - t)))) (-γ)
    have h3 : 0 ≤ γ * σ ^ 2 / 2 * Real.exp (κ * (T - t)) * (x () * Real.exp (κ * (T - t))) ^ (-γ)
        / x () * (a - mertonFraction r m σ γ * x ()) ^ 2 := by positivity
    linarith

/-- The value function is a classical supersolution, as a solution, with the utility as its value at
the horizon. -/
theorem isSupersolution_value (hUm : Measurable U) (hU : ∀ z > 0, HasDerivAt U (z ^ (-γ)) z)
    (hγ : 0 < γ) (hσ : σ ≠ 0) (T : ℝ≥0) :
    let κ := growthRate r m σ γ (mertonFraction r m σ γ)
    (investmentProblem r m σ hUm T).IsSupersolution (fun p ↦ value U κ T p.1 (p.2 ()))
      (fun p ↦ timeDerivValue γ κ T p.1 (p.2 ())) (fun _ p ↦ derivValue γ κ T p.1 (p.2 ()))
      (fun _ _ p ↦ secondDerivValue γ κ T p.1 (p.2 ())) {p | 0 < p.2 ()} := by
  intro κ
  have h := hasC12On_value hU κ T
  refine ⟨isOpen_lt continuous_const (by fun_prop), fun t _ x hx ↦ hx, h,
    h.continuousOn.mono fun p hp ↦ hp.2, fun t _ x hx a ↦ ?_, fun t _ x hx ht ↦ ?_⟩
  · exact ControlProblem.gap_nonneg_of_isLUB _
      (isGreatest_hamiltonian_value hUm hγ hσ T t hx).isLUB a
  · rcases ht with rfl | ht
    · simp [value, investmentProblem]
    · exact absurd hx ht

end Value

/-! ### Wealth processes -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {T t₀ : ℝ≥0} {w : ℝ} {φ X : ℝ≥0 → Ω → ℝ} {U : ℝ → ℝ}

/-- `X` is the wealth of an investor who holds the amount `φ` in a stock with return
`m dt + σ dB` and the rest in a bank account with the rate `r`, from the wealth `w` at the time `t₀`
until the horizon `T`: `dX = (r X + φ (m - r)) dt + σ φ dB`. The strategy `φ` is any predictable
process of finite energy on each path, with no bound and no moment; it may depend on the whole past.
The one constraint is that wealth never falls below zero. -/
structure IsWealth (hB : IsFilteredPreBrownian B ℱ μ) (r m σ : ℝ) (T t₀ : ℝ≥0) (w : ℝ)
    (φ X : ℝ≥0 → Ω → ℝ) : Prop where
  amount : PathwiseSquareIntegrable ℱ T φ
  adapted : StronglyAdapted ℱ X
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  initial : ∀ t ≤ t₀, ∀ ω, X t ω = w
  nonneg : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ X t ω
  equation : ∀ᵐ ω ∂μ, ∀ t, t₀ ≤ t → t ≤ T → X t ω = w
    + ∫ s in Ioc t₀ t, (r * X s ω + φ s ω * (m - r)) ∂timeMeasure
    + σ * (localItoMod hB amount t ω - localItoMod hB amount t₀ ω)

/-! ### No strategy does better -/

/-- The bank account that holds `1` at the time `t₀` earns interest at the rate `r`. -/
private theorem exp_rate_eq (r : ℝ) {t : ℝ≥0} (ht : t₀ ≤ t) :
    Real.exp (r * (t - t₀ : ℝ≥0))
      = 1 + ∫ s in Ioc t₀ t, r * Real.exp (r * (s - t₀ : ℝ≥0)) ∂timeMeasure := by
  have hc : Continuous fun s : ℝ≥0 ↦ r * Real.exp (r * s) := by fun_prop
  have hi (a b : ℝ≥0) : IntegrableOn (fun s : ℝ≥0 ↦ r * Real.exp (r * s)) (Ioc a b) timeMeasure :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h := exp_eq_one_add_driftPath r t
  rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := t₀)) ht,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi _ _) (hi _ _),
    ← add_assoc, ← exp_eq_one_add_driftPath r t₀] at h
  have he : ∫ s in Ioc t₀ t, r * Real.exp (r * (s - t₀ : ℝ≥0)) ∂timeMeasure
      = Real.exp (-(r * t₀)) * ∫ s in Ioc t₀ t, r * Real.exp (r * s) ∂timeMeasure := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [NNReal.coe_sub hs.1.le]
    rw [show r * ((s : ℝ) - t₀) = -(r * t₀) + r * s by ring, Real.exp_add]
    ring
  rw [he, NNReal.coe_sub ht, show r * ((t : ℝ) - t₀) = -(r * t₀) + r * t by ring, Real.exp_add, h,
    mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- The wealth with the additional amount `ε` in the bank account. -/
private def addBank (r ε : ℝ) (t₀ : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω + ε * Real.exp (r * (t - t₀ : ℝ≥0))

omit mΩ in
private theorem continuous_addBank (hX : ∀ ω, Continuous fun t ↦ X t ω) (r ε : ℝ) (ω : Ω) :
    Continuous fun t ↦ addBank r ε t₀ X t ω := (hX ω).add (by fun_prop)

section UpperBound

variable {hB : IsFilteredPreBrownian B ℱ μ}

/-- With a positive amount added in the bank account the wealth stays positive. -/
private theorem IsWealth.addBank_pos (h : IsWealth hB r m σ T t₀ w φ X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < addBank r ε t₀ X t ω :=
  h.nonneg.mono fun _ hω t ht ↦ add_pos_of_nonneg_of_pos (hω t ht) (by positivity)

/-- If the wealth stays positive, control ends only at the horizon. -/
private theorem IsWealth.ae_exit_eq (h : IsWealth hB r m σ T t₀ w φ X) (hU : Measurable U) {ε : ℝ}
    (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < addBank r ε t₀ X t ω) : ∀ᵐ ω ∂μ,
      (investmentProblem r m σ hU T).exit (fun _ ↦ addBank r ε t₀ X) ω = T := by
  filter_upwards [hpos] with ω hω
  exact le_antisymm (ControlProblem.exit_le _ _ _)
    (le_exitCap (investmentProblem r m σ hU T).isOpen_domain
      (continuous_pi fun _ ↦ continuous_addBank h.continuous r ε ω) le_rfl hω)

/-- If the wealth with an amount added in the bank account stays positive, it is a state process of
the investment problem, for the same amount in the stock. -/
private theorem IsWealth.isControlled (h : IsWealth hB r m σ T t₀ w φ X)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hU : Measurable U) {ε : ℝ}
    (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < addBank r ε t₀ X t ω) :
    (investmentProblem r m σ hU T).IsControlled (IsBrownianFamily.singleton hB) t₀
      (fun _ ↦ w + ε) φ fun _ ↦ addBank r ε t₀ X := by
  have hT := h.ae_exit_eq hU hpos
  have hφ (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) : IntegrableOn (fun s ↦ φ s ω) (Ioc t₀ t) timeMeasure :=
    IntegrableOn.mono_set ((h.amount.memLp ω).integrable one_le_two)
      (Ioc_subset_Ioc zero_le ht)
  have hXi (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun s ↦ r * X s ω) (Ioc t₀ t) timeMeasure :=
    ((h.continuous ω).const_mul r).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Ioc_subset_Icc_self
  have hei (t : ℝ≥0) : IntegrableOn (fun s : ℝ≥0 ↦ r * Real.exp (r * (s - t₀ : ℝ≥0)))
      (Ioc t₀ t) timeMeasure :=
    (show Continuous fun s : ℝ≥0 ↦ r * Real.exp (r * (s - t₀ : ℝ≥0)) by
      fun_prop).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  refine ⟨h.amount.predictable.measurable, fun _ t ↦ ?_,
    fun _ ↦ continuous_addBank h.continuous r ε, fun t ht _ ω ↦ ?_, ?_, ?_,
    ae_of_all _ fun ω ↦ integrableOn_zero,
    fun _ _ s ω ↦ σ * φ s ω, fun _ _ ↦ h.amount.const_mul σ,
    ae_of_all _ fun ω ↦ ae_of_all _ fun s _ _ ↦ rfl, ?_⟩
  · exact (h.adapted t).add stronglyMeasurable_const
  · simp [addBank, h.initial t ht, tsub_eq_zero_of_le ht]
  · filter_upwards [hT, hpos] with ω hω h0
    rw [hω]
    exact h0 T le_rfl
  · filter_upwards [hT] with ω hω _
    rw [hω]
    refine (((hXi ω T).add ((hei T).const_mul ε)).add ((hφ ω T le_rfl).mul_const (m - r))).congr
      (ae_of_all _ fun s ↦ ?_)
    simp only [investmentProblem, addBank, Pi.add_apply]
    ring
  · filter_upwards [hT, h.equation, localItoMod_const_mul hB hBc σ h.amount (h.amount.const_mul σ)]
      with ω hω hX hI t ht₀ ht _
    rw [hω] at ht
    have e1 : ∫ s in Ioc t₀ t, (investmentProblem r m σ hU T).drift () s
          (fun _ ↦ addBank r ε t₀ X s ω) (φ s ω) ∂timeMeasure
        = ∫ s in Ioc t₀ t, (r * X s ω + φ s ω * (m - r)) ∂timeMeasure
          + ε * ∫ s in Ioc t₀ t, r * Real.exp (r * (s - t₀ : ℝ≥0)) ∂timeMeasure := by
      rw [← integral_const_mul]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun s ↦ ?_)) (integral_add
        ((hXi ω t).add ((hφ ω t ht).mul_const (m - r))) ((hei t).const_mul ε))
      simp only [investmentProblem, addBank]
      ring
    rw [Finset.univ_unique, Finset.sum_singleton]
    change X t ω + ε * _ = w + ε + ∫ s in Ioc t₀ t, (investmentProblem r m σ hU T).drift () s
          (fun _ ↦ addBank r ε t₀ X s ω) (φ s ω) ∂timeMeasure
        + (localItoMod hB (h.amount.const_mul σ) t ω - localItoMod hB (h.amount.const_mul σ) t₀ ω)
    rw [e1, hX t ht₀ ht, hI t ht, hI t₀ (ht₀.trans ht), exp_rate_eq r ht₀]
    ring

variable (hU : ∀ z > 0, HasDerivAt U (z ^ (-γ)) z)
include hU

/-- A utility with a positive marginal utility is strictly increasing on the positive wealths. -/
theorem strictMonoOn_utility : StrictMonoOn U (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun z hz ↦ (hU z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
  rw [interior_Ioi] at hz
  rw [(hU z hz).deriv]
  exact Real.rpow_pos_of_pos hz _

/-- What the verification theorem gives for the wealth with the additional amount `ε`. -/
private theorem IsWealth.verification (hUm : Measurable U) (h : IsWealth hB r m σ T t₀ w φ X)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hγ : 0 < γ) (hσ : σ ≠ 0) (hw : 0 < w) (ht₀ : t₀ < T)
    (hXT : ∀ᵐ ω ∂μ, 0 < X T ω ∨ ∀ z > 0, U 0 ≤ U z) {ε : ℝ} (hε : 0 < ε) :
    let κ := growthRate r m σ γ (mertonFraction r m σ γ)
    Integrable (fun ω ↦ max (U (X T ω)) 0) μ ∧
    (Integrable (fun ω ↦ U (X T ω)) μ →
      ∫ ω, U (X T ω) ∂μ ≤ value U κ T t₀ (w + ε) ∧
      ∫⁻ ω, ∫⁻ s in Ioc t₀ T, ENNReal.ofReal (γ * σ ^ 2 / 2 * Real.exp (κ * (T - s))
        * (addBank r ε t₀ X s ω * Real.exp (κ * (T - s))) ^ (-γ) / addBank r ε t₀ X s ω
        * (φ s ω - mertonFraction r m σ γ * addBank r ε t₀ X s ω) ^ 2) ∂timeMeasure ∂μ
      ≤ ENNReal.ofReal (value U κ T t₀ (w + ε) - ∫ ω, U (X T ω) ∂μ)) := by
  intro κ
  have hT := h.ae_exit_eq hUm (h.addBank_pos hε)
  have hc := h.isControlled hBc hUm (h.addBank_pos hε)
  have hV := isSupersolution_value (r := r) (m := m) hUm hU hγ hσ T
  have hmono := strictMonoOn_utility hU
  have hBc' : ∀ (_ : Unit) ω, Continuous fun t ↦ B t ω := fun _ ↦ hBc
  have hx : (fun _ : Unit ↦ w + ε) ∈ (investmentProblem r m σ hUm T).domain := by
    change 0 < w + ε
    positivity
  have hlow : (investmentProblem r m σ hUm T).IsLowerBounded μ
      (fun p ↦ value U κ T p.1 (p.2 ())) t₀ φ fun _ ↦ addBank r ε t₀ X := by
    set δ := ε * Real.exp (-(|r| * T)) * Real.exp (-(|κ| * T)) with hδ
    refine ⟨fun _ ↦ -U δ, integrable_const _, ?_⟩
    filter_upwards [hT, h.nonneg] with ω hω h0 t _ ht
    rw [hω] at ht
    have ht' : (t : ℝ) ≤ T := ht
    have ht0 : (0 : ℝ) ≤ t := t.2
    have e1 : ε * Real.exp (-(|r| * T)) ≤ addBank r ε t₀ X t ω := by
      have h1 : -(|r| * T) ≤ r * (t - t₀ : ℝ≥0) := by
        have h2 : ((t - t₀ : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 (tsub_le_self.trans ht)
        have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg r)
        have h4 := mul_le_mul_of_nonneg_right (neg_abs_le r) (NNReal.coe_nonneg (t - t₀))
        linarith
      have h5 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hε.le
      have h6 := h0 t ht
      rw [addBank]
      linarith
    have e2 : Real.exp (-(|κ| * T)) ≤ Real.exp (κ * (T - t)) := by
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_left (sub_le_self (T : ℝ) ht0) (abs_nonneg κ)
      have h4 := mul_le_mul_of_nonneg_right (neg_abs_le κ) (sub_nonneg.2 ht')
      linarith
    have hδ0 : 0 < δ := by positivity
    have e3 : δ ≤ addBank r ε t₀ X t ω * Real.exp (κ * (T - t)) :=
      mul_le_mul e1 e2 (Real.exp_pos _).le (le_trans (by positivity) e1)
    simp only [neg_neg, investmentProblem, integral_zero, add_zero]
    exact hmono.monotoneOn hδ0 (hδ0.trans_le e3) e3
  have hrew : ∀ᵐ ω ∂μ, U (X T ω) ≤ (investmentProblem r m σ hUm T).reward t₀ φ
      (fun _ ↦ addBank r ε t₀ X) ω := by
    filter_upwards [hT, h.nonneg, hXT] with ω hω h0 h1
    have h2 : X T ω < addBank r ε t₀ X T ω := lt_add_of_pos_right _ (by positivity)
    rw [ControlProblem.reward, hω]
    simp only [investmentProblem, integral_zero, zero_add]
    rcases (h0 T le_rfl).eq_or_lt with h3 | h3
    · rw [← h3] at h1 h2 ⊢
      exact (h1.resolve_left (lt_irrefl _)) _ h2
    · exact (hmono h3 (h3.trans h2) h2).le
  have hpos := hV.integrable_reward_posPart hc hBc' ht₀ hx hlow
  have hUX : AEStronglyMeasurable (fun ω ↦ U (X T ω)) μ :=
    (hUm.comp ((h.adapted T).mono (ℱ.le T)).measurable).aestronglyMeasurable
  refine ⟨hpos.mono' (hUX.sup aestronglyMeasurable_const) ?_, fun hi ↦ ?_⟩
  · filter_upwards [hrew] with ω hω
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max_right _ hω
  have hR : Integrable ((investmentProblem r m σ hUm T).reward t₀ φ
      fun _ ↦ addBank r ε t₀ X) μ := by
    refine (hpos.add hi.abs).mono' hc.stronglyMeasurable_reward.aestronglyMeasurable ?_
    filter_upwards [hrew] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    have h1 := neg_abs_le (U (X T ω))
    have h2 := abs_nonneg (U (X T ω))
    have h3 := le_max_right ((investmentProblem r m σ hUm T).reward t₀ φ
      (fun _ ↦ addBank r ε t₀ X) ω) 0
    have h4 := le_max_left ((investmentProblem r m σ hUm T).reward t₀ φ
      (fun _ ↦ addBank r ε t₀ X) ω) 0
    constructor <;> linarith
  have hle := integral_mono_ae hi hR hrew
  obtain ⟨h1, h2⟩ := hV.lintegral_gap_le hc hBc' ht₀ hx hlow hR
  refine ⟨hle.trans h1, le_trans (le_of_eq (lintegral_congr_ae ?_))
    (h2.trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left hle _)))⟩
  filter_upwards [hT, h.nonneg] with ω hω h0
  rw [hω]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have h3 : 0 < addBank r ε t₀ X s ω :=
    add_pos_of_nonneg_of_pos (h0 s hs.2) (by positivity)
  exact congrArg ENNReal.ofReal
    (gap_investmentProblem hUm hγ.ne' hσ T s (x := fun _ ↦ addBank r ε t₀ X s ω) h3 (φ s ω)).symm

private theorem tendsto_value_add (κ : ℝ) (hw : 0 < w) :
    Tendsto (fun n : ℕ ↦ value U κ T t₀ (w + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (value U κ T t₀ w)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (w + 1 / ((n : ℝ) + 1)) * Real.exp (κ * (T - t₀))) atTop
      (𝓝 (w * Real.exp (κ * (T - t₀)))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add w).mul_const
      (Real.exp (κ * (T - t₀)))
  exact (hU _ (by positivity)).continuousAt.tendsto.comp h1

/-- **The positive part of the utility of the terminal wealth is integrable**, for every strategy.
So the strategies whose utility is not integrable are those with the expected utility `-∞`. -/
theorem IsWealth.integrable_utility_posPart (hUm : Measurable U)
    (h : IsWealth hB r m σ T t₀ w φ X) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hγ : 0 < γ)
    (hσ : σ ≠ 0) (hw : 0 < w) (ht₀ : t₀ < T)
    (hXT : ∀ᵐ ω ∂μ, 0 < X T ω ∨ ∀ z > 0, U 0 ≤ U z) :
    Integrable (fun ω ↦ max (U (X T ω)) 0) μ :=
  (h.verification hU hUm hBc hγ hσ hw ht₀ hXT one_pos).1

/-- **No strategy does better than the growth rate of the Merton fraction**: the expected utility of
the terminal wealth is at most the utility of `w exp (κ (T - t₀))`. -/
theorem IsWealth.integral_utility_le (hUm : Measurable U) (h : IsWealth hB r m σ T t₀ w φ X)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hγ : 0 < γ) (hσ : σ ≠ 0) (hw : 0 < w) (ht₀ : t₀ < T)
    (hXT : ∀ᵐ ω ∂μ, 0 < X T ω ∨ ∀ z > 0, U 0 ≤ U z)
    (hi : Integrable (fun ω ↦ U (X T ω)) μ) :
    ∫ ω, U (X T ω) ∂μ
      ≤ U (w * Real.exp (growthRate r m σ γ (mertonFraction r m σ γ) * (T - t₀))) :=
  ge_of_tendsto (tendsto_value_add (t₀ := t₀) (T := T) hU _ hw) (Eventually.of_forall fun _ ↦
    ((h.verification hU hUm hBc hγ hσ hw ht₀ hXT Nat.one_div_pos_of_nat).2 hi).1)

end UpperBound

/-! ### Constant fractions -/

/-- The wealth of an investor who holds the constant fraction `π` of it in the stock, from the
wealth `w` at the time `t₀` on: a geometric Brownian motion with the drift `r + π (m - r)` and the
volatility `π σ`. -/
def fractionWealth (r m σ : ℝ) (t₀ : ℝ≥0) (w : ℝ) (B : ℝ≥0 → Ω → ℝ) (π : ℝ) (t : ℝ≥0) (ω : Ω) :
    ℝ :=
  w * Real.exp ((r + π * (m - r) - (π * σ) ^ 2 / 2) * (t - t₀ : ℝ≥0)
    + π * σ * (B t ω - B (min t t₀) ω))

omit mΩ in
/-- A constant fraction never loses all the wealth. -/
theorem fractionWealth_pos (hw : 0 < w) (π : ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < fractionWealth r m σ t₀ w B π t ω := by
  rw [fractionWealth]
  positivity

/-- **Every constant fraction is a strategy**: `fractionWealth` solves the wealth equation with the
amount `π X` in the stock. No sign or bound is asked of the fraction, so that borrowing and short
sales are covered. -/
theorem isWealth_fractionWealth (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hw : 0 < w) (π : ℝ) :
    IsWealth hB r m σ T t₀ w (fun t ω ↦ π * fractionWealth r m σ t₀ w B π t ω)
      (fractionWealth r m σ t₀ w B π) := by
  set α := r + π * (m - r) - (π * σ) ^ 2 / 2 with hα
  set β := π * σ with hβ
  set L : ℝ≥0 → Ω → ℝ := fun t ω ↦ α * (t - t₀ : ℝ≥0) + β * (B t ω - B (min t t₀) ω) with hL
  have hX (t : ℝ≥0) (ω : Ω) : fractionWealth r m σ t₀ w B π t ω = w * Real.exp (L t ω) := rfl
  have hLa : StronglyAdapted ℱ L := fun t ↦ stronglyMeasurable_const.add
    (((hB.stronglyAdapted t).sub ((hB.stronglyAdapted (min t t₀)).mono
      (ℱ.mono (min_le_left _ _)))).const_mul β)
  have hLc (ω : Ω) : Continuous fun t ↦ L t ω := by
    have h1 := hBc ω
    have h2 : Continuous fun t ↦ B (min t t₀) ω := h1.comp (continuous_id.min continuous_const)
    exact (continuous_const.mul (by fun_prop)).add (continuous_const.mul (h1.sub h2))
  have hXa : StronglyAdapted ℱ (fractionWealth r m σ t₀ w B π) := fun t ↦
    (Real.continuous_exp.comp_stronglyMeasurable (hLa t)).const_mul w
  have hXc (ω : Ω) : Continuous fun t ↦ fractionWealth r m σ t₀ w B π t ω :=
    continuous_const.mul (Real.continuous_exp.comp (hLc ω))
  have hXp : PathwiseSquareIntegrable ℱ T (fractionWealth r m σ t₀ w B π) :=
    .ofContinuous hXa hXc
  have h1 : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  have hb : PathwiseSquareIntegrable ℱ T fun s (_ : Ω) ↦ (Ioi t₀).indicator (fun _ ↦ β * 1) s :=
    (h1.const_mul β).indicator_Ioi t₀
  have hg : PathwiseSquareIntegrable ℱ T fun s ω ↦
      (Ioi t₀).indicator (fun s ↦ σ * (π * fractionWealth r m σ t₀ w B π s ω)) s :=
    ((hXp.const_mul π).const_mul σ).indicator_Ioi t₀
  have hIoc {t : ℝ≥0} : Ioc 0 t ∩ Ioi t₀ = Ioc t₀ t := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨zero_le.trans_lt h.1, h.2⟩, h.1⟩⟩
  have hLI : IsItoProcessUntil (IsBrownianFamily.singleton hB) T (fun _ ↦ T) (fun (_ : Unit) _ ↦ 0)
      (fun _ s _ ↦ (Ioi t₀).indicator (fun _ ↦ α) s)
      (fun _ _ s _ ↦ (Ioi t₀).indicator (fun _ ↦ β * 1) s) fun _ ↦ L := by
    refine ⟨fun _ ↦ hLa, fun _ ↦ hLc, fun _ ↦ ?_, ae_of_all _ fun ω _ ↦ ?_, fun _ _ ↦ hb, ?_⟩
    · exact ((measurable_const.indicator measurableSet_Ioi).comp
        measurable_fst_predictable).stronglyMeasurable
    · exact (integrableOn_const (by simp [timeMeasure_Ioc])).indicator measurableSet_Ioi
    · filter_upwards [localItoMod_indicator_Ioi hB hBc (h1.const_mul β) t₀ hb,
        localItoMod_const_mul hB hBc β h1 (h1.const_mul β), localItoMod_one hB hBc h1]
        with ω e1 e2 e3 t ht _
      have ht' : min t t₀ ≤ T := (min_le_left _ _).trans ht
      rw [setIntegral_indicator measurableSet_Ioi, hIoc, setIntegral_const, Finset.univ_unique,
        Finset.sum_singleton]
      change L t ω = 0 + _ + localItoMod hB hb t ω
      rw [e1 t ht, e2 t ht, e2 _ ht', e3 t ht, e3 _ ht', hL, measureReal_def, timeMeasure_Ioc,
        ENNReal.toReal_ofReal', ← NNReal.coe_sub_def, smul_eq_mul]
      ring
  have hf : HasC12On (fun p : ℝ × (Unit → ℝ) ↦ w * Real.exp (p.2 ())) (fun _ ↦ 0)
      (fun _ p ↦ w * Real.exp (p.2 ())) (fun _ _ p ↦ w * Real.exp (p.2 ())) univ :=
    HasC12On.of_scalar (f := fun _ z ↦ w * Real.exp z) (f_t := fun _ _ ↦ 0)
      (f_x := fun _ z ↦ w * Real.exp z) (f_xx := fun _ z ↦ w * Real.exp z) (U := univ)
      (fun p _ ↦ hasDerivAt_const _ _) (fun p _ ↦ (Real.hasDerivAt_exp _).const_mul w)
      (fun p _ ↦ (Real.hasDerivAt_exp _).const_mul w) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)
  refine ⟨hXp.const_mul π, hXa, hXc, fun t ht ω ↦ ?_,
    ae_of_all _ fun ω t _ ↦ (fractionWealth_pos hw π t ω).le, ?_⟩
  · simp [fractionWealth, tsub_eq_zero_of_le ht, min_eq_left ht]
  · have hI := ito_formula_predictable (IsBrownianFamily.singleton hB) (fun _ ↦ hBc) isOpen_univ hf
      (fun _ ↦ measurable_const) (fun _ ↦ MeasurableSet.const _) (fun _ ↦ le_rfl) hLI
      (g := fun _ _ s ω ↦
        (Ioi t₀).indicator (fun s ↦ σ * (π * fractionWealth r m σ t₀ w B π s ω)) s)
      (fun _ _ ↦ hg) (ae_of_all _ fun ω ↦ ae_of_all _ fun s _ _ _ _ ↦ by
        by_cases hs : s ∈ Ioi t₀
        · simp only [indicator_of_mem hs, hX, hβ]
          ring
        · simp only [indicator_of_notMem hs, mul_zero])
    filter_upwards [hI, localItoMod_indicator_Ioi hB hBc ((hXp.const_mul π).const_mul σ) t₀ hg,
      localItoMod_const_mul hB hBc σ (hXp.const_mul π) ((hXp.const_mul π).const_mul σ)]
      with ω e1 e2 e3 t ht₀ ht
    have h2 := e1 t ht fun _ _ ↦ mem_univ _
    have h3 : ∫ s in Ioc 0 t, itoDriftND (J := Unit) (fun _ : ℝ × (Unit → ℝ) ↦ (0 : ℝ))
          (fun _ p ↦ w * Real.exp (p.2 ())) (fun _ _ p ↦ w * Real.exp (p.2 ()))
          ((s : ℝ), fun _ ↦ L s ω) (fun _ ↦ (Ioi t₀).indicator (fun _ ↦ α) s)
          (fun _ _ ↦ (Ioi t₀).indicator (fun _ ↦ β * 1) s) ∂timeMeasure
        = ∫ s in Ioc t₀ t, (r * fractionWealth r m σ t₀ w B π s ω
            + π * fractionWealth r m σ t₀ w B π s ω * (m - r)) ∂timeMeasure := by
      rw [← hIoc, ← setIntegral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      by_cases hs : s ∈ Ioi t₀
      · simp only [itoDriftND, Finset.univ_unique, Finset.sum_singleton, indicator_of_mem hs, hX,
          hα]
        ring
      · simp only [itoDriftND, Finset.univ_unique, Finset.sum_singleton, indicator_of_notMem hs]
        ring
    rw [h3, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton] at h2
    change fractionWealth r m σ t₀ w B π t ω = w * Real.exp 0 + _ + localItoMod hB hg t ω at h2
    rw [h2, e2 t ht, e3 t ht, e3 _ ((min_le_left _ _).trans ht), min_eq_right ht₀, Real.exp_zero]
    ring

/-! ### The expected utility of a constant fraction -/

omit [IsProbabilityMeasure μ] in
/-- The power of the lognormal terminal wealth has a known mean. -/
private theorem integral_crraUtility_fractionWealth (hB : IsPreBrownianReal B μ) (hw : 0 < w)
    (ht₀ : t₀ ≤ T) (π : ℝ) :
    Integrable (fun ω ↦ crraUtility γ (fractionWealth r m σ t₀ w B π T ω)) μ ∧
      ∫ ω, crraUtility γ (fractionWealth r m σ t₀ w B π T ω) ∂μ
        = crraUtility γ (w * Real.exp (growthRate r m σ γ π * (T - t₀))) := by
  have hN := hasLaw_increment hB ht₀
  set c := w ^ (1 - γ) / (1 - γ)
    * Real.exp ((1 - γ) * (r + π * (m - r) - (π * σ) ^ 2 / 2) * (T - t₀)) with hc
  have h1 (ω : Ω) : crraUtility γ (fractionWealth r m σ t₀ w B π T ω)
      = c * Real.exp ((1 - γ) * (π * σ) * (B T ω - B t₀ ω)) := by
    rw [crraUtility, fractionWealth, Real.mul_rpow hw.le (Real.exp_pos _).le, ← Real.exp_mul,
      min_eq_right ht₀, NNReal.coe_sub ht₀, hc, mul_assoc (w ^ (1 - γ) / (1 - γ)), ← Real.exp_add]
    ring_nf
  simp only [h1]
  have h2 := hN.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := T - t₀)
    ((1 - γ) * (π * σ)))
  refine ⟨h2.const_mul c, ?_⟩
  have h3 := (hN.integral_comp (f := fun x ↦ Real.exp ((1 - γ) * (π * σ) * x)) (by fun_prop)).trans
    (integral_exp_mul_gaussianReal_zero _ _)
  rw [integral_const_mul]
  refine (congrArg (c * ·) h3).trans ?_
  rw [crraUtility, Real.mul_rpow hw.le (Real.exp_pos _).le, ← Real.exp_mul, NNReal.coe_sub ht₀, hc,
    mul_assoc (w ^ (1 - γ) / (1 - γ)), ← Real.exp_add, growthRate]
  ring_nf

private theorem integral_log_fractionWealth (hB : IsPreBrownianReal B μ) (hw : 0 < w)
    (ht₀ : t₀ ≤ T) (π : ℝ) :
    Integrable (fun ω ↦ Real.log (fractionWealth r m σ t₀ w B π T ω)) μ ∧
      ∫ ω, Real.log (fractionWealth r m σ t₀ w B π T ω) ∂μ
        = Real.log (w * Real.exp (growthRate r m σ 1 π * (T - t₀))) := by
  have hN := hasLaw_increment hB ht₀
  have h1 (ω : Ω) : Real.log (fractionWealth r m σ t₀ w B π T ω)
      = Real.log (w * Real.exp (growthRate r m σ 1 π * (T - t₀)))
        + π * σ * (B T ω - B t₀ ω) := by
    rw [fractionWealth, Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp, min_eq_right ht₀,
      NNReal.coe_sub ht₀, growthRate]
    ring
  have h2 : Integrable (fun ω ↦ π * σ * (B T ω - B t₀ ω)) μ :=
    (hN.integrable_fun_comp (f := id) ((memLp_id_gaussianReal 1).integrable le_rfl)).const_mul _
  simp only [h1]
  refine ⟨(integrable_const _).add h2, ?_⟩
  rw [integral_add (integrable_const _) h2, integral_const_mul, hN.integral_eq,
    integral_id_gaussianReal, integral_const]
  simp

/-- **The expected utility of a constant fraction** is the utility of the sure wealth
`w exp (growthRate π (T - t₀))`, which is therefore the certainty equivalent. The utility is any
function with the marginal utility `z ^ (-γ)`, so up to a constant `crraUtility γ` or, for `γ = 1`,
the logarithm. The coefficient `γ` may have either sign here. -/
theorem integral_utility_fractionWealth (hU : ∀ z > 0, HasDerivAt U (z ^ (-γ)) z)
    (hB : IsPreBrownianReal B μ) (hw : 0 < w) (ht₀ : t₀ ≤ T) (π : ℝ) :
    Integrable (fun ω ↦ U (fractionWealth r m σ t₀ w B π T ω)) μ ∧
      ∫ ω, U (fractionWealth r m σ t₀ w B π T ω) ∂μ
        = U (w * Real.exp (growthRate r m σ γ π * (T - t₀))) := by
  have key {u : ℝ → ℝ} (hu : ∀ z > 0, HasDerivAt u (z ^ (-γ)) z)
      (h : Integrable (fun ω ↦ u (fractionWealth r m σ t₀ w B π T ω)) μ ∧
        ∫ ω, u (fractionWealth r m σ t₀ w B π T ω) ∂μ
          = u (w * Real.exp (growthRate r m σ γ π * (T - t₀)))) :
      Integrable (fun ω ↦ U (fractionWealth r m σ t₀ w B π T ω)) μ ∧
        ∫ ω, U (fractionWealth r m σ t₀ w B π T ω) ∂μ
          = U (w * Real.exp (growthRate r m σ γ π * (T - t₀))) := by
    obtain ⟨c, hc⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi
      (fun z hz ↦ (hU z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hu z hz).differentiableAt.differentiableWithinAt)
      fun z hz ↦ (hU z hz).deriv.trans (hu z hz).deriv.symm
    have h1 (ω : Ω) := hc (fractionWealth_pos (r := r) (m := m) (σ := σ) (t₀ := t₀) (B := B)
      hw π T ω)
    simp only at h1
    simp only [h1]
    refine ⟨h.1.add (integrable_const c), ?_⟩
    rw [integral_add h.1 (integrable_const c), h.2, integral_const, probReal_univ, one_smul]
    exact (hc (mul_pos hw (Real.exp_pos _))).symm
  rcases eq_or_ne γ 1 with rfl | hγ
  · exact key (fun z hz ↦ by rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hz.ne')
      (integral_log_fractionWealth hB hw ht₀ π)
  · exact key (fun z hz ↦ hasDerivAt_crraUtility hγ hz.ne')
      (integral_crraUtility_fractionWealth hB hw ht₀ π)

/-- **The best constant fraction** (Merton's fraction, static form). For a risk-averse investor,
`γ > 0`, the expected utility of the terminal wealth over all constant fractions is greatest at
`π = (m - r) / (γ σ²)` and at no other fraction. -/
theorem isMaxOn_integral_utility_fractionWealth_iff (hU : ∀ z > 0, HasDerivAt U (z ^ (-γ)) z)
    (hB : IsPreBrownianReal B μ) (hγ : 0 < γ) (hσ : σ ≠ 0) (hw : 0 < w) (ht₀ : t₀ < T) (π : ℝ) :
    IsMaxOn (fun π ↦ ∫ ω, U (fractionWealth r m σ t₀ w B π T ω) ∂μ) univ π
      ↔ π = mertonFraction r m σ γ := by
  have hpos (π : ℝ) : 0 < w * Real.exp (growthRate r m σ γ π * (T - t₀)) := by positivity
  have hT : (0 : ℝ) < T - t₀ := sub_pos.2 ht₀
  have hiff (π₁ π₂ : ℝ) : ∫ ω, U (fractionWealth r m σ t₀ w B π₁ T ω) ∂μ
      ≤ ∫ ω, U (fractionWealth r m σ t₀ w B π₂ T ω) ∂μ
        ↔ growthRate r m σ γ π₁ ≤ growthRate r m σ γ π₂ := by
    rw [(integral_utility_fractionWealth hU hB hw ht₀.le π₁).2,
      (integral_utility_fractionWealth hU hB hw ht₀.le π₂).2,
      (strictMonoOn_utility hU).le_iff_le (hpos π₁) (hpos π₂), mul_le_mul_iff_right₀ hw,
      Real.exp_le_exp, mul_le_mul_iff_left₀ hT]
  have hs : 0 < γ * σ ^ 2 / 2 := by positivity
  simp only [isMaxOn_iff, mem_univ, forall_true_left, hiff]
  refine ⟨fun h ↦ ?_, fun h π' ↦ ?_⟩
  · have h1 := h (mertonFraction r m σ γ)
    rw [growthRate_eq hγ.ne' hσ π] at h1
    have h2 : (π - mertonFraction r m σ γ) ^ 2 ≤ 0 := by
      by_contra! h3
      linarith [mul_pos hs h3]
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
  · rw [h, growthRate_eq hγ.ne' hσ π']
    linarith [mul_nonneg hs.le (sq_nonneg (π' - mertonFraction r m σ γ))]

/-! ### All strategies -/

/-- **Merton's investment problem.** Consider all predictable strategies of finite energy with a
wealth that is never negative, and a utility with the marginal utility `z ^ (-γ)`, `γ > 0`. The
greatest expected utility of the terminal wealth is the utility of `w exp (κ (T - t₀))`, where `κ`
is the growth rate of the Merton fraction, and the constant fraction `(m - r) / (γ σ²)` attains it.
A strategy that may end with nothing competes if `U 0` is at most the utility of every positive
wealth, as for `crraUtility γ` with `γ < 1`. If the utility tends to `-∞` at zero, the condition
says that the terminal wealth is positive almost surely. -/
theorem isGreatest_integral_utility (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hUm : Measurable U)
    (hU : ∀ z > 0, HasDerivAt U (z ^ (-γ)) z) (hγ : 0 < γ) (hσ : σ ≠ 0) (hw : 0 < w)
    (ht₀ : t₀ < T) :
    IsGreatest {v | ∃ φ X, IsWealth hB r m σ T t₀ w φ X ∧
        (∀ᵐ ω ∂μ, 0 < X T ω ∨ ∀ z > 0, U 0 ≤ U z) ∧ Integrable (fun ω ↦ U (X T ω)) μ ∧
        v = ∫ ω, U (X T ω) ∂μ}
      (U (w * Real.exp (growthRate r m σ γ (mertonFraction r m σ γ) * (T - t₀)))) := by
  have h := integral_utility_fractionWealth (r := r) (m := m) (σ := σ) hU hB.toIsPreBrownianReal hw
    ht₀.le (mertonFraction r m σ γ)
  refine ⟨⟨_, _, isWealth_fractionWealth hB hBc hw _,
    ae_of_all _ fun ω ↦ Or.inl (fractionWealth_pos hw _ T ω), h.1, h.2.symm⟩, ?_⟩
  rintro _ ⟨φ, X, hX, hXT, hi, rfl⟩
  exact hX.integral_utility_le hU hUm hBc hγ hσ hw ht₀ hXT hi

/-- **Every optimal strategy holds the Merton fraction**: if a strategy attains the greatest
expected utility, then on almost every path the amount in the stock is `(m - r) / (γ σ²)` times the
wealth at almost every time. -/
theorem IsWealth.ae_eq_mertonFraction_mul {hB : IsFilteredPreBrownian B ℱ μ}
    (h : IsWealth hB r m σ T t₀ w φ X)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hUm : Measurable U)
    (hU : ∀ z > 0, HasDerivAt U (z ^ (-γ)) z) (hγ : 0 < γ) (hσ : σ ≠ 0) (hw : 0 < w)
    (ht₀ : t₀ < T) (hXT : ∀ᵐ ω ∂μ, 0 < X T ω ∨ ∀ z > 0, U 0 ≤ U z)
    (hi : Integrable (fun ω ↦ U (X T ω)) μ)
    (heq : ∫ ω, U (X T ω) ∂μ
      = U (w * Real.exp (growthRate r m σ γ (mertonFraction r m σ γ) * (T - t₀)))) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc t₀ T), φ s ω = mertonFraction r m σ γ * X s ω := by
  set κ := growthRate r m σ γ (mertonFraction r m σ γ)
  set q := mertonFraction r m σ γ
  have hXm : Measurable fun p : Ω × ℝ≥0 ↦ X p.2 p.1 :=
    ((StronglyAdapted.isStronglyPredictable_of_leftContinuous h.adapted
      fun ω _ ↦ (h.continuous ω).continuousWithinAt).measurable.mono
        ℱ.predictable_le_prod le_rfl).comp measurable_swap
  have hφm : Measurable fun p : Ω × ℝ≥0 ↦ φ p.2 p.1 :=
    (h.amount.predictable.measurable.mono ℱ.predictable_le_prod le_rfl).comp measurable_swap
  have hAm (ε : ℝ) : Measurable fun p : Ω × ℝ≥0 ↦ addBank r ε t₀ X p.2 p.1 :=
    hXm.add (by fun_prop)
  -- the weight of the squared deviation in the shortfall, for the additional amount `1`
  set c : Ω × ℝ≥0 → ℝ := fun p ↦ γ * σ ^ 2 / 2 * Real.exp (κ * (T - p.2))
    * (addBank r 1 t₀ X p.2 p.1 * Real.exp (κ * (T - p.2))) ^ (-γ) / addBank r 1 t₀ X p.2 p.1
    with hc
  have hcm : Measurable c := by
    have := hAm 1
    fun_prop
  set f : ℕ → Ω × ℝ≥0 → ℝ≥0∞ := fun n p ↦ ENNReal.ofReal
    (c p * (φ p.2 p.1 - q * addBank r (1 / ((n : ℝ) + 1)) t₀ X p.2 p.1) ^ 2) with hf
  have hfm (n : ℕ) : Measurable (f n) :=
    (hcm.mul ((hφm.sub ((hAm _).const_mul q)).pow_const 2)).ennreal_ofReal
  set ν := μ.prod (timeMeasure.restrict (Ioc t₀ T))
  have hbound (n : ℕ) : ∫⁻ p, f n p ∂ν ≤ ENNReal.ofReal
      (value U κ T t₀ (w + 1 / ((n : ℝ) + 1)) - ∫ ω, U (X T ω) ∂μ) := by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    refine le_trans ?_ ((h.verification hU hUm hBc hγ hσ hw ht₀ hXT hε).2 hi).2
    rw [lintegral_prod _ (hfm n).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [h.nonneg] with ω h0
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have e0 : 0 < addBank r (1 / ((n : ℝ) + 1)) t₀ X s ω :=
      add_pos_of_nonneg_of_pos (h0 s hs.2) (by positivity)
    have e1 : addBank r (1 / ((n : ℝ) + 1)) t₀ X s ω ≤ addBank r 1 t₀ X s ω := by
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) _
      exact (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    have e2 : (addBank r 1 t₀ X s ω * Real.exp (κ * (T - s))) ^ (-γ)
        ≤ (addBank r (1 / ((n : ℝ) + 1)) t₀ X s ω * Real.exp (κ * (T - s))) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le) (neg_nonpos.2 hγ.le)
    have e3 := Real.rpow_nonneg (mul_pos e0 (Real.exp_pos (κ * (T - s)))).le (-γ)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left e2 (by positivity)) e0 e1
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (value U κ T t₀ (w + 1 / ((n : ℝ) + 1)) - ∫ ω, U (X T ω) ∂μ)) atTop (𝓝 0) := by
    have h1 := ((tendsto_value_add (t₀ := t₀) (T := T) hU κ hw).sub_const (∫ ω, U (X T ω) ∂μ))
    rw [heq, value, sub_self] at h1
    simpa [heq] using ENNReal.tendsto_ofReal h1
  have hzero : ∫⁻ p, liminf (fun n ↦ f n p) atTop ∂ν = 0 := by
    refine le_antisymm ((lintegral_liminf_le hfm).trans ?_) zero_le
    exact (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hlim.liminf_eq
  have hae := (lintegral_eq_zero_iff (Measurable.liminf hfm)).1 hzero
  filter_upwards [Measure.ae_ae_of_ae_prod hae, h.nonneg] with ω hω h0
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with s hs hsT
  have e0 : 0 < addBank r 1 t₀ X s ω := add_pos_of_nonneg_of_pos (h0 s hsT.2) (by positivity)
  have hc0 : 0 < c (ω, s) := by
    have := Real.rpow_pos_of_pos (mul_pos e0 (Real.exp_pos (κ * (T - s)))) (-γ)
    simp only [hc]
    positivity
  have h1 : Tendsto (fun n : ℕ ↦ addBank r (1 / ((n : ℝ) + 1)) t₀ X s ω) atTop (𝓝 (X s ω)) := by
    simpa [addBank] using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
      (Real.exp (r * (s - t₀ : ℝ≥0)))).const_add (X s ω)
  have h2 : Tendsto (fun n ↦ f n (ω, s)) atTop
      (𝓝 (ENNReal.ofReal (c (ω, s) * (φ s ω - q * X s ω) ^ 2))) :=
    ENNReal.tendsto_ofReal ((((h1.const_mul q).const_sub (φ s ω)).pow 2).const_mul _)
  rw [h2.liminf_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hs
  have h3 : (φ s ω - q * X s ω) ^ 2 ≤ 0 := by
    by_contra! h4
    exact absurd (mul_pos hc0 h4) (not_lt.2 hs)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

/-! ### Self-financing portfolios -/

/-- **Every self-financing portfolio with a nonnegative value is a strategy.** Let the stock have
the price `dS = m S dt + σ S dB`, `σ ≠ 0`, and the bank account `dN = r N dt`. If `Δ` shares and `ψ`
units of the account are self-financing, with a value that starts at `w` and is never negative, then
the value is the wealth of the strategy that holds the amount `Δ S` in the stock, up to a null set.
So the bounds of this file hold for it. The filtration has to know the null sets at time zero,
because the paths of a strategy are continuous without exception. -/
theorem exists_isWealth_of_isSelfFinancingPortfolio (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hσ : σ ≠ 0)
    {S N Δ ψ : ℝ≥0 → Ω → ℝ}
    (hS : HasItoDifferential (.singleton hB) T S (fun s ω ↦ m * S s ω) fun _ s ω ↦ σ * S s ω)
    (hN : HasItoDifferential (.singleton hB) T N (fun s ω ↦ r * N s ω) fun _ _ _ ↦ 0)
    (h : IsSelfFinancingPortfolio (.singleton hB) T ![S, N] ![Δ, ψ])
    (hw : ∀ᵐ ω ∂μ, Δ 0 ω * S 0 ω + ψ 0 ω * N 0 ω = w)
    (hV : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 ≤ Δ t ω * S t ω + ψ t ω * N t ω) :
    ∃ φ X, IsWealth hB r m σ T 0 w φ X ∧
      (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 T), φ s ω = Δ s ω * S s ω) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Δ t ω * S t ω + ψ t ω * N t ω := by
  have hI := ((isSelfFinancingPortfolio_iff (fun _ ↦ hBc)
    (b := ![fun s ω ↦ m * S s ω, fun s ω ↦ r * N s ω])
    (σ := ![fun _ s ω ↦ σ * S s ω, fun _ _ _ ↦ 0]) fun i ↦ by fin_cases i; exacts [hS, hN]).1 h).2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hI
  obtain ⟨Z, hZa, hZc, hZe⟩ := hI.exists_version (fun _ ↦ hBc) h0
  obtain ⟨x, a, η, hη, -, -, -, hae, hηe, he⟩ := hI
  have hφ : PathwiseSquareIntegrable ℱ T fun s ω ↦ σ⁻¹ * η () s ω := (hη ()).const_mul σ⁻¹
  have hXe : ∀ᵐ ω ∂μ, ∀ t ≤ T, Z t ω + (w - Z 0 ω) = Δ t ω * S t ω + ψ t ω * N t ω := by
    filter_upwards [hZe, hw] with ω h1 h2 t ht
    rw [h1 t ht, h1 0 zero_le, h2, sub_self, add_zero]
  refine ⟨_, fun t ω ↦ Z t ω + (w - Z 0 ω), ⟨hφ, fun t ↦ (hZa t).add
    (stronglyMeasurable_const.sub ((hZa 0).mono (ℱ.mono zero_le))),
    fun ω ↦ (hZc ω).add continuous_const, fun t ht ω ↦ by rw [le_antisymm ht zero_le]; ring,
    ?_, ?_⟩, ?_, hXe⟩
  · filter_upwards [hXe, hV] with ω h1 h2 t ht using (h1 t ht).symm ▸ h2 t ht
  · filter_upwards [hXe, he, hw, hae, hηe (), localItoMod_zero_ae hB hBc (hη ()),
      localItoMod_const_mul hB hBc σ⁻¹ (hη ()) hφ] with ω h1 h2 h3 h4 h5 h6 h7 t _ ht
    have hx := h2 0 zero_le
    have ht' := h2 t ht
    simp only [Finset.univ_unique, Finset.sum_singleton] at hx ht'
    change _ = x ω + _ + localItoMod hB (hη ()) _ ω at hx ht'
    rw [h3, h6, driftPath, Ioc_self, setIntegral_empty] at hx
    rw [h1 t ht, ht', h7 t ht, h7 0 zero_le, h6, driftPath, setIntegral_congr_ae (g := fun s ↦
      r * (Z s ω + (w - Z 0 ω)) + σ⁻¹ * η () s ω * (m - r)) measurableSet_Ioc ?_, hx]
    · simp only [Pi.zero_apply, add_zero, mul_zero, sub_zero, mul_inv_cancel_left₀ hσ]
    · have h8 := (ae_restrict_iff' measurableSet_Ioc).1 h4
      filter_upwards [h8, (ae_restrict_iff' measurableSet_Ioc).1 h5] with s h9 h10 hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht⟩
      rw [h9 hs', h10 hs', h1 s hs'.2]
      field_simp
      ring
  · filter_upwards [hηe ()] with ω h1
    filter_upwards [h1] with s h2
    rw [h2]
    field_simp

/-! ### Power and logarithmic utility -/

/-- The power utility is measurable. -/
theorem measurable_crraUtility (γ : ℝ) : Measurable (crraUtility γ) := by
  unfold crraUtility
  fun_prop

/-- **Merton's theorem for power utility**, `γ > 0` and `γ ≠ 1`: over all strategies the greatest
expected utility of the terminal wealth is the utility of the wealth that grows at the rate
`r + (m - r)² / (2 γ σ²)`. For `γ > 1` the terminal wealth has to be positive, since the utility of
nothing is then `-∞`. -/
theorem isGreatest_integral_crraUtility (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hγ : 0 < γ) (hγ1 : γ ≠ 1) (hσ : σ ≠ 0) (hw : 0 < w)
    (ht₀ : t₀ < T) :
    IsGreatest {v | ∃ φ X, IsWealth hB r m σ T t₀ w φ X ∧ (1 < γ → ∀ᵐ ω ∂μ, 0 < X T ω) ∧
        Integrable (fun ω ↦ crraUtility γ (X T ω)) μ ∧ v = ∫ ω, crraUtility γ (X T ω) ∂μ}
      (crraUtility γ (w * Real.exp ((r + (m - r) ^ 2 / (2 * γ * σ ^ 2)) * (T - t₀)))) := by
  have h := isGreatest_integral_utility (r := r) (m := m) hB hBc (measurable_crraUtility γ)
    (fun z hz ↦ hasDerivAt_crraUtility hγ1 hz.ne') hγ hσ hw ht₀
  rw [growthRate_mertonFraction hγ.ne' hσ] at h
  refine ⟨?_, fun v ⟨φ, X, hX, hXT, hi⟩ ↦ h.2 ⟨φ, X, hX, ?_, hi⟩⟩
  · obtain ⟨hv1, hv2⟩ := integral_utility_fractionWealth (r := r) (m := m) (σ := σ)
      (fun z hz ↦ hasDerivAt_crraUtility hγ1 hz.ne') hB.toIsPreBrownianReal hw ht₀.le
      (mertonFraction r m σ γ)
    refine ⟨_, _, isWealth_fractionWealth hB hBc hw (mertonFraction r m σ γ),
      fun _ ↦ ae_of_all _ fun ω ↦ fractionWealth_pos hw _ T ω, hv1, ?_⟩
    rw [hv2, growthRate_mertonFraction hγ.ne' hσ]
  · rcases hγ1.lt_or_gt with h1 | h1
    · refine ae_of_all _ fun ω ↦ Or.inr fun z hz ↦ ?_
      have h2 : 0 < 1 - γ := sub_pos.2 h1
      rw [crraUtility, crraUtility, Real.zero_rpow h2.ne', zero_div]
      positivity
    · exact (hXT h1).mono fun ω hω ↦ Or.inl hω

/-- **Power utility with `0 < γ < 1` by the verification theorem alone.** The value function is
bounded below here, so that `ControlProblem.IsSupersolution.isGreatest` applies to all admissible
controls of the investment problem, with no additional amount in the bank account: the value
function is the greatest expected reward over the strategies whose wealth stays positive, and the
Merton fraction of the wealth is an optimal control. The stochastic integral along it is a
martingale because the powers of a lognormal wealth have finite means. -/
theorem isGreatest_integral_reward_crraUtility (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hγ : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 0) (hw : 0 < w)
    (ht₀ : t₀ < T) :
    let P := investmentProblem r m σ (measurable_crraUtility γ) T
    IsGreatest {v | ∃ φ Y, P.IsControlled (.singleton hB) t₀ (fun _ ↦ w) φ Y ∧
        Integrable (P.reward t₀ φ Y) μ ∧ v = ∫ ω, P.reward t₀ φ Y ω ∂μ}
      (value (crraUtility γ) (growthRate r m σ γ (mertonFraction r m σ γ)) T t₀ w) := by
  intro P
  have hm := measurable_crraUtility γ
  set q := mertonFraction r m σ γ
  set κ := growthRate r m σ γ q
  set X := fractionWealth r m σ t₀ w B q
  have hpos (t : ℝ≥0) (ω : Ω) : 0 < X t ω := fractionWealth_pos hw q t ω
  have hg : 0 < 1 - γ := sub_pos.2 hγ1
  have hW : IsWealth hB r m σ T t₀ w (fun t ω ↦ q * X t ω) X := isWealth_fractionWealth hB hBc hw q
  have hX0 : addBank r 0 t₀ X = X := by ext; simp [addBank]
  have hXp : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < addBank r 0 t₀ X t ω := ae_of_all _ fun ω t _ ↦ by
    rw [hX0]; exact hpos t ω
  have hT := hW.ae_exit_eq hm hXp
  have hc := hW.isControlled hBc hm hXp
  rw [hX0] at hT hc
  rw [add_zero] at hc
  have hV := isSupersolution_value (r := r) (m := m) hm
    (fun z hz ↦ hasDerivAt_crraUtility hγ1.ne hz.ne') hγ hσ T
  refine hV.isGreatest (fun _ ↦ hBc) ht₀ (x := fun _ ↦ w) hw (fun u Y h ↦ ⟨h, ?_⟩) hc ?_ ?_ ?_
  · refine h.isLowerBounded (c := 0) (fun t _ y hy ↦ ?_) fun _ _ _ ↦ neg_zero.le
    have : 0 < y () := hy
    rw [neg_zero, value, crraUtility]
    positivity
  · refine ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
    exact (gap_investmentProblem hm hγ.ne' hσ T s (x := fun _ ↦ X s ω) (hpos s ω) _).trans
      (by simp [q])
  · filter_upwards [hT] with ω hω
    rw [hω, value, sub_self, mul_zero, Real.exp_zero, mul_one]
    rfl
  · -- the square of the integrand is a multiple of the power utility with the coefficient `2 γ - 1`
    intro _ _
    let g (s : ℝ≥0) : ℝ := (σ * q) ^ 2 * (2 * (1 - γ)) * Real.exp (κ * (T - s)) ^ (2 * (1 - γ))
    have hsq (s : ℝ≥0) (ω : Ω) : (derivValue γ κ T s (X s ω) * (σ * (q * X s ω))) ^ 2
        = g s * crraUtility (2 * γ - 1) (X s ω) := by
      have h1 := hpos s ω
      have h2 := Real.exp_pos (κ * (T - s))
      have h3 : (X s ω * Real.exp (κ * (T - s))) ^ (-γ) * (X s ω * Real.exp (κ * (T - s)))
          = (X s ω * Real.exp (κ * (T - s))) ^ (1 - γ) := by
        rw [← Real.rpow_add_one (mul_pos h1 h2).ne', neg_add_eq_sub]
      calc _ = (σ * q) ^ 2 * ((X s ω * Real.exp (κ * (T - s))) ^ (-γ)
            * (X s ω * Real.exp (κ * (T - s)))) ^ 2 := by rw [derivValue]; ring
        _ = _ := by
          rw [h3, ← Real.rpow_mul_natCast (mul_pos h1 h2).le, Real.mul_rpow h1.le h2.le,
            crraUtility, show 1 - (2 * γ - 1) = 2 * (1 - γ) by ring, Nat.cast_ofNat,
            mul_comm (1 - γ)]
          simp only [g]
          field_simp
    have hgc : Continuous g := by
      refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun s ↦ Or.inl ?_)
      exact (Real.exp_pos _).ne'
    have hXm : Measurable fun p : Ω × ℝ≥0 ↦ X p.2 p.1 :=
      ((StronglyAdapted.isStronglyPredictable_of_leftContinuous hW.adapted
        fun ω _ ↦ (hW.continuous ω).continuousWithinAt).measurable.mono
          ℱ.predictable_le_prod le_rfl).comp measurable_swap
    have hE {s : ℝ≥0} (hs : s ∈ Ioc t₀ T) : ∫⁻ ω, ENNReal.ofReal
        (g s * crraUtility (2 * γ - 1) (X s ω)) ∂μ = ENNReal.ofReal (g s * crraUtility (2 * γ - 1)
          (w * Real.exp (growthRate r m σ (2 * γ - 1) q * (s - t₀)))) := by
      obtain ⟨h1, h2⟩ := integral_crraUtility_fractionWealth (r := r) (m := m) (σ := σ)
        (γ := 2 * γ - 1) hB.toIsPreBrownianReal hw hs.1.le q
      rw [← h2, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (h1.const_mul _)]
      exact ae_of_all _ fun ω ↦ (sq_nonneg _).trans_eq (hsq s ω)
    calc _ = ∫⁻ ω, ∫⁻ s in Ioc t₀ T, ENNReal.ofReal (g s * crraUtility (2 * γ - 1) (X s ω))
          ∂timeMeasure ∂μ := by
          refine lintegral_congr_ae (hT.mono fun ω hω ↦ ?_)
          simp only [hω, ← hsq]
          rfl
      _ = ∫⁻ s in Ioc t₀ T, ENNReal.ofReal (g s * crraUtility (2 * γ - 1)
          (w * Real.exp (growthRate r m σ (2 * γ - 1) q * (s - t₀)))) ∂timeMeasure := by
          rw [lintegral_lintegral_swap]
          · exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hE hs
          · exact ((hgc.measurable.comp measurable_snd).mul
              ((measurable_crraUtility _).comp hXm)).ennreal_ofReal.aemeasurable
      _ < ∞ := by
          refine Integrable.lintegral_lt_top (Continuous.integrableOn_Ioc ?_)
          refine hgc.mul ((Continuous.rpow_const (by fun_prop) fun s ↦ Or.inl ?_).div_const _)
          exact (mul_pos hw (Real.exp_pos _)).ne'

/-- **Merton's theorem for logarithmic utility**: over all strategies with a positive terminal
wealth the greatest expected logarithm is `log w + (r + (m - r)² / (2 σ²)) (T - t₀)`. -/
theorem isGreatest_integral_log (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hσ : σ ≠ 0) (hw : 0 < w) (ht₀ : t₀ < T) :
    IsGreatest {v | ∃ φ X, IsWealth hB r m σ T t₀ w φ X ∧ (∀ᵐ ω ∂μ, 0 < X T ω) ∧
        Integrable (fun ω ↦ Real.log (X T ω)) μ ∧ v = ∫ ω, Real.log (X T ω) ∂μ}
      (Real.log w + (r + (m - r) ^ 2 / (2 * σ ^ 2)) * (T - t₀)) := by
  have hU : ∀ z > 0, HasDerivAt Real.log (z ^ (-(1 : ℝ))) z := fun z hz ↦ by
    rw [Real.rpow_neg_one]
    exact Real.hasDerivAt_log hz.ne'
  have hv : Real.log (w * Real.exp (growthRate r m σ 1 (mertonFraction r m σ 1) * (T - t₀)))
      = Real.log w + (r + (m - r) ^ 2 / (2 * σ ^ 2)) * (T - t₀) := by
    rw [growthRate_mertonFraction one_ne_zero hσ, Real.log_mul hw.ne' (Real.exp_pos _).ne',
      Real.log_exp, mul_one]
  have h := isGreatest_integral_utility (r := r) (m := m) hB hBc Real.measurable_log hU one_pos hσ
    hw ht₀
  rw [hv] at h
  refine ⟨?_, fun v ⟨φ, X, hX, hXT, hi⟩ ↦ h.2 ⟨φ, X, hX, hXT.mono fun ω hω ↦ Or.inl hω, hi⟩⟩
  obtain ⟨hv1, hv2⟩ := integral_utility_fractionWealth (r := r) (m := m) (σ := σ) hU
    hB.toIsPreBrownianReal hw ht₀.le (mertonFraction r m σ 1)
  exact ⟨_, _, isWealth_fractionWealth hB hBc hw (mertonFraction r m σ 1),
    ae_of_all _ fun ω ↦ fractionWealth_pos hw _ T ω, hv1, (hv2.trans hv).symm⟩

end MathFinLib.MertonPortfolio
