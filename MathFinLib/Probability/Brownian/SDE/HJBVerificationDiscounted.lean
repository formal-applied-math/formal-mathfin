/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.HJBVerificationInfinite

/-!
# The verification theorem for discounted rewards

The rewards of a control problem on an infinite horizon are discounted at the rate `δ`. Then the
value is `exp (-δ t) v(x)`, and the Hamilton–Jacobi–Bellman equation is the stationary equation

`δ v = sup_a (b·∇v + ½ tr(σσᵀ ∇²v) + f)`.

The theorems of `HJBVerificationInfinite` become statements about `v`. The transversality condition
is on the parts of `exp (-δ t) v(X_t)`. It holds along every admissible path if `v` is bounded and
`δ > 0`, and its half for the upper bound is empty if `v ≥ 0`. For an unbounded `v` it follows from
moment bounds on the state: a majorant `φ` of `|v|` whose mean along the path grows at a rate below
`δ`, and which is bounded up to each time by an integrable variable. In general it cannot be dropped: if the state is `exp (-t)`, nothing
is ever earned and `δ = 1`, then `v (y) = -1 / y` solves the equation on `y > 0`, and `v 1 = -1` is
less than the reward `0`. The discount rate `δ` may have any sign.

## Main definitions

* `ControlProblem.discount`: the problem with discounted rewards.
* `ControlProblem.IsStationarySupersolution`: a classical supersolution of the stationary equation.

## Main results

* `ControlProblem.IsPerpetualControl.expectedReward_discount_eq`: the value of a given control,
  optimal or not, with the lower bound
  `ControlProblem.IsPerpetualControl.le_expectedReward_discount`.
* `ControlProblem.IsStationarySupersolution.isGreatest`: the verification theorem.
* `ControlProblem.IsStationarySupersolution.expectedReward_le`,
  `ControlProblem.IsStationarySupersolution.le_expectedReward`: the two bounds.
* `ControlProblem.IsStationarySupersolution.hamiltonian_ae_eq`: an optimal control attains the
  maximum in the equation.
* `ControlProblem.IsPerpetualControl.isTransversal_discount_of_moment`: the transversality
  condition for an unbounded value, from moment bounds.
* `ControlProblem.IsStationarySupersolution.expectedReward_le_of_nonneg`: a value `v ≥ 0` bounds
  every control.
* `ControlProblem.IsStationarySupersolution.isGreatest_of_bounded`: the verification theorem for a
  bounded value, over all controls.

## References

* [H. Pham, *Continuous-time Stochastic Control and Optimization with Financial
  Applications*][Pham2009], Chapter 3

## Tags

stochastic control, Hamilton–Jacobi–Bellman equation, verification theorem, infinite horizon,
discounted reward, stationary equation, transversality condition, MSC 49L20, MSC 60H30, JEL C61
-/

@[expose] public section

noncomputable section
namespace MathFinLib.StochasticControl

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

namespace ControlProblem

variable {ι J A : Type*} [MeasurableSpace A]

/-- The same problem with all rewards discounted at the rate `δ`: the running reward and the payoff
at the time `t` are multiplied by `exp (-δ t)`. -/
def discount (P : ControlProblem ι J A) (δ : ℝ) : ControlProblem ι J A :=
  { P with
    running := fun t x a ↦ Real.exp (-(δ * t)) * P.running t x a
    payoff := fun t x ↦ Real.exp (-(δ * t)) * P.payoff t x
    measurable_running := by have := P.measurable_running; fun_prop
    measurable_payoff := by have := P.measurable_payoff; fun_prop }

variable [Fintype ι] [Fintype J] [DecidableEq ι]

/-- `v` is a classical supersolution of the stationary equation `δ v = sup_a (L^a v + f)` of a
problem with the discount rate `δ`: it is of class `C²` in the domain and continuous on `states`, in
the domain the Hamiltonian of every control is at most `δ v`, and `v` is at least the payoff outside
of the domain. -/
structure IsStationarySupersolution (P : ControlProblem ι J A) (δ : ℝ) (v : (ι → ℝ) → ℝ) :
    Prop where
  contDiffOn : ContDiffOn ℝ 2 v P.domain
  continuousOn : ContinuousOn v P.states
  hamiltonian_le : ∀ t, ∀ x ∈ P.domain, ∀ a,
    P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) t x a ≤ δ * v x
  payoff_le : ∀ t, ∀ x ∈ P.states, x ∉ P.domain → P.payoff t x ≤ v x

variable {P : ControlProblem ι J A} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {t₀ : ℝ≥0} {x : ι → ℝ}
  {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ μ} {δ : ℝ} {v : (ι → ℝ) → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- A control is admissible for the discounted problem if it is for the problem itself. -/
theorem IsPerpetualControl.discount (h : P.IsPerpetualControl hB t₀ x u X) (δ : ℝ) :
    (P.discount δ).IsPerpetualControl hB t₀ x u X := fun T ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h T
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
  filter_upwards [h7] with ω hω
  refine Integrable.bdd_mul (c := Real.exp (|δ| * T)) hω
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  have h9 : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 (hs.2.trans ((P.withHorizon T).exit_le X ω))
  calc -(δ * s) ≤ |δ| * s := by
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_abs δ) s.coe_nonneg
    _ ≤ |δ| * T := mul_le_mul_of_nonneg_left h9 (abs_nonneg δ)

private theorem gap_discount (P : ControlProblem ι J A) (δ : ℝ) (v : (ι → ℝ) → ℝ)
    (t : ℝ≥0) (y : ι → ℝ) (a : A) :
    (P.discount δ).gap (fun p ↦ -δ * (Real.exp (-(δ * p.1)) * v p.2))
      (fun i p ↦ Real.exp (-(δ * p.1)) * pd v i p.2)
      (fun i k p ↦ Real.exp (-(δ * p.1)) * pd2 v k i p.2) t y a
    = Real.exp (-(δ * t)) * (δ * v y
      - P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) t y a) := by
  simp only [gap, hamiltonian, ControlProblem.discount, mul_assoc, ← Finset.mul_sum]
  ring

/-- The discounted function is of class `C^{1,2}` where `v` is of class `C²`, and continuous where
`v` is continuous. -/
private theorem regular_discount {D S : Set (ι → ℝ)} (hD : IsOpen D) (hv : ContDiffOn ℝ 2 v D)
    (hvc : ContinuousOn v S) (δ : ℝ) :
    HasC12On (fun p : ℝ × (ι → ℝ) ↦ Real.exp (-(δ * p.1)) * v p.2)
        (fun p ↦ -δ * (Real.exp (-(δ * p.1)) * v p.2))
        (fun i p ↦ Real.exp (-(δ * p.1)) * pd v i p.2)
        (fun i k p ↦ Real.exp (-(δ * p.1)) * pd2 v k i p.2) (Prod.snd ⁻¹' D) ∧
      ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ Real.exp (-(δ * p.1)) * v p.2) (Ici 0 ×ˢ S) := by
  refine ⟨?_, (by fun_prop : Continuous fun p : ℝ × (ι → ℝ) ↦
    Real.exp (-(δ * p.1))).continuousOn.mul (hvc.comp continuousOn_snd fun _ h ↦ h.2)⟩
  have h1 (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-(δ * t))) (-δ * Real.exp (-(δ * t))) t :=
    ((hasDerivAt_id t).const_mul δ).neg.exp.congr_deriv (by simp only [id, Pi.neg_apply]; ring)
  simpa only [mul_zero, add_zero, mul_assoc] using
    (HasC12On.of_contDiffOn hD hv).mul_time h1 (by fun_prop)

/-- A supersolution `v` of the stationary equation gives the supersolution `exp (-δ t) v(x)` of the
discounted problem. -/
theorem IsStationarySupersolution.isPerpetualSupersolution (hv : P.IsStationarySupersolution δ v) :
    (P.discount δ).IsPerpetualSupersolution (fun p ↦ Real.exp (-(δ * p.1)) * v p.2)
      (fun p ↦ -δ * (Real.exp (-(δ * p.1)) * v p.2))
      (fun i p ↦ Real.exp (-(δ * p.1)) * pd v i p.2)
      (fun i k p ↦ Real.exp (-(δ * p.1)) * pd2 v k i p.2) (Prod.snd ⁻¹' P.domain) where
  isOpen := P.isOpen_domain.preimage continuous_snd
  mem _ _ hx := hx
  hasC12On := (regular_discount P.isOpen_domain hv.contDiffOn hv.continuousOn δ).1
  continuousOn := (regular_discount P.isOpen_domain hv.contDiffOn hv.continuousOn δ).2
  gap_nonneg t y hy a := by
    rw [gap_discount]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hv.hamiltonian_le t y hy a))
  payoff_le t y hy hyD := mul_le_mul_of_nonneg_left (hv.payoff_le t y hy hyD) (Real.exp_pos _).le

/-- **Verification theorem for a discounted problem, upper bound.** Let `v` be a supersolution of
the stationary equation `δ v = sup_a (L^a v + f)` in the domain that is at least the payoff outside,
and let the negative part of `exp (-δ t) v (X_t)` satisfy the transversality condition along the
path of an admissible control. Then its expected discounted reward is at most `v x`. -/
theorem IsStationarySupersolution.expectedReward_le (hv : P.IsStationarySupersolution δ v)
    (h : P.IsPerpetualControl hB 0 x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hx : x ∈ P.domain)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-(Real.exp (-(δ * p.1)) * v p.2)) 0) 0 X) :
    (P.discount δ).expectedReward μ 0 u X ≤ v x := by
  simpa using hv.isPerpetualSupersolution.expectedReward_le (h.discount δ) hBc hx ⟨hT.1, hT.2⟩

/-- Among the controls along whose path the negative part of `exp (-δ t) v (X_t)` satisfies the
transversality condition, the expected discounted reward `v x` is reached only by those that attain
the maximum in the stationary equation at almost all times. -/
theorem IsStationarySupersolution.hamiltonian_ae_eq (hv : P.IsStationarySupersolution δ v)
    (h : P.IsPerpetualControl hB 0 x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hx : x ∈ P.domain)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-(Real.exp (-(δ * p.1)) * v p.2)) 0) 0 X)
    (heq : (P.discount δ).expectedReward μ 0 u X = v x) :
    ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X),
      P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) p.1 (fun k ↦ X k p.1 p.2)
        (u p.1 p.2) = δ * v fun k ↦ X k p.1 p.2 := by
  filter_upwards [hv.isPerpetualSupersolution.gap_ae_eq_zero (h.discount δ) hBc hx ⟨hT.1, hT.2⟩
    (by simpa using heq)] with p hp
  rw [gap_discount, mul_eq_zero_iff_left (Real.exp_pos _).ne'] at hp
  exact (sub_eq_zero.1 hp).symm

/-- **Lower bound along one path, for a discounted problem.** Let `v` be of class `C²` in the domain
and continuous on `states`, let the Hamiltonian of a control be at least `δ v` at almost all times
along its path, let `v` be at most the payoff where the state leaves the domain, and let the
positive part of `exp (-δ t) v (X_t)` satisfy the transversality condition. If the expected
discounted reward is not `-∞`, it is at least `v x`. Nothing is asked of other controls. -/
theorem IsPerpetualControl.le_expectedReward_discount (h : P.IsPerpetualControl hB 0 x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain) (hv : ContDiffOn ℝ 2 v P.domain)
    (hvc : ContinuousOn v P.states)
    (hu : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X), δ * v (fun k ↦ X k p.1 p.2)
      ≤ P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) p.1 (fun k ↦ X k p.1 p.2)
        (u p.1 p.2))
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      v (fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (Real.exp (-(δ * p.1)) * v p.2) 0) 0 X)
    (hJ : (P.discount δ).expectedReward μ 0 u X ≠ ⊥) :
    (v x : EReal) ≤ (P.discount δ).expectedReward μ 0 u X := by
  have hr := regular_discount P.isOpen_domain hv hvc δ
  have h1 := (h.discount δ).le_expectedReward hBc hx (P.isOpen_domain.preimage continuous_snd)
    (fun _ _ hy ↦ hy) hr.1 hr.2
    (hu.mono fun p hp ↦ by
      rw [gap_discount]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hp))
    (hpay.mono fun ω hω τ hτ ↦ mul_le_mul_of_nonneg_left (hω τ hτ) (Real.exp_pos _).le)
    ⟨hT.1, hT.2⟩ hJ
  simpa using h1

/-- **The value of a control of a discounted problem.** Let `v` be of class `C²` in the domain and
continuous on `states`. If the Hamiltonian of a control is `δ v` at almost all times along its path,
`v` is the payoff where the state leaves the domain, both parts of `exp (-δ t) v (X_t)` satisfy the
transversality condition and the expected discounted reward is not `-∞`, then it is `v x`. The
control need not be optimal. -/
theorem IsPerpetualControl.expectedReward_discount_eq (h : P.IsPerpetualControl hB 0 x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain) (hv : ContDiffOn ℝ 2 v P.domain)
    (hvc : ContinuousOn v P.states)
    (hu : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X),
      P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) p.1 (fun k ↦ X k p.1 p.2)
        (u p.1 p.2) = δ * v fun k ↦ X k p.1 p.2)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      P.payoff τ (fun k ↦ X k τ ω) = v fun k ↦ X k τ ω)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-(Real.exp (-(δ * p.1)) * v p.2)) 0) 0 X)
    (hT' : P.IsTransversal ℱ μ (fun p ↦ max (Real.exp (-(δ * p.1)) * v p.2) 0) 0 X)
    (hJ : (P.discount δ).expectedReward μ 0 u X ≠ ⊥) :
    (P.discount δ).expectedReward μ 0 u X = v x := by
  have hr := regular_discount P.isOpen_domain hv hvc δ
  have h1 := (h.discount δ).expectedReward_eq hBc hx (P.isOpen_domain.preimage continuous_snd)
    (fun _ _ hy ↦ hy) hr.1 hr.2
    (hu.mono fun p hp ↦ by rw [gap_discount, hp, sub_self, mul_zero])
    (hpay.mono fun ω hω τ hτ ↦ congrArg (Real.exp (-(δ * τ)) * ·) (hω τ hτ))
    ⟨hT.1, hT.2⟩ ⟨hT'.1, hT'.2⟩ hJ
  simpa using h1

/-- **Verification theorem for a discounted problem, lower bound.** Let a control attain the maximum
in the stationary equation for the supersolution `v` at almost all times, let `v` be at most the
payoff where the state leaves the domain, and let the positive part of `exp (-δ t) v (X_t)` satisfy
the transversality condition. If the expected discounted reward is not `-∞`, it is at least `v x`.
That `v` is a supersolution is not needed, see `IsPerpetualControl.le_expectedReward_discount`. -/
theorem IsStationarySupersolution.le_expectedReward (hv : P.IsStationarySupersolution δ v)
    (h : P.IsPerpetualControl hB 0 x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hx : x ∈ P.domain)
    (hu : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X),
      P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) p.1 (fun k ↦ X k p.1 p.2)
        (u p.1 p.2) = δ * v fun k ↦ X k p.1 p.2)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      v (fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (Real.exp (-(δ * p.1)) * v p.2) 0) 0 X)
    (hJ : (P.discount δ).expectedReward μ 0 u X ≠ ⊥) :
    (v x : EReal) ≤ (P.discount δ).expectedReward μ 0 u X :=
  h.le_expectedReward_discount hBc hx hv.contDiffOn hv.continuousOn (hu.mono fun _ hp ↦ hp.ge) hpay
    hT hJ

/-- **The value function of a discounted problem on an infinite horizon.** Let `v` be a
supersolution of the stationary equation, and `𝒜` a class of controls with their states along which
the negative part of `exp (-δ t) v (X_t)` satisfies the transversality condition. If one of them
attains the maximum in the equation, collects the payoff `v` at the exit, has an expected discounted
reward other than `-∞`, and the positive part satisfies the transversality condition along its path,
then `v x` is the greatest expected discounted reward over the class. -/
theorem IsStationarySupersolution.isGreatest (hv : P.IsStationarySupersolution δ v)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain)
    {𝒜 : (ℝ≥0 → Ω → A) → (ι → ℝ≥0 → Ω → ℝ) → Prop}
    (h𝒜 : ∀ u X, 𝒜 u X → P.IsPerpetualControl hB 0 x u X ∧
      P.IsTransversal ℱ μ (fun p ↦ max (-(Real.exp (-(δ * p.1)) * v p.2)) 0) 0 X) (hA : 𝒜 u X)
    (hu : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X),
      P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) p.1 (fun k ↦ X k p.1 p.2)
        (u p.1 p.2) = δ * v fun k ↦ X k p.1 p.2)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      v (fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (Real.exp (-(δ * p.1)) * v p.2) 0) 0 X)
    (hJ : (P.discount δ).expectedReward μ 0 u X ≠ ⊥) :
    IsGreatest {r | ∃ w Y, 𝒜 w Y ∧ r = (P.discount δ).expectedReward μ 0 w Y} (v x : EReal) := by
  refine ⟨⟨u, X, hA, (hv.le_expectedReward (h𝒜 u X hA).1 hBc hx hu hpay hT hJ).antisymm
    (hv.expectedReward_le (h𝒜 u X hA).1 hBc hx (h𝒜 u X hA).2)⟩, ?_⟩
  rintro _ ⟨w, Y, hw, rfl⟩
  exact hv.expectedReward_le (h𝒜 w Y hw).1 hBc hx (h𝒜 w Y hw).2

omit [Fintype ι] [DecidableEq ι] in
/-- **Transversality from moment bounds.** Let `v` be continuous on `states` with `|v| ≤ φ` there.
Suppose that for each `T` the values `φ (X_t)`, `t ≤ T`, are below one integrable variable, and that
`E[φ (X_T)] ≤ K exp (κ T)` with `κ < δ`. Then both parts of `exp (-δ t) v (X_t)` satisfy the
transversality condition. For polynomial growth take `φ y = C (1 + ‖y‖ ^ p)`. -/
theorem IsPerpetualControl.isTransversal_discount_of_moment [Finite ι]
    (h : P.IsPerpetualControl hB t₀ x u X) (hx : x ∈ P.domain) (hvc : ContinuousOn v P.states)
    {φ : (ι → ℝ) → ℝ} (hφ : ∀ y ∈ P.states, |v y| ≤ φ y)
    (hsup : ∀ T : ℝ≥0, ∃ M : Ω → ℝ, Integrable M μ ∧ ∀ᵐ ω ∂μ, ∀ t ≤ T,
      (fun k ↦ X k t ω) ∈ P.states → φ (fun k ↦ X k t ω) ≤ M ω)
    {K κ : ℝ} (hmom : ∀ T : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (φ fun k ↦ X k T ω) ∂μ
      ≤ ENNReal.ofReal (K * Real.exp (κ * T))) (hκ : κ < δ) :
    P.IsTransversal ℱ μ (fun p ↦ max (-(Real.exp (-(δ * p.1)) * v p.2)) 0) t₀ X ∧
      P.IsTransversal ℱ μ (fun p ↦ max (Real.exp (-(δ * p.1)) * v p.2) 0) t₀ X := by
  have hc : ContinuousOn (fun p : ℝ × (ι → ℝ) ↦ Real.exp (-(δ * p.1)) * v p.2)
      (Ici 0 ×ˢ P.states) := (by fun_prop : Continuous fun p : ℝ × (ι → ℝ) ↦
    Real.exp (-(δ * p.1))).continuousOn.mul (hvc.comp continuousOn_snd fun _ h ↦ h.2)
  have hb (t : ℝ≥0) (y : ι → ℝ) (hy : y ∈ P.states) :
      |Real.exp (-(δ * t)) * v y| ≤ Real.exp (-(δ * t)) * φ y := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (hφ y hy) (Real.exp_pos _).le
  have hlim : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-(δ * T)) * (K * Real.exp (κ * T))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ≥0 ↦ (δ - κ) * (T : ℝ)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop (sub_pos.2 hκ)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul K
    rw [mul_zero] at h2
    refine h2.congr fun T ↦ ?_
    rw [Function.comp_apply, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have key (Y : ℝ × (ι → ℝ) → ℝ) (hY : ContinuousOn Y (Ici 0 ×ˢ P.states))
      (hYb : ∀ t : ℝ≥0, ∀ y ∈ P.states, |Y (t, y)| ≤ Real.exp (-(δ * t)) * φ y) :
      P.IsTransversal ℱ μ Y t₀ X := by
    refine h.isTransversal_of_dominated hx hY (fun T ↦ ?_) ?_
    · obtain ⟨M, hM, hMb⟩ := hsup T
      refine ⟨fun ω ↦ Real.exp (|δ| * T) * M ω, hM.const_mul _,
        hMb.mono fun ω hω t ht hy ↦ ?_⟩
      refine (hYb t _ hy).trans (mul_le_mul ?_ (hω t ht hy) ((abs_nonneg _).trans (hφ _ hy))
        (Real.exp_pos _).le)
      rw [Real.exp_le_exp]
      calc -(δ * t) ≤ |δ| * t := by
            rw [← neg_mul]
            exact mul_le_mul_of_nonneg_right (neg_le_abs δ) t.coe_nonneg
        _ ≤ |δ| * T := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (abs_nonneg δ)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hlim) (fun _ ↦ zero_le)
        fun T ↦ ?_
      have h1 : ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < P.lifetime X ω},
            ENNReal.ofReal (Y ((T : ℝ), fun k ↦ X k T ω)) ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(δ * T)))
            * ENNReal.ofReal (φ fun k ↦ X k T ω) ∂μ := by
        refine (setLIntegral_mono' (measurableSet_lt_lifetime h T) fun ω hω ↦ ?_).trans
          (setLIntegral_le_lintegral _ _)
        have hmem : (fun k ↦ X k T ω) ∈ P.domain :=
          not_not.1 (notMem_of_lt_hittingAfter hω zero_le)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hYb T _ (P.domain_subset hmem)))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
      refine h1.trans ?_
      rw [Function.comp_apply, ENNReal.ofReal_mul (Real.exp_pos _).le]
      gcongr
      exact hmom T
  refine ⟨key _ (hc.neg.sup continuousOn_const) fun t y hy ↦ ?_,
    key _ (hc.sup continuousOn_const) fun t y hy ↦ ?_⟩
  · refine le_trans ?_ (hb t y hy)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  · refine le_trans ?_ (hb t y hy)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
/-- With a positive discount rate a function `v` that is continuous and bounded on `states`
satisfies both transversality conditions along every admissible path. -/
theorem IsPerpetualControl.isTransversal_discount [Finite ι]
    (h : P.IsPerpetualControl hB t₀ x u X) (hx : x ∈ P.domain) (hδ : 0 < δ)
    (hvc : ContinuousOn v P.states) {C : ℝ} (hC : ∀ y ∈ P.states, |v y| ≤ C) :
    P.IsTransversal ℱ μ (fun p ↦ max (-(Real.exp (-(δ * p.1)) * v p.2)) 0) t₀ X ∧
      P.IsTransversal ℱ μ (fun p ↦ max (Real.exp (-(δ * p.1)) * v p.2) 0) t₀ X :=
  h.isTransversal_discount_of_moment hx hvc (φ := fun _ ↦ C) hC
    (fun _ ↦ ⟨fun _ ↦ C, integrable_const C, ae_of_all _ fun _ _ _ _ ↦ le_rfl⟩) (K := C) (κ := 0)
    (fun T ↦ by simp) hδ

/-- **Nonnegative values need no condition.** A supersolution `v ≥ 0` of the stationary equation
bounds the expected discounted reward of every admissible control. -/
theorem IsStationarySupersolution.expectedReward_le_of_nonneg
    (hv : P.IsStationarySupersolution δ v) (h : P.IsPerpetualControl hB 0 x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain) (hv0 : ∀ y ∈ P.states, 0 ≤ v y) :
    (P.discount δ).expectedReward μ 0 u X ≤ v x := by
  refine hv.expectedReward_le h hBc hx (h.isTransversal hx (b := fun _ ↦ 0) (C := 0)
    (hv.isPerpetualSupersolution.continuousOn.neg.sup continuousOn_const)
    (fun t y hy ↦ ?_) (fun _ ↦ le_rfl) tendsto_const_nhds)
  rw [max_eq_right (neg_nonpos.2 (mul_nonneg (Real.exp_pos _).le (hv0 y hy))), abs_zero]

/-- **The value function of a discounted problem, bounded case.** Let the discount rate be positive
and `v` a supersolution of the stationary equation that is bounded on `states`. If an admissible
control attains the maximum in the equation, collects the payoff `v` at the exit and has an expected
discounted reward other than `-∞`, then `v x` is the greatest expected discounted reward over all
admissible controls. -/
theorem IsStationarySupersolution.isGreatest_of_bounded (hv : P.IsStationarySupersolution δ v)
    (hδ : 0 < δ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain) {C : ℝ}
    (hC : ∀ y ∈ P.states, |v y| ≤ C) (h : P.IsPerpetualControl hB 0 x u X)
    (hu : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet 0 X),
      P.hamiltonian (fun i p ↦ pd v i p.2) (fun i k p ↦ pd2 v k i p.2) p.1 (fun k ↦ X k p.1 p.2)
        (u p.1 p.2) = δ * v fun k ↦ X k p.1 p.2)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      v (fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω)
    (hJ : (P.discount δ).expectedReward μ 0 u X ≠ ⊥) :
    IsGreatest {r | ∃ w Y, P.IsPerpetualControl hB 0 x w Y ∧
      r = (P.discount δ).expectedReward μ 0 w Y} (v x : EReal) :=
  hv.isGreatest hBc hx (𝒜 := fun w Y ↦ P.IsPerpetualControl hB 0 x w Y)
    (fun _ _ hw ↦ ⟨hw, (hw.isTransversal_discount hx hδ hv.continuousOn hC).1⟩) h hu hpay
    (h.isTransversal_discount hx hδ hv.continuousOn hC).2 hJ

end ControlProblem

end MathFinLib.StochasticControl
