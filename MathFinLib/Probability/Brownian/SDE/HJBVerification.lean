/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula

/-!
# The verification theorem for the Hamilton–Jacobi–Bellman equation

A controlled diffusion `dX = b(t, X, u) dt + σ(t, X, u) dB` with a predictable control `u` is run
until its state leaves an open domain, or until the horizon `T`. The reward is
`∫ f(s, X_s, u_s) ds + g(τ, X_τ)`, with `τ` the end of control. Let `V` be of class `C^{1,2}` in the
domain with

`∂ₜV + sup_a (b·∇V + ½ tr(σσᵀ ∇²V) + f) = 0` (Hamilton–Jacobi–Bellman)

and `V = g` where control ends. The verification theorem says that `V` is the value function, and
that a control is optimal if it attains the supremum along its path. The equation is asked from the
time `0` on, with two-sided time derivatives, so that `V` extends to small negative times.

A `ControlProblem` has coefficients that are only measurable. An admissible control
(`IsControlled`) comes with its state process, and all conditions are on this pair: the integrals in
the equation exist along the path. So the coefficients may be unbounded and linear in the state, as
for the wealth of an investor, and no existence or uniqueness theorem for the equation is used. A
constraint on the control is part of its type `A`, a constraint on the state is part of `states`.

The upper bound asks that the value along the path has an integrable lower bound
(`IsLowerBounded`), which holds for every control if `V` and `f` are bounded below. The localised
value is then a supermartingale up to the end. It holds in the sharp form that the expected
*shortfall* of the control, the integral over time of what it falls short of the supremum, is at
most `V(t₀, x)` minus the expected reward (`IsSupersolution.lintegral_gap_le`). So a control that
attains `V(t₀, x)` attains the supremum at almost all times (`IsSupersolution.gap_ae_eq_zero`).
Conversely, a control that attains the supremum and for which the stochastic integral is a square
integrable martingale attains `V(t₀, x)` (`IsSupersolution.integral_reward_eq`).

Costs are minimised by applying this to `-V`. A payoff that is paid when the state first leaves the
domain, such as a ruin payment for a dividend problem, is the value of `payoff` outside of
`domain`. The bound for one control needs no optimal control, and then `V` is any supersolution.

## Main definitions

* `ControlProblem`: the coefficients, the rewards, the domain and the horizon.
* `ControlProblem.exit`, `ControlProblem.reward`: the end of control and the reward.
* `ControlProblem.IsControlled`: a predictable control with its state process.
* `ControlProblem.hamiltonian`, `ControlProblem.gap`: the expression that is maximised in the
  equation, and the shortfall of a control.
* `ControlProblem.IsSupersolution`: a classical supersolution; a solution is one.
* `ControlProblem.IsLowerBounded`: the integrable lower bound along a path.

## Main results

* `ControlProblem.IsSupersolution.isGreatest`: the verification theorem.
* `ControlProblem.IsSupersolution.lintegral_gap_le`: the upper bound, with the shortfall.
* `ControlProblem.IsSupersolution.gap_ae_eq_zero`: an optimal control attains the supremum.
* `ControlProblem.IsSupersolution.integral_reward_eq`: the converse.
* `ControlProblem.IsSupersolution.integrable_reward_posPart`: a reward that is not integrable has
  the expectation `-∞`.

## References

* [B. Øksendal, *Stochastic Differential Equations*][Oksendal2003], Chapter 11
* [H. Pham, *Continuous-time Stochastic Control and Optimization with Financial
  Applications*][Pham2009], Chapter 3

## Tags

stochastic control, Hamilton–Jacobi–Bellman equation, verification theorem, value function, dynamic
programming, MSC 49L20, MSC 60H30, JEL C61
-/

@[expose] public section

noncomputable section
namespace MathFinLib.StochasticControl

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.LocalIto
  MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc timeMeasure_singleton)
open scoped NNReal ENNReal

/-- A stochastic control problem on a finite horizon. The state is a vector `x : ι → ℝ`, the noise
has the index `J`, a control takes its values in `A`; constraints on the control are put into the
type `A`. The state starts in the open set `domain` and is controlled until it leaves this set, or
until the horizon. Until then the reward `running` is collected, and at that time the `payoff`.
`states` is the domain with the boundary points at which a payoff is collected; an admissible
control does not lead out of it. The coefficients are only measurable. -/
structure ControlProblem (ι J A : Type*) [MeasurableSpace A] where
  /-- The drift of the `i`-th coordinate at a time, a state and a control. -/
  drift : ι → ℝ≥0 → (ι → ℝ) → A → ℝ
  /-- The coefficient of the `i`-th coordinate on the `j`-th Brownian motion. -/
  noise : ι → J → ℝ≥0 → (ι → ℝ) → A → ℝ
  /-- The reward per unit of time. -/
  running : ℝ≥0 → (ι → ℝ) → A → ℝ
  /-- The reward at the horizon, or at the exit from the domain. -/
  payoff : ℝ≥0 → (ι → ℝ) → ℝ
  /-- The open set in which the state is controlled. -/
  domain : Set (ι → ℝ)
  /-- The states that an admissible control may reach. -/
  states : Set (ι → ℝ)
  /-- The horizon. -/
  horizon : ℝ≥0
  isOpen_domain : IsOpen domain
  domain_subset : domain ⊆ states
  measurable_drift : ∀ i, Measurable fun p : ℝ≥0 × (ι → ℝ) × A ↦ drift i p.1 p.2.1 p.2.2
  measurable_noise : ∀ i j, Measurable fun p : ℝ≥0 × (ι → ℝ) × A ↦ noise i j p.1 p.2.1 p.2.2
  measurable_running : Measurable fun p : ℝ≥0 × (ι → ℝ) × A ↦ running p.1 p.2.1 p.2.2
  measurable_payoff : Measurable fun p : ℝ≥0 × (ι → ℝ) ↦ payoff p.1 p.2

namespace ControlProblem

section Problem

variable {ι J A : Type*} [MeasurableSpace A] (P : ControlProblem ι J A)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {t₀ : ℝ≥0} {x : ι → ℝ}
  {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ}

/-- The time at which control ends: the exit of the state from the domain, or the horizon. -/
def exit (X : ι → ℝ≥0 → Ω → ℝ) : Ω → ℝ≥0 :=
  exitCap P.horizon (fun t ω i ↦ X i t ω) P.domain

/-- The reward of the control `u` with the state process `X`, from the time `t₀` on: the running
reward until control ends, and the payoff at that time. -/
def reward (t₀ : ℝ≥0) (u : ℝ≥0 → Ω → A) (X : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ s in Ioc t₀ (P.exit X ω), P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure
    + P.payoff (P.exit X ω) fun k ↦ X k (P.exit X ω) ω

/-- `X` is the state under the predictable control `u`, started from `x` at the time `t₀`:
`dX^i = drift^i(s, X, u) ds + ∑ⱼ noise^{ij}(s, X, u) dBʲ` until control ends. What the coefficients
do along the path is asked for the path and not for the coefficients, so that these may be
unbounded and need not be continuous or Lipschitz: the drift and the running reward are integrable
in time on almost every path, and the noise coefficients agree along the path with integrands of
finite energy. The state is constant before `t₀`, and it does not leave `states`. After the end of
control nothing but continuity is asked. -/
structure IsControlled [Fintype J] (hB : IsBrownianFamily B ℱ μ) (t₀ : ℝ≥0) (x : ι → ℝ)
    (u : ℝ≥0 → Ω → A) (X : ι → ℝ≥0 → Ω → ℝ) : Prop where
  control : Measurable[ℱ.predictable] (Function.uncurry u)
  adapted : ∀ i, StronglyAdapted ℱ (X i)
  continuous : ∀ i ω, Continuous fun t ↦ X i t ω
  initial : ∀ t ≤ t₀, ∀ i ω, X i t ω = x i
  mem_states : ∀ᵐ ω ∂μ, (fun i ↦ X i (P.exit X ω) ω) ∈ P.states
  integrableOn_drift : ∀ᵐ ω ∂μ, ∀ i, IntegrableOn
    (fun s ↦ P.drift i s (fun k ↦ X k s ω) (u s ω)) (Ioc t₀ (P.exit X ω)) timeMeasure
  integrableOn_running : ∀ᵐ ω ∂μ, IntegrableOn
    (fun s ↦ P.running s (fun k ↦ X k s ω) (u s ω)) (Ioc t₀ (P.exit X ω)) timeMeasure
  equation : ∃ (b : ι → J → ℝ≥0 → Ω → ℝ)
      (hb : ∀ i j, PathwiseSquareIntegrable ℱ P.horizon (b i j)),
    (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc t₀ (P.exit X ω)), ∀ i j,
      b i j s ω = P.noise i j s (fun k ↦ X k s ω) (u s ω)) ∧
    ∀ᵐ ω ∂μ, ∀ t, t₀ ≤ t → t ≤ P.exit X ω → ∀ i, X i t ω = x i
      + ∫ s in Ioc t₀ t, P.drift i s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure
      + ∑ j, (localItoMod (hB.filtered j) (hb i j) t ω
        - localItoMod (hB.filtered j) (hb i j) t₀ ω)

section Equation

variable [Fintype ι] [Fintype J]

/-- The Hamiltonian at a time, a state and a control, for given space derivatives of the value
function: `∑ᵢ drift^i ∂ᵢV + ½ ∑ᵢₖ ∂ᵢ∂ₖV ∑ₘ noise^{im} noise^{km} + running`. -/
def hamiltonian (V_x : ι → ℝ × (ι → ℝ) → ℝ) (V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ) (t : ℝ≥0)
    (x : ι → ℝ) (a : A) : ℝ :=
  ∑ i, V_x i (t, x) * P.drift i t x a
    + (1 / 2) * ∑ i, ∑ k, V_xx i k (t, x) * ∑ m, P.noise i m t x a * P.noise k m t x a
    + P.running t x a

/-- What the control `a` falls short of the maximum in the Hamilton–Jacobi–Bellman equation
`∂ₜV + sup_a hamiltonian a = 0`. -/
def gap (V_t : ℝ × (ι → ℝ) → ℝ) (V_x : ι → ℝ × (ι → ℝ) → ℝ) (V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ)
    (t : ℝ≥0) (x : ι → ℝ) (a : A) : ℝ :=
  -(V_t (t, x) + P.hamiltonian V_x V_xx t x a)

/-- If `V` solves the Hamilton–Jacobi–Bellman equation, no control exceeds the maximum. -/
theorem gap_nonneg_of_isLUB {V_t : ℝ × (ι → ℝ) → ℝ} {V_x : ι → ℝ × (ι → ℝ) → ℝ}
    {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ} {t : ℝ≥0} {x : ι → ℝ}
    (h : IsLUB (range (P.hamiltonian V_x V_xx t x)) (-V_t (t, x))) (a : A) :
    0 ≤ P.gap V_t V_x V_xx t x a := by
  have := h.1 ⟨a, rfl⟩
  rw [gap]
  linarith

variable [DecidableEq ι]

/-- `V` is a classical supersolution of the Hamilton–Jacobi–Bellman equation of the problem. It is
of class `C^{1,2}` on an open set `U` that contains the domain at each time before the horizon, and
continuous on `[0, T] × states`; in the domain before the horizon `∂ₜV + hamiltonian a ≤ 0` for
every control `a`, and `V` is at least the payoff at the horizon and outside of the domain. Since
`U` is open and contains the time `0`, `V` has to extend as a `C^{1,2}` function to small negative
times. A solution of the equation `∂ₜV + sup_a hamiltonian a = 0` is one, by
`gap_nonneg_of_isLUB`. -/
structure IsSupersolution (V V_t : ℝ × (ι → ℝ) → ℝ) (V_x : ι → ℝ × (ι → ℝ) → ℝ)
    (V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) : Prop where
  isOpen : IsOpen U
  mem : ∀ t < P.horizon, ∀ x ∈ P.domain, ((t : ℝ), x) ∈ U
  hasC12On : HasC12On V V_t V_x V_xx U
  continuousOn : ContinuousOn V (Icc 0 (P.horizon : ℝ) ×ˢ P.states)
  gap_nonneg : ∀ t < P.horizon, ∀ x ∈ P.domain, ∀ a, 0 ≤ P.gap V_t V_x V_xx t x a
  payoff_le : ∀ t ≤ P.horizon, ∀ x ∈ P.states, t = P.horizon ∨ x ∉ P.domain →
    P.payoff t x ≤ V (t, x)

end Equation

/-! ### The end of control -/

section Exit

omit mΩ in
/-- Control ends at the horizon at the latest. -/
theorem exit_le (X : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : P.exit X ω ≤ P.horizon := exitCap_le _ _ _

variable {P}

omit mΩ in
/-- Before control ends the state is in the domain. -/
theorem mem_domain_of_lt_exit {ω : Ω} {s : ℝ≥0} (hs : s < P.exit X ω) :
    (fun i ↦ X i s ω) ∈ P.domain := mem_of_lt_exitCap hs

namespace IsControlled

variable [Fintype J] {hB : IsBrownianFamily B ℱ μ} (h : P.IsControlled hB t₀ x u X)
include h

/-- The state as a vector has continuous paths. -/
theorem continuous_state (ω : Ω) : Continuous fun t ↦ fun i ↦ X i t ω :=
  continuous_pi fun i ↦ h.continuous i ω

/-- A state that starts in the domain is controlled for a positive time. -/
theorem lt_exit (ht₀ : t₀ < P.horizon) (hx : x ∈ P.domain) (ω : Ω) : t₀ < P.exit X ω := by
  have h0 : (fun i ↦ X i t₀ ω) ∈ P.domain := by
    rwa [show (fun i ↦ X i t₀ ω) = x from funext fun i ↦ h.initial t₀ le_rfl i ω]
  have hev : ∀ᶠ s in 𝓝 t₀, (fun i ↦ X i s ω) ∈ P.domain :=
    (h.continuous_state ω).continuousAt.eventually (P.isOpen_domain.mem_nhds h0)
  obtain ⟨r, hr, hrs⟩ := exists_Ico_subset_of_mem_nhds hev ⟨P.horizon, ht₀⟩
  obtain ⟨t, ht, htr⟩ := exists_between (lt_min hr ht₀)
  refine ht.trans_le (le_exitCap P.isOpen_domain (h.continuous_state ω)
    (htr.le.trans (min_le_right _ _)) fun s hs ↦ ?_)
  rcases le_total s t₀ with hs0 | hs0
  · rw [show (fun i ↦ X i s ω) = x from funext fun i ↦ h.initial s hs0 i ω]
    exact hx
  · exact hrs ⟨hs0, hs.trans_lt (htr.trans_le (min_le_left _ _))⟩

/-- Time, state and control are predictable together. -/
theorem measurable_joint : Measurable[ℱ.predictable]
    fun p : ℝ≥0 × Ω ↦ (p.1, (fun k ↦ X k p.1 p.2), u p.1 p.2) := by
  have h1 (k : ι) : Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ X k p.1 p.2 :=
    (StronglyAdapted.isStronglyPredictable_of_leftContinuous (h.adapted k)
      fun ω _ ↦ (h.continuous k ω).continuousWithinAt).measurable
  have h2 := WienerIntegralIto.measurable_fst_predictable ℱ
  have h3 := h.control
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact h2.prodMk ((Measurable.of_eval h1).prodMk h3)

variable [Finite ι]

/-- A function that is continuous on an open set of times and states is predictable along the path
of a controlled state, with the value `0` outside of the set. -/
private theorem measurable_along {U : Set (ℝ × (ι → ℝ))} (hU : IsOpen U)
    {g : ℝ × (ι → ℝ) → ℝ} (hg : ContinuousOn g U) :
    Measurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ U.indicator g ((p.1 : ℝ), fun k ↦ X k p.1 p.2) := by
  classical
  have h1 : Measurable (U.indicator g) := by
    rw [← piecewise_eq_indicator]
    exact hg.measurable_piecewise continuousOn_const hU.measurableSet
  have h2 : Measurable fun q : ℝ≥0 × (ι → ℝ) × A ↦ ((q.1 : ℝ), q.2.1) := by fun_prop
  exact (h1.comp h2).comp h.measurable_joint

/-- The end of control is a stopping time. -/
theorem isStop_exit : IsStop ℱ (P.exit X) := by
  have := Fintype.ofFinite ι
  refine isStop_exitCap P.isOpen_domain (fun t ↦ ?_) h.continuous_state
  have h1 (k : ι) : Measurable[ℱ t] (X k t) := (h.adapted k t).measurable
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval h1).stronglyMeasurable

/-- The end of control is a random variable. -/
theorem measurable_exit : Measurable (P.exit X) :=
  measurable_of_Iic fun r ↦ ℱ.le r _ (h.isStop_exit r)

/-- The reward of a control is a random variable. -/
theorem stronglyMeasurable_reward : StronglyMeasurable (P.reward t₀ u X) := by
  have hj : Measurable fun p : ℝ≥0 × Ω ↦ (p.1, (fun k ↦ X k p.1 p.2), u p.1 p.2) :=
    h.measurable_joint.mono ℱ.predictable_le_prod le_rfl
  have hτ := h.measurable_exit
  refine StronglyMeasurable.add ?_ ?_
  · have hEq (ω : Ω) : ∫ s in Ioc t₀ (P.exit X ω), P.running s (fun k ↦ X k s ω) (u s ω)
        ∂timeMeasure = ∫ s, {p : Ω × ℝ≥0 | t₀ < p.2 ∧ p.2 ≤ P.exit X p.1}.indicator
          (fun p ↦ P.running p.2 (fun k ↦ X k p.2 p.1) (u p.2 p.1)) (ω, s) ∂timeMeasure := by
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    simp only [hEq]
    refine StronglyMeasurable.integral_prod_right' (Measurable.stronglyMeasurable ?_)
    refine ((P.measurable_running.comp hj).comp measurable_swap).indicator ?_
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hτ.comp measurable_fst))
  · refine (P.measurable_payoff.comp (hτ.prodMk ?_)).stronglyMeasurable
    exact (measurable_fst.comp (measurable_snd.comp hj)).comp (hτ.prodMk measurable_id)

end IsControlled

end Exit

end Problem

/-! ### The value along a controlled path -/

section Identity

variable {ι J A : Type*} [MeasurableSpace A] {P : ControlProblem ι J A}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {t₀ : ℝ≥0} {x : ι → ℝ}
  {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] [Fintype J] [DecidableEq ι] {hB : IsBrownianFamily B ℱ μ}
  {V V_t : ℝ × (ι → ℝ) → ℝ} {V_x : ι → ℝ × (ι → ℝ) → ℝ} {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

private theorem setIntegral_indicator_Ioi (t₀ : ℝ≥0) (d : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Ioc 0 t, (Ioi t₀).indicator d s ∂timeMeasure = ∫ s in Ioc t₀ t, d s ∂timeMeasure := by
  rw [setIntegral_indicator measurableSet_Ioi]
  congr 2
  ext s
  simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨zero_le.trans_lt h.1, h.2⟩, h.1⟩⟩

omit [Fintype J] [Fintype ι] [DecidableEq ι] in
private theorem isStop_const (t : ℝ≥0) : IsStop ℱ fun _ : Ω ↦ t := fun _ ↦ MeasurableSet.const _

/-- **The value along a controlled path, localised.** Up to stopping times `ρ n` that tend to the
end of control, the value of the state plus the rewards collected plus the shortfalls `gap` is the
initial value plus a stochastic integral of an integrand in `L²(dt ⊗ P)`. -/
private theorem exists_localized_identity (hV : P.IsSupersolution V V_t V_x V_xx U)
    (h : P.IsControlled hB t₀ x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) :
    ∃ (ρ : ℕ → Ω → ℝ≥0) (G : ℕ → ι → J → ℝ≥0 → Ω → ℝ)
      (hG : ∀ n i j, PathwiseSquareIntegrable ℱ P.horizon (G n i j)),
      (∀ n, Measurable (ρ n)) ∧ (∀ n ω, ρ n ω ≤ P.exit X ω) ∧
      (∀ ω, ∀ t < P.exit X ω, ∀ᶠ n in atTop, t ≤ ρ n ω) ∧
      (∀ n i j, MemLp (Function.uncurry (G n i j)) 2 (trimMeasureT (μ := μ) P.horizon ℱ)) ∧
      (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT P.horizon, ∀ n i j, G n i j s ω =
        if t₀ < s ∧ s ≤ ρ n ω then V_x i ((s : ℝ), fun k ↦ X k s ω)
          * P.noise i j s (fun k ↦ X k s ω) (u s ω) else 0) ∧
      ∀ n, ∀ᵐ ω ∂μ,
        IntegrableOn (fun s ↦ P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω)) (Ioc t₀ (ρ n ω))
          timeMeasure ∧
        V ((ρ n ω : ℝ), fun k ↦ X k (ρ n ω) ω)
          + ∫ s in Ioc t₀ (ρ n ω), P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure
          + ∫ s in Ioc t₀ (ρ n ω), P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure
          = V ((min t₀ (ρ n ω) : ℝ≥0), x)
            + ∑ i, ∑ j, localItoMod (hB.filtered j) (hG n i j) P.horizon ω := by
  obtain ⟨b, hb, hbn, heq⟩ := h.equation
  have hj := h.measurable_joint
  -- the coefficients, switched on at `t₀`
  let a (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Ioi t₀).indicator (fun s ↦ P.drift i s (fun k ↦ X k s ω) (u s ω)) s
  let b' (i : ι) (j : J) (s : ℝ≥0) (ω : Ω) : ℝ := (Ioi t₀).indicator (fun s ↦ b i j s ω) s
  have hb' (i : ι) (j : J) : PathwiseSquareIntegrable ℱ P.horizon (b' i j) :=
    (hb i j).indicator_Ioi t₀
  have hX : IsItoProcessUntil hB P.horizon (P.exit X) (fun i _ ↦ x i) a b' X := by
    refine ⟨h.adapted, h.continuous, fun i ↦ ?_, ?_, hb', ?_⟩
    · exact (((P.measurable_drift i).comp hj).indicator
        (WienerIntegralIto.measurable_fst_predictable ℱ
          (measurableSet_Ioi (a := t₀)))).stronglyMeasurable
    · filter_upwards [h.integrableOn_drift] with ω hω i
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi]
      exact (hω i).mono_set fun s hs ↦ ⟨hs.1, hs.2.2⟩
    · filter_upwards [heq, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ localItoMod_indicator_Ioi
        (hB.filtered j) (hBc j) (hb i j) t₀ (hb' i j)] with ω h1 h3 t ht i
      have htT := ht.trans (P.exit_le X ω)
      rw [Finset.sum_congr rfl fun j _ ↦ h3 i j t htT, setIntegral_indicator_Ioi]
      rcases le_total t t₀ with hle | hle
      · rw [h.initial t hle i ω, Ioc_eq_empty (not_lt.2 hle), setIntegral_empty, min_eq_left hle]
        simp
      · rw [h1 t hle ht i, min_eq_right hle]
  obtain ⟨ρ, G, hG, hρ, hρτ, -, hρt, hGL, hGe, hF⟩ := exists_localized_ito_formula hB hBc
    hV.isOpen hV.hasC12On (fun i ↦ measurable_const) h.isStop_exit (P.exit_le X) hX
  have hbn' : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure, t₀ < s → s ≤ P.exit X ω → ∀ i j,
      b i j s ω = P.noise i j s (fun k ↦ X k s ω) (u s ω) := by
    filter_upwards [hbn] with ω hω
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hω] with s hs h1 h2
    exact hs ⟨h1, h2⟩
  refine ⟨ρ, G, hG, fun n ↦ measurable_of_Iic fun r ↦ ℱ.le r _ (hρ n r), hρτ,
    fun ω t ht ↦ hρt ω t ht.le fun s hs ↦ hV.mem s ((hs.trans_lt ht).trans_le (P.exit_le X ω)) _
      (mem_domain_of_lt_exit (hs.trans_lt ht)), hGL, ?_, fun n ↦ ?_⟩
  · filter_upwards [hbn'] with ω hω
    filter_upwards [ae_restrict_of_ae hω, ae_restrict_mem measurableSet_Ioc] with s hs hsT n i j
    rw [hGe n ω s hsT i j, stopFactor_apply]
    by_cases h1 : t₀ < s
    · by_cases h2 : s ≤ ρ n ω
      · simp [h1, h2, b', hs h1 (h2.trans (hρτ n ω)) i j]
      · simp [h2]
    · simp [h1, b']
  · have hzero : PathwiseSquareIntegrable ℱ P.horizon fun _ _ ↦ (0 : ℝ) :=
      PathwiseSquareIntegrable.ofContinuous (fun _ ↦ stronglyMeasurable_const)
        fun _ ↦ continuous_const
    filter_upwards [hF n, hbn', h.integrableOn_running,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ localItoMod_stop (hB.filtered j) (hBc j)
        (hG n i j) (hG n i j) (hρ n) (ae_of_all _ fun ω ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [hGe n ω s hs i j, stopFactor_apply]
          by_cases h2 : s ≤ ρ n ω <;> simp [h2]),
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ localItoMod_stop (hB.filtered j) (hBc j)
        (hG n i j) hzero (isStop_const t₀) (ae_of_all _ fun ω ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [hGe n ω s hs i j, stopFactor_apply]
          by_cases h2 : s ≤ t₀ <;> simp [h2, b', not_lt.2]),
      ae_all_iff.2 fun j ↦ localItoMod_eq_zero (hB.filtered j) (hBc j) hzero]
      with ω h1 h2 h3 h4 h5 h6
    have hrT : ρ n ω ≤ P.horizon := (hρτ n ω).trans (P.exit_le X ω)
    let D (s : ℝ≥0) : ℝ := itoDriftND V_t V_x V_xx ((s : ℝ), fun k ↦ X k s ω) (fun i ↦ a i s ω)
      fun i j ↦ b' i j s ω
    have hD : IntegrableOn D (Ioc 0 (ρ n ω)) timeMeasure := h1.1
    -- after `t₀` the drift of the value is the running reward and the shortfall, with minus sign
    have hDe : ∀ᵐ s ∂timeMeasure.restrict (Ioc t₀ (ρ n ω)),
        D s = -P.running s (fun k ↦ X k s ω) (u s ω)
          - P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) := by
      filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Ioc] with s hs hsI
      have hb1 := hs hsI.1 (hsI.2.trans (hρτ n ω))
      simp only [D, itoDriftND, a, b', indicator_of_mem (show s ∈ Ioi t₀ from hsI.1), hb1, gap,
        hamiltonian]
      ring
    have hDi : IntegrableOn D (Ioc t₀ (ρ n ω)) timeMeasure :=
      hD.mono_set (Ioc_subset_Ioc_left zero_le)
    have hR : IntegrableOn (fun s ↦ P.running s (fun k ↦ X k s ω) (u s ω)) (Ioc t₀ (ρ n ω))
        timeMeasure := h3.mono_set (Ioc_subset_Ioc_right (hρτ n ω))
    have hgap : IntegrableOn (fun s ↦ P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω))
        (Ioc t₀ (ρ n ω)) timeMeasure := by
      refine (hDi.neg.sub hR).congr ?_
      filter_upwards [hDe] with s hs
      simp only [Pi.sub_apply, Pi.neg_apply, hs]
      ring
    refine ⟨hgap, ?_⟩
    have hint : ∫ s in Ioc t₀ (ρ n ω), D s ∂timeMeasure
        = -(∫ s in Ioc t₀ (ρ n ω), P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure)
          - ∫ s in Ioc t₀ (ρ n ω), P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure := by
      refine (integral_congr_ae hDe).trans ((integral_sub hR.neg hgap).trans ?_)
      exact congrArg (· - _) (integral_neg _)
    have hsplit : ∫ s in Ioc 0 (ρ n ω), D s ∂timeMeasure
        = ∫ s in Ioc 0 (min t₀ (ρ n ω)), D s ∂timeMeasure
          + ∫ s in Ioc t₀ (ρ n ω), D s ∂timeMeasure := by
      rcases le_total t₀ (ρ n ω) with hle | hle
      · rw [min_eq_left hle, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hD.mono_set (Ioc_subset_Ioc_right hle)) hDi, Ioc_union_Ioc_eq_Ioc zero_le hle]
      · rw [min_eq_right hle, Ioc_eq_empty (not_lt.2 hle), setIntegral_empty, add_zero]
    have e1 := h1.2 (ρ n ω) le_rfl
    have e2 := h1.2 (min t₀ (ρ n ω)) (min_le_right _ _)
    have hx0 : (fun k ↦ X k (min t₀ (ρ n ω)) ω) = x :=
      funext fun k ↦ h.initial _ (min_le_left _ _) k ω
    have s1 : ∑ i, ∑ j, localItoMod (hB.filtered j) (hG n i j) (ρ n ω) ω
        = ∑ i, ∑ j, localItoMod (hB.filtered j) (hG n i j) P.horizon ω :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [h4 i j P.horizon le_rfl, min_eq_right hrT]
    have s2 : ∑ i, ∑ j, localItoMod (hB.filtered j) (hG n i j) (min t₀ (ρ n ω)) ω = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [min_comm, ← h5 i j (ρ n ω) hrT, h6 j (ρ n ω) hrT]
    rw [hx0, s2] at e2
    rw [s1] at e1
    change _ = _ + ∫ s in Ioc 0 (ρ n ω), D s ∂timeMeasure + _ at e1
    change _ = _ + ∫ s in Ioc 0 (min t₀ (ρ n ω)), D s ∂timeMeasure + _ at e2
    rw [e1, hsplit, hint, e2]
    ring

end Identity

/-! ### The upper bound -/

section UpperBound

variable {ι J A : Type*} [MeasurableSpace A] {P : ControlProblem ι J A}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {t₀ : ℝ≥0} {x : ι → ℝ}
  {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ}
variable {V : ℝ × (ι → ℝ) → ℝ}

/-- The value of the state plus the running reward collected so far has an integrable lower bound,
uniformly in time until control ends. This makes the localised value a supermartingale. It holds for
every control if the value and the running reward are bounded below. -/
def IsLowerBounded (P : ControlProblem ι J A) (μ : Measure Ω) (V : ℝ × (ι → ℝ) → ℝ) (t₀ : ℝ≥0)
    (u : ℝ≥0 → Ω → A) (X : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ Z : Ω → ℝ, Integrable Z μ ∧ ∀ᵐ ω ∂μ, ∀ t, t₀ ≤ t → t ≤ P.exit X ω →
    -Z ω ≤ V ((t : ℝ), fun k ↦ X k t ω)
      + ∫ s in Ioc t₀ t, P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure

private theorem ae_ne (t : ℝ≥0) : ∀ᵐ s ∂timeMeasure, s ≠ t := by
  rw [ae_iff]
  simpa only [not_not, ofPred_eq_eq_singleton] using timeMeasure_singleton t

omit mΩ in
/-- When control ends, the state has left the domain or the horizon is reached. -/
private theorem exit_eq_or_notMem {ω : Ω} (hc : Continuous fun t ↦ fun i ↦ X i t ω) :
    P.exit X ω = P.horizon ∨ (fun i ↦ X i (P.exit X ω) ω) ∉ P.domain :=
  (exitCap_cases P.isOpen_domain hc).imp_left And.left

omit mΩ in
/-- The value and the running reward up to times that tend to the end of control. -/
private theorem tendsto_value (hVc : ContinuousOn V (Icc 0 (P.horizon : ℝ) ×ˢ P.states)) {ω : Ω}
    (hc : Continuous fun t ↦ fun i ↦ X i t ω) (hS : (fun i ↦ X i (P.exit X ω) ω) ∈ P.states)
    (hR : IntegrableOn (fun s ↦ P.running s (fun k ↦ X k s ω) (u s ω)) (Ioc t₀ (P.exit X ω))
      timeMeasure) {r : ℕ → ℝ≥0} (hr : ∀ n, r n ≤ P.exit X ω)
    (hrt : ∀ t < P.exit X ω, ∀ᶠ n in atTop, t ≤ r n) :
    Tendsto (fun n ↦ V ((r n : ℝ), fun k ↦ X k (r n) ω)
      + ∫ s in Ioc t₀ (r n), P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure) atTop
      (𝓝 (V ((P.exit X ω : ℝ), fun k ↦ X k (P.exit X ω) ω)
        + ∫ s in Ioc t₀ (P.exit X ω), P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure)) := by
  have hlim : Tendsto r atTop (𝓝 (P.exit X ω)) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun n ↦
      (hr n).trans_lt ha⟩
    obtain ⟨a', h1, h2⟩ := exists_between ha
    filter_upwards [hrt a' h2] with n hn using h1.trans_le hn
  have hmem (s : ℝ≥0) (hs : s ≤ P.exit X ω) :
      ((s : ℝ), fun k ↦ X k s ω) ∈ Icc 0 (P.horizon : ℝ) ×ˢ P.states := by
    refine ⟨⟨s.coe_nonneg, NNReal.coe_le_coe.2 (hs.trans (P.exit_le X ω))⟩, ?_⟩
    rcases hs.lt_or_eq with h | h
    · exact P.domain_subset (mem_domain_of_lt_exit h)
    · rw [h]; exact hS
  refine Tendsto.add ?_ ?_
  · refine (hVc _ (hmem _ le_rfl)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun n ↦ hmem _ (hr n)⟩)
    exact ((NNReal.continuous_coe.prodMk hc).tendsto _).comp hlim
  · have h1 (s : ℝ≥0) (hs : s ≤ P.exit X ω) :
        ∫ v in Ioc 0 s, (Ioc t₀ (P.exit X ω)).indicator
          (fun v ↦ P.running v (fun k ↦ X k v ω) (u v ω)) v ∂timeMeasure
        = ∫ v in Ioc t₀ s, P.running v (fun k ↦ X k v ω) (u v ω) ∂timeMeasure := by
      rw [setIntegral_indicator measurableSet_Ioc]
      congr 2
      ext v
      simp only [mem_inter_iff, mem_Ioc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨zero_le.trans_lt h.1, h.2⟩, h.1, h.2.trans hs⟩⟩
    have h2 : Continuous fun s ↦ ∫ v in Ioc 0 s, (Ioc t₀ (P.exit X ω)).indicator
        (fun v ↦ P.running v (fun k ↦ X k v ω) (u v ω)) v ∂timeMeasure :=
      AdaptedDrift.continuous_driftPath_of_integrableOn (ω := ω)
        (b := fun s ω ↦ (Ioc t₀ (P.exit X ω)).indicator
          (fun v ↦ P.running v (fun k ↦ X k v ω) (u v ω)) s) fun t ↦
        ((integrable_indicator_iff measurableSet_Ioc).2 hR).integrableOn
    have h3 := (h2.tendsto _).comp hlim
    rw [h1 _ le_rfl] at h3
    exact h3.congr fun n ↦ h1 _ (hr n)

variable [Fintype ι] [Fintype J] [DecidableEq ι] {hB : IsBrownianFamily B ℱ μ}
  {V_t : ℝ × (ι → ℝ) → ℝ} {V_x : ι → ℝ × (ι → ℝ) → ℝ} {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

/-- The supermartingale estimate behind the verification theorem, with the shortfalls. -/
private theorem lintegral_reward_add_gap_le (hV : P.IsSupersolution V V_t V_x V_xx U)
    (h : P.IsControlled hB t₀ x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (ht₀ : t₀ < P.horizon) (hx : x ∈ P.domain) (hlow : P.IsLowerBounded μ V t₀ u X) :
    ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∀ ω, 0 ≤ Z ω) ∧ 0 ≤ V ((t₀ : ℝ), x) + ∫ ω, Z ω ∂μ ∧
      ∫⁻ ω, (ENNReal.ofReal (P.reward t₀ u X ω + Z ω) + ∫⁻ s in Ioc t₀ (P.exit X ω),
        ENNReal.ofReal (P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω)) ∂timeMeasure) ∂μ
      ≤ ENNReal.ofReal (V ((t₀ : ℝ), x) + ∫ ω, Z ω ∂μ) := by
  obtain ⟨ρ, G, hG, hρm, hρτ, hρt, hGL, -, hF⟩ := exists_localized_identity hV h hBc
  obtain ⟨Z₀, hZ₀, hlow⟩ := hlow
  have hlt := h.lt_exit ht₀ hx
  -- the value before `t₀` is bounded
  have hVc : ContinuousOn (fun s : ℝ≥0 ↦ V ((s : ℝ), x)) (Icc 0 t₀) :=
    hV.hasC12On.continuousOn.comp (by fun_prop) fun s hs ↦ hV.mem s (hs.2.trans_lt ht₀) x hx
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  let v (n : ℕ) (ω : Ω) : ℝ := V ((min t₀ (ρ n ω) : ℝ≥0), x)
  have hvC (n : ℕ) (ω : Ω) : ‖v n ω‖ ≤ C := hC _ ⟨zero_le, min_le_left _ _⟩
  have hvm (n : ℕ) : Measurable (v n) :=
    (hVc.comp_continuous (f := fun s ↦ min t₀ s) (continuous_const.min continuous_id)
      fun s ↦ ⟨zero_le, min_le_left _ _⟩).measurable.comp (hρm n)
  have hvi (n : ℕ) : Integrable (v n) μ :=
    Integrable.of_bound (hvm n).aestronglyMeasurable C (ae_of_all _ (hvC n))
  let N (n : ℕ) (ω : Ω) : ℝ := ∑ i, ∑ j, localItoMod (hB.filtered j) (hG n i j) P.horizon ω
  have hNi (n : ℕ) : Integrable (N n) μ := integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_localItoMod _ (hBc j) _ (hGL n i j)
  have hN0 (n : ℕ) : ∫ ω, N n ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_localItoMod _ (hBc j) _ (hGL n i j)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_localItoMod _ (hBc j) _ (hGL n i j)]
    exact Finset.sum_eq_zero fun j _ ↦ integral_localItoMod_eq_zero _ (hBc j) _ (hGL n i j)
  let Z (ω : Ω) : ℝ := |Z₀ ω| + C
  have hZi : Integrable Z μ := hZ₀.abs.add (integrable_const C)
  have hZ0 (ω : Ω) : 0 ≤ Z ω := add_nonneg (abs_nonneg _) hC0
  have hlim_v : Tendsto (fun n ↦ ∫ ω, v n ω ∂μ) atTop (𝓝 (V ((t₀ : ℝ), x))) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := v)
      (f := fun _ ↦ V ((t₀ : ℝ), x)) (fun _ ↦ C) (fun n ↦ (hvm n).aestronglyMeasurable)
      (integrable_const C) (fun n ↦ ae_of_all _ (hvC n)) (ae_of_all _ fun ω ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hρt ω t₀ (hlt ω)] with n hn
        simp only [v, min_eq_left hn])
    simpa using this
  let R (r : ℝ≥0) (ω : Ω) : ℝ := V ((r : ℝ), fun k ↦ X k r ω)
    + ∫ s in Ioc t₀ r, P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure
  let Γ (r : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc t₀ r,
    ENNReal.ofReal (P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω)) ∂timeMeasure
  let Φ (n : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (R (ρ n ω) ω + Z ω) + Γ (ρ n ω) ω
  have hΦ (n : ℕ) : (0 ≤ᵐ[μ] fun ω ↦ v n ω + N n ω + Z ω) ∧
      Φ n =ᵐ[μ] fun ω ↦ ENNReal.ofReal (v n ω + N n ω + Z ω) := by
    have key : ∀ᵐ ω ∂μ, 0 ≤ v n ω + N n ω + Z ω ∧
        Φ n ω = ENNReal.ofReal (v n ω + N n ω + Z ω) := by
      filter_upwards [hF n, hlow] with ω h1 h2
      have hg0 : 0 ≤ᵐ[timeMeasure.restrict (Ioc t₀ (ρ n ω))]
          fun s ↦ P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) := by
        filter_upwards [ae_restrict_of_ae (ae_ne (P.exit X ω)), ae_restrict_mem measurableSet_Ioc]
          with s hs hsI
        have hsτ := (hsI.2.trans (hρτ n ω)).lt_of_ne hs
        exact hV.gap_nonneg s (hsτ.trans_le (P.exit_le X ω)) _ (mem_domain_of_lt_exit hsτ) _
      have hR0 : 0 ≤ R (ρ n ω) ω + Z ω := by
        rcases le_total t₀ (ρ n ω) with hle | hle
        · have := h2 _ hle (hρτ n ω)
          simp only [R, Z]
          linarith [le_abs_self (Z₀ ω)]
        · have hXx : (fun k ↦ X k (ρ n ω) ω) = x := funext fun k ↦ h.initial _ hle k ω
          have := (abs_le.1 (hC (ρ n ω) ⟨zero_le, hle⟩)).1
          simp only [R, Z, hXx, Ioc_eq_empty (not_lt.2 hle), setIntegral_empty]
          linarith [abs_nonneg (Z₀ ω)]
      have hg1 : Γ (ρ n ω) ω = ENNReal.ofReal (∫ s in Ioc t₀ (ρ n ω),
          P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure) :=
        (ofReal_integral_eq_lintegral_ofReal h1.1 hg0).symm
      have hg2 := integral_nonneg_of_ae hg0
      have e : R (ρ n ω) ω + Z ω + ∫ s in Ioc t₀ (ρ n ω),
          P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure = v n ω + N n ω + Z ω := by
        have := h1.2
        simp only [R, v, N]
        linarith
      refine ⟨e ▸ add_nonneg hR0 hg2, ?_⟩
      simp only [Φ]
      rw [hg1, ← ENNReal.ofReal_add hR0 hg2, e]
    exact ⟨key.mono fun ω hω ↦ hω.1, key.mono fun ω hω ↦ hω.2⟩
  have hi (n : ℕ) : Integrable (fun ω ↦ v n ω + N n ω + Z ω) μ := ((hvi n).add (hNi n)).add hZi
  have hE (n : ℕ) : ∫ ω, (v n ω + N n ω + Z ω) ∂μ = ∫ ω, v n ω ∂μ + ∫ ω, Z ω ∂μ := by
    refine (integral_add ((hvi n).add (hNi n)) hZi).trans ?_
    refine congrArg (· + _) ((integral_add (hvi n) (hNi n)).trans ?_)
    rw [hN0, add_zero]
  have hlimE : Tendsto (fun n ↦ ∫ ω, v n ω ∂μ + ∫ ω, Z ω ∂μ) atTop
      (𝓝 (V ((t₀ : ℝ), x) + ∫ ω, Z ω ∂μ)) := hlim_v.add_const _
  refine ⟨Z, hZi, hZ0, ge_of_tendsto' hlimE fun n ↦ hE n ▸ integral_nonneg_of_ae (hΦ n).1, ?_⟩
  have hI (n : ℕ) : ∫⁻ ω, Φ n ω ∂μ = ENNReal.ofReal (∫ ω, v n ω ∂μ + ∫ ω, Z ω ∂μ) := by
    rw [lintegral_congr_ae (hΦ n).2, ← ofReal_integral_eq_lintegral_ofReal (hi n) (hΦ n).1, hE]
  refine le_trans ?_ (((lintegral_liminf_le' fun n ↦ (hi n).aestronglyMeasurable.aemeasurable
    |>.ennreal_ofReal.congr (hΦ n).2.symm)).trans (by
      simp only [hI]
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hlimE).liminf_eq.le))
  refine lintegral_mono_ae ?_
  filter_upwards [h.mem_states, h.integrableOn_running] with ω hS hRi
  have hc := h.continuous_state ω
  have h1 := tendsto_value hV.continuousOn hc hS hRi (fun n ↦ hρτ n ω) (hρt ω)
  have hpay : P.reward t₀ u X ω ≤ R (P.exit X ω) ω := by
    have := hV.payoff_le _ (P.exit_le X ω) _ hS (exit_eq_or_notMem hc)
    simp only [reward, R]
    linarith
  -- the end of control is approached from below
  obtain ⟨q, hq, hqI, hqt⟩ := exists_seq_strictMono_tendsto' (hlt ω)
  have hΓ : Γ (P.exit X ω) ω = ⨆ m, Γ (q m) ω := by
    have hU : Ioc t₀ (P.exit X ω) =ᵐ[timeMeasure] ⋃ m, Ioc t₀ (q m) := by
      filter_upwards [ae_ne (P.exit X ω)] with s hs
      refine ⟨fun hsI ↦ ?_, fun hsI ↦ ?_⟩
      · obtain ⟨m, hm⟩ := (hqt.eventually_const_lt (hsI.2.lt_of_ne hs)).exists
        exact mem_iUnion.2 ⟨m, hsI.1, hm.le⟩
      · obtain ⟨m, hm⟩ := mem_iUnion.1 hsI
        exact ⟨hm.1, hm.2.trans (hqI m).2.le⟩
    simp only [Γ]
    rw [Measure.restrict_congr_set hU, setLIntegral_iUnion_of_directed]
    exact (monotone_nat_of_le_succ fun m ↦
      Ioc_subset_Ioc_right (hq.monotone m.le_succ)).directed_le
  refine (add_le_add_left (ENNReal.ofReal_le_ofReal (add_le_add_left hpay (Z ω))) _).trans ?_
  change ENNReal.ofReal (R (P.exit X ω) ω + Z ω) + Γ (P.exit X ω) ω ≤ _
  rw [hΓ, ENNReal.add_iSup]
  refine iSup_le fun m ↦ ?_
  have h2 : Tendsto (fun n ↦ ENNReal.ofReal (R (ρ n ω) ω + Z ω) + Γ (q m) ω) atTop
      (𝓝 (ENNReal.ofReal (R (P.exit X ω) ω + Z ω) + Γ (q m) ω)) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp (h1.add_const (Z ω))).add_const _
  rw [← h2.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hρt ω (q m) (hqI m).2] with n hn
  exact add_le_add_right (lintegral_mono_set (Ioc_subset_Ioc_right hn)) _

/-- The expected reward of an admissible control is less than infinity: its positive part is
integrable. So the controls whose reward is not integrable are those with the expected reward
`-∞`. -/
theorem IsSupersolution.integrable_reward_posPart (hV : P.IsSupersolution V V_t V_x V_xx U)
    (h : P.IsControlled hB t₀ x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (ht₀ : t₀ < P.horizon) (hx : x ∈ P.domain) (hlow : P.IsLowerBounded μ V t₀ u X) :
    Integrable (fun ω ↦ max (P.reward t₀ u X ω) 0) μ := by
  obtain ⟨Z, -, hZ0, -, hle⟩ := lintegral_reward_add_gap_le hV h hBc ht₀ hx hlow
  have hm := h.stronglyMeasurable_reward
  refine ⟨(hm.measurable.max measurable_const).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ (hle.trans_lt ENNReal.ofReal_lt_top)
  refine lintegral_mono fun ω ↦ ?_
  rw [Real.eNorm_of_nonneg (le_max_right _ _), ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left zero_le]
  exact (ENNReal.ofReal_le_ofReal (by linarith [hZ0 ω])).trans le_self_add

/-- **Verification theorem, upper bound.** Let `V` be a supersolution of the
Hamilton–Jacobi–Bellman equation and let the value along the path of an admissible control be
bounded below by an integrable random variable. If its reward is integrable, the expected reward is
at most `V (t₀, x)`, and the expected shortfall of the control over time is at most the
difference. -/
theorem IsSupersolution.lintegral_gap_le (hV : P.IsSupersolution V V_t V_x V_xx U)
    (h : P.IsControlled hB t₀ x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (ht₀ : t₀ < P.horizon) (hx : x ∈ P.domain) (hlow : P.IsLowerBounded μ V t₀ u X)
    (hR : Integrable (P.reward t₀ u X) μ) :
    ∫ ω, P.reward t₀ u X ω ∂μ ≤ V ((t₀ : ℝ), x) ∧
      ∫⁻ ω, ∫⁻ s in Ioc t₀ (P.exit X ω), ENNReal.ofReal
        (P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω)) ∂timeMeasure ∂μ
      ≤ ENNReal.ofReal (V ((t₀ : ℝ), x) - ∫ ω, P.reward t₀ u X ω ∂μ) := by
  obtain ⟨Z, hZ, hZ0, hv0, hle⟩ := lintegral_reward_add_gap_le hV h hBc ht₀ hx hlow
  have hW : Integrable (fun ω ↦ P.reward t₀ u X ω + Z ω) μ := hR.add hZ
  rw [lintegral_add_left' hW.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at hle
  have h1 : ENNReal.ofReal (∫ ω, (P.reward t₀ u X ω + Z ω) ∂μ)
      ≤ ∫⁻ ω, ENNReal.ofReal (P.reward t₀ u X ω + Z ω) ∂μ := by
    have h2 : ∫ ω, (P.reward t₀ u X ω + Z ω) ∂μ ≤ ∫ ω, max (P.reward t₀ u X ω + Z ω) 0 ∂μ :=
      integral_mono hW hW.pos_part fun ω ↦ le_max_left _ _
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal hW.pos_part (ae_of_all _ fun ω ↦ le_max_right _ _)]
    exact lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have h3 := (add_le_add_left h1 _).trans hle
  rw [integral_add hR hZ] at h3
  have h4 : ∫ ω, P.reward t₀ u X ω ∂μ + ∫ ω, Z ω ∂μ ≤ V ((t₀ : ℝ), x) + ∫ ω, Z ω ∂μ :=
    (ENNReal.ofReal_le_ofReal_iff hv0).1 (le_self_add.trans h3)
  refine ⟨by linarith, ?_⟩
  refine (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top h3).trans ?_
  rcases le_total 0 (∫ ω, P.reward t₀ u X ω ∂μ + ∫ ω, Z ω ∂μ) with h5 | h5
  · rw [← ENNReal.ofReal_sub _ h5]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ENNReal.ofReal_of_nonpos h5, tsub_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end UpperBound

/-! ### Optimal controls -/

section Optimal

variable {ι J A : Type*} [MeasurableSpace A] {P : ControlProblem ι J A}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {t₀ : ℝ≥0} {x : ι → ℝ}
  {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ}
variable {U : Set (ℝ × (ι → ℝ))}

variable [Fintype ι] [Fintype J] [DecidableEq ι] {hB : IsBrownianFamily B ℱ μ}
  {V V_t : ℝ × (ι → ℝ) → ℝ} {V_x : ι → ℝ × (ι → ℝ) → ℝ} {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}

/-- **The bound is attained only by maximisers.** If the expected reward of a control equals
`V (t₀, x)`, then along almost every path the control attains the maximum in the
Hamilton–Jacobi–Bellman equation at almost every time until control ends. -/
theorem IsSupersolution.gap_ae_eq_zero (hV : P.IsSupersolution V V_t V_x V_xx U)
    (h : P.IsControlled hB t₀ x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (ht₀ : t₀ < P.horizon) (hx : x ∈ P.domain) (hlow : P.IsLowerBounded μ V t₀ u X)
    (hR : Integrable (P.reward t₀ u X) μ)
    (heq : ∫ ω, P.reward t₀ u X ω ∂μ = V ((t₀ : ℝ), x)) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc t₀ (P.exit X ω)),
      P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) = 0 := by
  have h0 := (hV.lintegral_gap_le h hBc ht₀ hx hlow hR).2
  rw [heq, sub_self, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h0
  -- a jointly measurable version of the shortfall
  let g (p : ℝ≥0 × Ω) : ℝ := P.gap (U.indicator V_t) (fun i ↦ U.indicator (V_x i))
    (fun i k ↦ U.indicator (V_xx i k)) p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)
  have hj := h.measurable_joint
  have hg : Measurable g := by
    refine Measurable.mono (ma := ℱ.predictable) ?_ ℱ.predictable_le_prod le_rfl
    have m1 := h.measurable_along hV.isOpen hV.hasC12On.continuousOn_time
    have m2 (i : ι) := h.measurable_along hV.isOpen (hV.hasC12On.continuousOn_space i)
    have m3 (i k : ι) := h.measurable_along hV.isOpen (hV.hasC12On.continuousOn_space_space i k)
    have m4 (i : ι) := (P.measurable_drift i).comp hj
    have m5 (i : ι) (j : J) := (P.measurable_noise i j).comp hj
    have m6 := P.measurable_running.comp hj
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (m1.add (((Finset.measurable_fun_sum _ fun i _ ↦ (m2 i).mul (m4 i)).add
      (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _
        fun k _ ↦ (m3 i k).mul (Finset.measurable_fun_sum _ fun m _ ↦
          (m5 i m).mul (m5 k m))))).add m6)).neg
  have hge {ω : Ω} {s : ℝ≥0} (hs : s < P.exit X ω) :
      g (s, ω) = P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) := by
    have hU := hV.mem s (hs.trans_le (P.exit_le X ω)) _ (mem_domain_of_lt_exit hs)
    simp only [g, gap, hamiltonian, indicator_of_mem hU]
  have hae (ω : Ω) : ∀ᵐ s ∂timeMeasure.restrict (Ioc t₀ (P.exit X ω)), s < P.exit X ω := by
    filter_upwards [ae_restrict_of_ae (ae_ne (P.exit X ω)), ae_restrict_mem measurableSet_Ioc]
      with s hs hsI using hsI.2.lt_of_ne hs
  have hτ := h.measurable_exit
  let S : Set (Ω × ℝ≥0) := {p | t₀ < p.2 ∧ p.2 ≤ P.exit X p.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hτ.comp measurable_fst))
  have hEq (ω : Ω) : ∫⁻ s in Ioc t₀ (P.exit X ω), ENNReal.ofReal
      (P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω)) ∂timeMeasure
      = ∫⁻ s, S.indicator (fun p ↦ ENNReal.ofReal (g (p.2, p.1))) (ω, s) ∂timeMeasure := by
    refine (lintegral_congr_ae ((hae ω).mono fun s hs ↦
      congrArg ENNReal.ofReal (hge hs).symm)).trans ?_
    rw [← lintegral_indicator measurableSet_Ioc]
    rfl
  simp only [hEq] at h0
  have hm : Measurable (S.indicator fun p : Ω × ℝ≥0 ↦ ENNReal.ofReal (g (p.2, p.1))) :=
    (hg.comp measurable_swap).ennreal_ofReal.indicator hS
  filter_upwards [(lintegral_eq_zero_iff hm.lintegral_prod_right').1 h0] with ω hω
  have h1 := (lintegral_eq_zero_iff (hm.comp measurable_prodMk_left)).1 hω
  filter_upwards [ae_restrict_of_ae h1, hae ω, ae_restrict_mem measurableSet_Ioc] with s hs hsτ hsI
  have h2 : ENNReal.ofReal (g (s, ω)) = 0 := by
    have : (ω, s) ∈ S := hsI
    simpa [Function.comp, indicator_of_mem this] using hs
  refine le_antisymm (hge hsτ ▸ ENNReal.ofReal_eq_zero.1 h2) ?_
  exact hV.gap_nonneg s (hsτ.trans_le (P.exit_le X ω)) _ (mem_domain_of_lt_exit hsτ) _

/-- **Verification theorem, attainment.** Let an admissible control attain the maximum in the
Hamilton–Jacobi–Bellman equation at almost every time along almost every path, let `V` be the
payoff where control ends, and let the integrands `∂ᵢV(s, X_s) noise^{ij}` of the stochastic
integral be in `L²(dt ⊗ P)` until control ends, so that this integral is a martingale. Then the
reward is integrable and its expectation is `V (t₀, x)`. No lower bound is asked. -/
theorem IsSupersolution.integral_reward_eq (hV : P.IsSupersolution V V_t V_x V_xx U)
    (h : P.IsControlled hB t₀ x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (ht₀ : t₀ < P.horizon) (hx : x ∈ P.domain)
    (hgap : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc t₀ (P.exit X ω)),
      P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) = 0)
    (hpay : ∀ᵐ ω ∂μ, P.payoff (P.exit X ω) (fun k ↦ X k (P.exit X ω) ω)
      = V ((P.exit X ω : ℝ), fun k ↦ X k (P.exit X ω) ω))
    (hL2 : ∀ i j, ∫⁻ ω, ∫⁻ s in Ioc t₀ (P.exit X ω), ENNReal.ofReal
      ((V_x i ((s : ℝ), fun k ↦ X k s ω) * P.noise i j s (fun k ↦ X k s ω) (u s ω)) ^ 2)
      ∂timeMeasure ∂μ < ∞) :
    Integrable (P.reward t₀ u X) μ ∧ ∫ ω, P.reward t₀ u X ω ∂μ = V ((t₀ : ℝ), x) := by
  obtain ⟨ρ, G, hG, hρm, hρτ, hρt, hGL, hGe, hF⟩ := exists_localized_identity hV h hBc
  have hlt := h.lt_exit ht₀ hx
  have hj := h.measurable_joint
  let T := P.horizon
  -- the limit integrand
  let S : Set (ℝ≥0 × Ω) := {p | t₀ < p.1} ∩ stochIcc 0 fun ω ↦ (P.exit X ω : WithTop ℝ≥0)
  have hS : MeasurableSet[ℱ.predictable] S :=
    (WienerIntegralIto.measurable_fst_predictable ℱ measurableSet_Ioi).inter
      (measurableSet_stochIcc_zero h.isStop_exit.isStoppingTime)
  have hSi {s : ℝ≥0} {ω : Ω} : (s, ω) ∈ S ↔ t₀ < s ∧ s ≤ P.exit X ω :=
    and_congr_right fun _ ↦ mem_stochIcc_zero_coe
  let g (q : ι × J) (s : ℝ≥0) (ω : Ω) : ℝ := S.indicator (fun p : ℝ≥0 × Ω ↦
    U.indicator (V_x q.1) ((p.1 : ℝ), fun k ↦ X k p.1 p.2)
      * P.noise q.1 q.2 p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) (s, ω)
  have hgp (q : ι × J) : IsStronglyPredictable ℱ (g q) := by
    have m1 := h.measurable_along hV.isOpen (hV.hasC12On.continuousOn_space q.1)
    have m2 := (P.measurable_noise q.1 q.2).comp hj
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact ((m1.mul m2).indicator hS).stronglyMeasurable
  have hge (q : ι × J) {s : ℝ≥0} {ω : Ω} (h1 : t₀ < s) (h2 : s < P.exit X ω) : g q s ω
      = V_x q.1 ((s : ℝ), fun k ↦ X k s ω) * P.noise q.1 q.2 s (fun k ↦ X k s ω) (u s ω) := by
    have hU := hV.mem s (h2.trans_le (P.exit_le X ω)) _ (mem_domain_of_lt_exit h2)
    have hSm : (s, ω) ∈ S := hSi.2 ⟨h1, h2.le⟩
    simp only [g, indicator_of_mem hSm, indicator_of_mem hU]
  have hg0 (q : ι × J) {s : ℝ≥0} {ω : Ω} (h1 : ¬(t₀ < s ∧ s ≤ P.exit X ω)) : g q s ω = 0 :=
    indicator_of_notMem (mt hSi.1 h1) _
  have hgL (q : ι × J) : MemLp (Function.uncurry (g q)) 2 (trimMeasureT (μ := μ) T ℱ) := by
    have hm : Measurable (Function.uncurry (g q)) :=
      (hgp q).measurable.mono ℱ.predictable_le_prod le_rfl
    refine (memLp_two_iff_integrable_sq (hgp q).aestronglyMeasurable).2 ?_
    refine Integrable.trim _ ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
      ((hgp q).measurable.pow_const 2).stronglyMeasurable
    rw [HasFiniteIntegral, lintegral_prod_symm _ (hm.pow_const 2).eNorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (hL2 q.1 q.2)
    rw [← lintegral_indicator measurableSet_Ioc]
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_ne (P.exit X ω)] with s hs
    change ‖g q s ω ^ 2‖ₑ ≤ _
    by_cases hsI : t₀ < s ∧ s ≤ P.exit X ω
    · rw [indicator_of_mem (show s ∈ Ioc t₀ (P.exit X ω) from hsI), hge q hsI.1 (hsI.2.lt_of_ne hs),
        Real.eNorm_of_nonneg (sq_nonneg _)]
    · rw [hg0 q hsI]
      simp
  have hGg : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∀ n (q : ι × J), G n q.1 q.2 s ω
      = if t₀ < s ∧ s ≤ ρ n ω then g q s ω else 0 := by
    filter_upwards [hGe] with ω hω
    filter_upwards [hω, ae_restrict_of_ae (ae_ne (P.exit X ω))] with s hs hsτ n q
    rw [hs n q.1 q.2]
    by_cases h1 : t₀ < s ∧ s ≤ ρ n ω
    · rw [ite_eq_left h1, ite_eq_left h1, hge q h1.1 ((h1.2.trans (hρτ n ω)).lt_of_ne hsτ)]
    · rw [ite_eq_right h1, ite_eq_right h1]
  obtain ⟨I, hI, hI0, ns, hns, hlim⟩ := exists_subseq_tendsto_sum_localItoMod (κ := ι × J)
    (W := fun q ↦ B q.2) (fun q ↦ hB.filtered q.2) (fun q ↦ hBc q.2)
    (σ := fun q n ↦ G n q.1 q.2) (σ₀ := g) (G := fun q s ω ↦ |g q s ω|)
    (fun q n ↦ hG n q.1 q.2) hgp (fun q ↦ (hgL q).abs) (fun q n ↦ by
      refine ae_trimMeasureT_of_ae_ae (S := {p | |G n q.1 q.2 p.1 p.2| ≤ |g q p.1 p.2|}) ?_ ?_
      · have m1 := (hG n q.1 q.2).predictable.measurable
        have m2 := (hgp q).measurable
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact measurableSet_le (continuous_abs.measurable.comp m1)
          (continuous_abs.measurable.comp m2)
      · filter_upwards [hGg] with ω hω
        filter_upwards [hω] with s hs
        rw [hs n q]
        split_ifs
        · exact le_rfl
        · simp)
    fun q ↦ by
      filter_upwards [hGg] with ω hω
      filter_upwards [hω, ae_restrict_of_ae (ae_ne (P.exit X ω))] with s hs hsτ
      simp only [hs]
      by_cases h1 : t₀ < s ∧ s ≤ P.exit X ω
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hρt ω s (h1.2.lt_of_ne hsτ)] with n hn
        rw [ite_eq_left ⟨h1.1, hn⟩]
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        rw [hg0 q h1, ite_self]
  -- the limit is the reward minus the initial value
  have hIe : P.reward t₀ u X =ᵐ[μ] fun ω ↦ I ω + V ((t₀ : ℝ), x) := by
    filter_upwards [hlim, ae_all_iff.2 hF, h.mem_states, h.integrableOn_running, hgap, hpay]
      with ω h1 h2 h3 h4 h5 h6
    have h7 := (tendsto_value hV.continuousOn (h.continuous_state ω) h3 h4 (fun n ↦ hρτ n ω)
      (hρt ω)).comp hns.tendsto_atTop
    have h8 : P.reward t₀ u X ω = V ((P.exit X ω : ℝ), fun k ↦ X k (P.exit X ω) ω)
        + ∫ s in Ioc t₀ (P.exit X ω), P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure := by
      rw [reward, h6, add_comm]
    rw [h8]
    refine tendsto_nhds_unique h7 ((h1.add_const (V ((t₀ : ℝ), x))).congr' ?_)
    filter_upwards [hns.tendsto_atTop.eventually (hρt ω t₀ (hlt ω))] with n hn
    have h9 := (h2 (ns n)).2
    have h10 : ∫ s in Ioc t₀ (ρ (ns n) ω), P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω)
        ∂timeMeasure = 0 := by
      refine integral_eq_zero_of_ae ?_
      exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (hρτ _ ω)) le_rfl) h5
    rw [h10, add_zero, min_eq_left hn] at h9
    rw [Function.comp_apply, h9, Fintype.sum_prod_type, add_comm]
  refine ⟨(hI.add (integrable_const _)).congr hIe.symm, ?_⟩
  rw [integral_congr_ae hIe, integral_add hI (integrable_const _), hI0]
  simp

/-- **Verification theorem.** Let `V` be a classical supersolution of the Hamilton–Jacobi–Bellman
equation, in particular a solution, and let `𝒜` be a class of controls with their state processes
along which the value has an integrable lower bound. If one of them, `(u, X)`, attains the maximum
in the equation along its path, collects the payoff `V` where control ends, and makes the stochastic
integral a martingale, then `V (t₀, x)` is the greatest expected reward over the class: `V (t₀, x)`
is the value over the class `𝒜`, and `u` is optimal. The largest class is all controls with
`IsControlled` and `IsLowerBounded`. A control with a reward that is not integrable has the expected
reward `-∞`, by `IsSupersolution.integrable_reward_posPart`. -/
theorem IsSupersolution.isGreatest (hV : P.IsSupersolution V V_t V_x V_xx U)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (ht₀ : t₀ < P.horizon) (hx : x ∈ P.domain)
    {𝒜 : (ℝ≥0 → Ω → A) → (ι → ℝ≥0 → Ω → ℝ) → Prop}
    (h𝒜 : ∀ u X, 𝒜 u X → P.IsControlled hB t₀ x u X ∧ P.IsLowerBounded μ V t₀ u X)
    (hu : 𝒜 u X)
    (hgap : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc t₀ (P.exit X ω)),
      P.gap V_t V_x V_xx s (fun k ↦ X k s ω) (u s ω) = 0)
    (hpay : ∀ᵐ ω ∂μ, P.payoff (P.exit X ω) (fun k ↦ X k (P.exit X ω) ω)
      = V ((P.exit X ω : ℝ), fun k ↦ X k (P.exit X ω) ω))
    (hL2 : ∀ i j, ∫⁻ ω, ∫⁻ s in Ioc t₀ (P.exit X ω), ENNReal.ofReal
      ((V_x i ((s : ℝ), fun k ↦ X k s ω) * P.noise i j s (fun k ↦ X k s ω) (u s ω)) ^ 2)
      ∂timeMeasure ∂μ < ∞) :
    IsGreatest {r | ∃ v Y, 𝒜 v Y ∧ Integrable (P.reward t₀ v Y) μ
      ∧ r = ∫ ω, P.reward t₀ v Y ω ∂μ} (V ((t₀ : ℝ), x)) := by
  obtain ⟨h1, h2⟩ := hV.integral_reward_eq (h𝒜 u X hu).1 hBc ht₀ hx hgap hpay hL2
  refine ⟨⟨u, X, hu, h1, h2.symm⟩, ?_⟩
  rintro r ⟨v, Y, hv, hR, rfl⟩
  exact (hV.lintegral_gap_le (h𝒜 v Y hv).1 hBc ht₀ hx (h𝒜 v Y hv).2 hR).1

omit [Fintype ι] [DecidableEq ι] in
/-- If the value and the running reward are bounded below, every admissible control has a value with
an integrable lower bound. -/
theorem IsControlled.isLowerBounded (h : P.IsControlled hB t₀ x u X) {c : ℝ}
    (hV : ∀ t ≤ P.horizon, ∀ y ∈ P.states, -c ≤ V ((t : ℝ), y))
    (hr : ∀ t y a, -c ≤ P.running t y a) : P.IsLowerBounded μ V t₀ u X := by
  refine ⟨fun _ ↦ c + |c| * P.horizon, integrable_const _, ?_⟩
  filter_upwards [h.mem_states, h.integrableOn_running] with ω hS hR t ht₀ ht
  have hy : (fun k ↦ X k t ω) ∈ P.states := by
    rcases ht.lt_or_eq with h1 | h1
    · exact P.domain_subset (mem_domain_of_lt_exit h1)
    · rw [h1]; exact hS
  have h1 := hV t (ht.trans (P.exit_le X ω)) _ hy
  have hfin : timeMeasure (Ioc t₀ t) ≠ ∞ := by
    rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top
  have h2 : ∫ _ in Ioc t₀ t, -|c| ∂timeMeasure
      ≤ ∫ s in Ioc t₀ t, P.running s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure :=
    integral_mono (integrableOn_const hfin) (hR.mono_set (Ioc_subset_Ioc_right ht)) fun s ↦
      (neg_le_neg (le_abs_self c)).trans (hr s _ _)
  rw [setIntegral_const, Measure.real, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 ht₀)), smul_eq_mul] at h2
  have h3 : ((t : ℝ) - t₀) * |c| ≤ |c| * P.horizon := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have := NNReal.coe_le_coe.2 (ht.trans (P.exit_le X ω))
    linarith [t₀.coe_nonneg]
  linarith

end Optimal

end ControlProblem

end MathFinLib.StochasticControl
