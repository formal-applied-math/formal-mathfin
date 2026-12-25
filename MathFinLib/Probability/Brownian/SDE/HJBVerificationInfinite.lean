/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.SemianalyticIntegral
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential
public import MathFinLib.Probability.Brownian.SDE.HJBVerification

/-!
# The verification theorem on an infinite horizon

A controlled diffusion runs until its state leaves an open domain, or for ever. It earns a running
reward, and a payoff if it leaves the domain. This module extends the verification theorem of
`Probability/Brownian/SDE/HJBVerification` to this case. The control problem is the same object
`ControlProblem`; a control for the infinite horizon is a control for every finite one
(`ControlProblem.IsPerpetualControl`), and the field `horizon` plays no role. As there, the state
starts in the domain and the Brownian motions have continuous paths.

The expected reward is a number in `[-∞, ∞]` (`ControlProblem.expectedReward`), so the upper bound
asks for no integrability of the reward. What replaces the terminal condition is the *transversality
condition* on the value along the path (`ControlProblem.IsTransversal`): its negative part for the
upper bound, its positive part for the lower bound. For each `T` the values at the stopping times up
to `T` and the exit are uniformly integrable, and the mean over the paths that are still in the
domain at the time `T` has the lower limit `0` for `T → ∞`. Without the second half the upper bound
is false: if nothing is discounted and the state never leaves the domain, a supersolution minus a
constant is a supersolution.

Discounted rewards and the stationary equation are in `HJBVerificationDiscounted`.

For the proof the state is stopped when it leaves compact parts of the domain, where the value is
bounded and the theorem for a finite horizon applies. Then the compact parts exhaust the domain, and
the horizon tends to infinity. The lower bound is the upper bound for `-V` and the problem with the
opposite rewards.

Both bounds are also stated for a single control. They ask for the equation, or an inequality, along
the path of this control only, so they give the value of a control that is not optimal
(`ControlProblem.IsPerpetualControl.expectedReward_eq`).

`IsTransversal` is a hypothesis that has to be checked in an application. The library does this for
a function that is bounded and tends to `0` in time, and nowhere for an unbounded one, apart from
the negative part of a nonnegative value.

## Main definitions

* `ControlProblem.withHorizon`: the problem with another horizon.
* `ControlProblem.lifetime`, `ControlProblem.activeSet`: the exit from the domain, `⊤` if there is
  none, and the times and outcomes before it.
* `ControlProblem.expectedReward`: the expected reward on the infinite horizon.
* `ControlProblem.IsPerpetualControl`: a control with its state for all times.
* `ControlProblem.IsTransversal`: the transversality condition.
* `ControlProblem.IsPerpetualSupersolution`: a classical supersolution of the equation on the
  infinite horizon.

## Main results

* `ControlProblem.IsPerpetualControl.of_hasItoDifferential`: a process with the right Itô
  differential is the state of a control.
* `ControlProblem.IsPerpetualControl.expectedReward_eq`: the value of a given control, with the two
  bounds `ControlProblem.IsPerpetualControl.expectedReward_add_lintegral_gap_le` and
  `ControlProblem.IsPerpetualControl.le_expectedReward`.
* `ControlProblem.IsPerpetualSupersolution.isGreatest`: the verification theorem.
* `ControlProblem.IsPerpetualSupersolution.expectedReward_add_lintegral_gap_le`: the upper bound,
  with the shortfall.
* `ControlProblem.IsPerpetualSupersolution.gap_ae_eq_zero`: an optimal control attains the maximum.
* `ControlProblem.IsPerpetualSupersolution.le_expectedReward`: the lower bound.
* `ControlProblem.expectedReward_eq_integral`: for an integrable reward the expected reward is the
  mean of the reward along the path.
* `ControlProblem.IsPerpetualControl.isTransversal_of_dominated`: the transversality condition from
  an integrable bound up to each time and the decay of the mean at the time `T`.
* `ControlProblem.IsPerpetualControl.isTransversal`: a function that is bounded and tends to `0` in
  time satisfies the transversality condition along every admissible path.

## References

* [H. Pham, *Continuous-time Stochastic Control and Optimization with Financial
  Applications*][Pham2009], Chapter 3

## Tags

stochastic control, Hamilton–Jacobi–Bellman equation, verification theorem, infinite horizon,
transversality condition, MSC 49L20, MSC 60H30, JEL C61
-/

@[expose] public section

noncomputable section
namespace MathFinLib.StochasticControl

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.CommonIto
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal

namespace ControlProblem

section Definitions

variable {ι J A : Type*} [MeasurableSpace A] (P : ControlProblem ι J A)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The same problem with the horizon `T`. -/
def withHorizon (T : ℝ≥0) : ControlProblem ι J A := { P with horizon := T }

/-- The time at which the state leaves the domain, `⊤` if it never does. -/
def lifetime (X : ι → ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω i ↦ X i t ω) P.domainᶜ 0

/-- The times and outcomes at which the state is controlled: after `t₀` and before it leaves the
domain. -/
def activeSet (t₀ : ℝ≥0) (X : ι → ℝ≥0 → Ω → ℝ) : Set (ℝ≥0 × Ω) :=
  {p | t₀ < p.1 ∧ (p.1 : WithTop ℝ≥0) < P.lifetime X p.2}

/-- The running reward of the control `u` with the state process `X` at a time and an outcome: it is
collected after `t₀` and as long as the state has not left the domain. -/
def runningReward (t₀ : ℝ≥0) (u : ℝ≥0 → Ω → A) (X : ι → ℝ≥0 → Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  (P.activeSet t₀ X).indicator fun p ↦ P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)

/-- The value of a function of time and state when the state leaves the domain, `0` if it never
does. -/
def atExit (g : ℝ × (ι → ℝ) → ℝ) (X : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (P.lifetime X ω).recTopCoe 0 fun τ : ℝ≥0 ↦ g ((τ : ℝ), fun k ↦ X k τ ω)

/-- The payoff that is collected when the state leaves the domain, `0` if it never does. -/
def exitReward (X : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (P.lifetime X ω).recTopCoe 0 fun τ : ℝ≥0 ↦ P.payoff τ fun k ↦ X k τ ω

/-- **The expected reward on the infinite horizon**, with values in `[-∞, ∞]`: the mean of the
running reward until the state leaves the domain plus the mean of the payoff at that time. It is
`-∞` if one of the two has a negative part with an infinite mean. -/
def expectedReward (μ : Measure Ω) (t₀ : ℝ≥0) (u : ℝ≥0 → Ω → A) (X : ι → ℝ≥0 → Ω → ℝ) : EReal :=
  erealIntegral (timeMeasure.prod μ) (fun p ↦ (P.runningReward t₀ u X p : EReal))
    + erealIntegral μ fun ω ↦ (P.exitReward X ω : EReal)

/-- `X` is the state under the predictable control `u` from `x` at the time `t₀` on, up to every
finite horizon. -/
def IsPerpetualControl [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} (hB : IsBrownianFamily B ℱ μ) (t₀ : ℝ≥0)
    (x : ι → ℝ) (u : ℝ≥0 → Ω → A) (X : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T, (P.withHorizon T).IsControlled hB t₀ x u X

/-- **The transversality condition** for a function `Y ≥ 0` of time and state along the path `X`.
For each `T` the variables `Y (σ, X_σ)`, `σ` ranging over the stopping times from `t₀` up to `T` and
the exit from the domain, are uniformly integrable. On the event that the state is still in the
domain at the time `T`, the mean of `Y (T, X_T)` has the lower limit `0` for `T → ∞`. -/
structure IsTransversal (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (Y : ℝ × (ι → ℝ) → ℝ) (t₀ : ℝ≥0)
    (X : ι → ℝ≥0 → Ω → ℝ) : Prop where
  uniformIntegrable : ∀ T : ℝ≥0, UniformIntegrable
    (fun (σ : {σ : Ω → ℝ≥0 // IsStop ℱ σ ∧
      ∀ ω, t₀ ≤ σ ω ∧ σ ω ≤ (P.withHorizon T).exit X ω}) ω ↦
        Y ((σ.1 ω : ℝ), fun k ↦ X k (σ.1 ω) ω)) 1 μ
  liminf_eq_zero : liminf (fun T : ℝ≥0 ↦ ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < P.lifetime X ω},
    ENNReal.ofReal (Y ((T : ℝ), fun k ↦ X k T ω)) ∂μ) atTop = 0

section Equation

variable [Fintype ι] [Fintype J] [DecidableEq ι]

/-- `V` is a classical supersolution of the Hamilton–Jacobi–Bellman equation on the infinite
horizon. It is of class `C^{1,2}` on an open set `U` that contains the domain at each time, and
continuous on `[0, ∞) × states`; in the domain `∂ₜV + hamiltonian a ≤ 0` for every control `a`, and
`V` is at least the payoff outside of the domain. -/
structure IsPerpetualSupersolution (V V_t : ℝ × (ι → ℝ) → ℝ) (V_x : ι → ℝ × (ι → ℝ) → ℝ)
    (V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ) (U : Set (ℝ × (ι → ℝ))) : Prop where
  isOpen : IsOpen U
  mem : ∀ t : ℝ≥0, ∀ x ∈ P.domain, ((t : ℝ), x) ∈ U
  hasC12On : HasC12On V V_t V_x V_xx U
  continuousOn : ContinuousOn V (Ici 0 ×ˢ P.states)
  gap_nonneg : ∀ t : ℝ≥0, ∀ x ∈ P.domain, ∀ a, 0 ≤ P.gap V_t V_x V_xx t x a
  payoff_le : ∀ t : ℝ≥0, ∀ x ∈ P.states, x ∉ P.domain → P.payoff t x ≤ V (t, x)

end Equation

end Definitions

/-! ### The estimate on a compact part of the domain -/

section Local

variable {ι J A : Type*} [MeasurableSpace A] {P : ControlProblem ι J A}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

omit mΩ in
/-- The times after `t₀` and before `τ`. -/
private def between (t₀ : ℝ≥0) (τ : Ω → ℝ≥0) : Set (ℝ≥0 × Ω) := {p | t₀ < p.1 ∧ p.1 < τ p.2}

private theorem measurableSet_between (t₀ : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    MeasurableSet (between t₀ τ) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst (hτ.comp measurable_snd))

private theorem measurable_lintegral_Ioc (t₀ : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    {F : ℝ≥0 × Ω → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω ↦ ∫⁻ s in Ioc t₀ (τ ω), F (s, ω) ∂timeMeasure := by
  have hS : MeasurableSet {p : ℝ≥0 × Ω | t₀ < p.1 ∧ p.1 ≤ τ p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hτ.comp measurable_snd))
  have h (ω : Ω) : ∫⁻ s in Ioc t₀ (τ ω), F (s, ω) ∂timeMeasure
      = ∫⁻ s, {p : ℝ≥0 × Ω | t₀ < p.1 ∧ p.1 ≤ τ p.2}.indicator F (s, ω) ∂timeMeasure := by
    rw [← lintegral_indicator measurableSet_Ioc]
    rfl
  simp only [h]
  exact (hF.indicator hS).lintegral_prod_left'

/-- Tonelli's theorem for the times after `t₀` and before `τ`. -/
private theorem lintegral_between [SFinite μ] (t₀ : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : Measurable τ)
    {F F' : ℝ≥0 × Ω → ℝ≥0∞} (hF : Measurable F) (hFF : ∀ p ∈ between t₀ τ, F' p = F p) :
    ∫⁻ p in between t₀ τ, F' p ∂(timeMeasure.prod μ)
      = ∫⁻ ω, ∫⁻ s in Ioc t₀ (τ ω), F' (s, ω) ∂timeMeasure ∂μ := by
  have hS := measurableSet_between t₀ hτ
  rw [setLIntegral_congr_fun hS hFF, ← lintegral_indicator hS,
    lintegral_prod_symm' _ (hF.indicator hS)]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [timeMeasure.ae_ne (τ ω)] with s hs
  by_cases h : t₀ < s ∧ s ≤ τ ω
  · rw [indicator_of_mem (show s ∈ Ioc t₀ (τ ω) from h),
      indicator_of_mem (show (s, ω) ∈ between t₀ τ from ⟨h.1, h.2.lt_of_ne hs⟩),
      hFF _ ⟨h.1, h.2.lt_of_ne hs⟩]
  · rw [indicator_of_notMem (show s ∉ Ioc t₀ (τ ω) from h),
      indicator_of_notMem (show (s, ω) ∉ between t₀ τ from fun h' ↦ h ⟨h'.1, h'.2.le⟩)]

/-- The balance of a control with the running reward `f` and the shortfall `g`: the mean of the
value `W` at the end plus the rewards collected on `S` plus the shortfalls is at most `v`. All
negative parts are on the other side, so that both sides are sums in `[0, ∞]`. -/
private def Balanced (μ : Measure Ω) (v : ℝ) (f g : ℝ≥0 × Ω → ℝ) (S : Set (ℝ≥0 × Ω)) (W : Ω → ℝ) :
    Prop :=
  ENNReal.ofReal (-v) + ∫⁻ p in S, ENNReal.ofReal (f p) ∂(timeMeasure.prod μ)
      + ∫⁻ p in S, ENNReal.ofReal (g p) ∂(timeMeasure.prod μ) + ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ
    ≤ ENNReal.ofReal v + ∫⁻ p in S, ENNReal.ofReal (-f p) ∂(timeMeasure.prod μ)
      + ∫⁻ ω, ENNReal.ofReal (-W ω) ∂μ

/-- The balance passes to the limit: monotone convergence for the rewards, Fatou's lemma for the
positive part of the value at the end, and convergence of its negative part. -/
private theorem Balanced.of_tendsto {v : ℝ} {f g : ℝ≥0 × Ω → ℝ} {S : ℕ → Set (ℝ≥0 × Ω)}
    {S' : Set (ℝ≥0 × Ω)} {W : ℕ → Ω → ℝ} {W' : Ω → ℝ} {r : ℕ → ℝ≥0∞}
    (h : ∀ n, Balanced μ v f g (S n) (W n)) (hS : ∀ n, S n ⊆ S')
    (hS' : ∀ p ∈ S', ∀ᶠ n in atTop, p ∈ S n) (hWm : ∀ n, AEMeasurable (W n) μ)
    (hW : ∀ᵐ ω ∂μ, ENNReal.ofReal (W' ω) ≤ liminf (fun n ↦ ENNReal.ofReal (W n ω)) atTop)
    (hr : ∀ n, ∫⁻ ω, ENNReal.ofReal (-W n ω) ∂μ ≤ r n)
    (hr' : Tendsto r atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (-W' ω) ∂μ))) : Balanced μ v f g S' W' := by
  let I (m : ℕ) : Set (ℝ≥0 × Ω) := {p | ∀ n, m ≤ n → p ∈ S n}
  have hIm : Monotone I := fun m m' hm p hp n hn ↦ hp n (hm.trans hn)
  have hIS : ⋃ m, I m = S' := by
    refine Subset.antisymm (iUnion_subset fun m p hp ↦ hS m (hp m le_rfl)) fun p hp ↦ ?_
    exact mem_iUnion.2 (eventually_atTop.1 (hS' p hp))
  have hlim (F : ℝ≥0 × Ω → ℝ≥0∞) : Tendsto (fun m ↦ ∫⁻ p in I m, F p ∂(timeMeasure.prod μ)) atTop
      (𝓝 (∫⁻ p in S', F p ∂(timeMeasure.prod μ))) := by
    rw [← hIS, setLIntegral_iUnion_of_directed F hIm.directed_le]
    exact tendsto_atTop_iSup fun m m' hm ↦ lintegral_mono_set (hIm hm)
  refine le_of_tendsto' (((tendsto_const_nhds.add (hlim _)).add (hlim _)).add_const _) fun m ↦ ?_
  have hF : ∫⁻ ω, ENNReal.ofReal (W' ω) ∂μ
      ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (W n ω) ∂μ) atTop :=
    (lintegral_mono_ae hW).trans (lintegral_liminf_le' fun n ↦ (hWm n).ennreal_ofReal)
  refine (add_le_add_right hF _).trans ?_
  rw [← liminf_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine (liminf_le_liminf ?_).trans (tendsto_const_nhds.add hr').liminf_eq.le
  filter_upwards [eventually_ge_atTop m] with n hn
  have hI : I m ⊆ S n := fun p hp ↦ hp n hn
  refine le_trans ?_ ((h n).trans ?_)
  · gcongr
  · exact add_le_add (add_le_add_right (lintegral_mono_set (hS n)) _) (hr n)

/-- A smaller value at the end and a smaller shortfall keep the balance. -/
private theorem Balanced.mono {v : ℝ} {f f' g g' : ℝ≥0 × Ω → ℝ} {S : Set (ℝ≥0 × Ω)} {W W' : Ω → ℝ}
    (h : Balanced μ v f g S W) (hf : ∀ᵐ p ∂(timeMeasure.prod μ).restrict S, f p = f' p)
    (hg : ∀ᵐ p ∂(timeMeasure.prod μ).restrict S, g' p ≤ g p) (hW : ∀ᵐ ω ∂μ, W' ω ≤ W ω) :
    Balanced μ v f' g' S W' := by
  rw [Balanced, ← lintegral_congr_ae (hf.mono fun p hp ↦ congrArg ENNReal.ofReal hp),
    ← lintegral_congr_ae (hf.mono fun p hp ↦ congrArg (fun r ↦ ENNReal.ofReal (-r)) hp)]
  refine le_trans ?_ (h.trans ?_)
  · exact add_le_add (add_le_add_right (lintegral_mono_ae (hg.mono fun p hp ↦
      ENNReal.ofReal_le_ofReal hp)) _)
        (lintegral_mono_ae (hW.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω))
  · exact add_le_add_right (lintegral_mono_ae (hW.mono fun ω hω ↦
      ENNReal.ofReal_le_ofReal (neg_le_neg hω))) _

/-- The balance from an inequality between finite integrals, with the mean reward `I`. -/
private theorem Balanced.of_real {v I : ℝ} {f g : ℝ≥0 × Ω → ℝ} {S : Set (ℝ≥0 × Ω)} {W : Ω → ℝ}
    (hA : ∫⁻ p in S, ENNReal.ofReal (f p) ∂(timeMeasure.prod μ) ≠ ∞)
    (hB : ∫⁻ p in S, ENNReal.ofReal (-f p) ∂(timeMeasure.prod μ) ≠ ∞) (hW : Integrable W μ)
    (hI : I = (∫⁻ p in S, ENNReal.ofReal (f p) ∂(timeMeasure.prod μ)).toReal
      - (∫⁻ p in S, ENNReal.ofReal (-f p) ∂(timeMeasure.prod μ)).toReal + ∫ ω, W ω ∂μ) (hv : I ≤ v)
    (hG : ∫⁻ p in S, ENNReal.ofReal (g p) ∂(timeMeasure.prod μ) ≤ ENNReal.ofReal (v - I)) :
    Balanced μ v f g S W := by
  have hC : ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ ≠ ∞ := hW.lintegral_lt_top.ne
  have hD : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂μ ≠ ∞ := hW.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hW] at hI
  rw [Balanced]
  generalize ∫⁻ p in S, ENNReal.ofReal (f p) ∂(timeMeasure.prod μ) = A at *
  generalize ∫⁻ p in S, ENNReal.ofReal (-f p) ∂(timeMeasure.prod μ) = B at *
  generalize ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ = C at *
  generalize ∫⁻ ω, ENNReal.ofReal (-W ω) ∂μ = D at *
  refine (add_le_add_left (add_le_add_right hG _) C).trans ?_
  lift A to ℝ≥0 using hA
  lift B to ℝ≥0 using hB
  lift C to ℝ≥0 using hC
  lift D to ℝ≥0 using hD
  simp only [ENNReal.coe_toReal] at hI
  simp only [ENNReal.ofReal]
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hv), Real.coe_toNNReal', Real.coe_toNNReal']
  rcases le_total 0 v with h | h
  · rw [max_eq_right (by linarith), max_eq_left h]
    linarith
  · rw [max_eq_left (by linarith), max_eq_right h]
    linarith

/-- The problem on a smaller domain, with another payoff and a horizon. -/
private def restrict (P : ControlProblem ι J A) (T : ℝ≥0) {D K : Set (ι → ℝ)} (hD : IsOpen D)
    (hDK : D ⊆ K) {g : ℝ × (ι → ℝ) → ℝ} (hg : Measurable g) : ControlProblem ι J A :=
  { P with
    payoff := fun t y ↦ g ((t : ℝ), y)
    domain := D
    states := K
    horizon := T
    isOpen_domain := hD
    domain_subset := hDK
    measurable_payoff := by fun_prop }

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {t₀ : ℝ≥0}
  {x : ι → ℝ} {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] [Fintype J] [DecidableEq ι] {hB : IsBrownianFamily B ℱ μ}
  {V V_t : ℝ × (ι → ℝ) → ℝ} {V_x : ι → ℝ × (ι → ℝ) → ℝ} {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
private theorem measurable_indicator_gap (hU : IsOpen U) (hVt : ContinuousOn V_t U)
    (hVx : ∀ i, ContinuousOn (V_x i) U) (hVxx : ∀ i k, ContinuousOn (V_xx i k) U) :
    Measurable fun q : ℝ≥0 × (ι → ℝ) × A ↦ P.gap (U.indicator V_t) (fun i ↦ U.indicator (V_x i))
      (fun i k ↦ U.indicator (V_xx i k)) q.1 q.2.1 q.2.2 := by
  classical
  have h1 {g : ℝ × (ι → ℝ) → ℝ} (hg : ContinuousOn g U) :
      Measurable fun q : ℝ≥0 × (ι → ℝ) × A ↦ U.indicator g ((q.1 : ℝ), q.2.1) := by
    have h2 : Measurable (U.indicator g) := by
      rw [← piecewise_eq_indicator]
      exact hg.measurable_piecewise continuousOn_const hU.measurableSet
    have h3 : Measurable fun q : ℝ≥0 × (ι → ℝ) × A ↦ ((q.1 : ℝ), q.2.1) := by fun_prop
    exact h2.comp h3
  have m1 := h1 hVt
  have m2 (i : ι) := h1 (hVx i)
  have m3 (i k : ι) := h1 (hVxx i k)
  exact (m1.add (((Finset.measurable_fun_sum _ fun i _ ↦ (m2 i).mul (P.measurable_drift i)).add
    (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _
      fun k _ ↦ (m3 i k).mul (Finset.measurable_fun_sum _ fun m _ ↦
        (P.measurable_noise i m).mul (P.measurable_noise k m))))).add P.measurable_running)).neg

private theorem measurable_gap {T : ℝ≥0} (h : (P.withHorizon T).IsControlled hB t₀ x u X)
    (hU : IsOpen U) (hC : HasC12On V V_t V_x V_xx U) :
    Measurable fun p : ℝ≥0 × Ω ↦ P.gap (U.indicator V_t) (fun i ↦ U.indicator (V_x i))
      (fun i k ↦ U.indicator (V_xx i k)) p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) :=
  (measurable_indicator_gap hU hC.continuousOn_time hC.continuousOn_space
    hC.continuousOn_space_space).comp (h.measurable_joint.mono ℱ.predictable_le_prod le_rfl)

omit [Fintype ι] [DecidableEq ι] in
/-- A function that is continuous on a compact set, at a random time and the state at this time. -/
private theorem measurable_value [Finite ι] {T T' : ℝ≥0}
    (h : (P.withHorizon T').IsControlled hB t₀ x u X) {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hV : ContinuousOn V (Icc 0 (T : ℝ) ×ˢ K)) {ρ : Ω → ℝ≥0} (hρ : Measurable ρ)
    (hρT : ∀ ω, ρ ω ≤ T) (hρK : ∀ ω, (fun k ↦ X k (ρ ω) ω) ∈ K) :
    Measurable fun ω ↦ V ((ρ ω : ℝ), fun k ↦ X k (ρ ω) ω) := by
  classical
  have := Fintype.ofFinite ι
  let C : Set (ℝ × (ι → ℝ)) := Icc 0 (T : ℝ) ×ˢ K
  have hCc : IsCompact C := isCompact_Icc.prod hK
  have hg : Measurable (C.indicator V) := by
    rw [← piecewise_eq_indicator]
    exact hV.measurable_piecewise continuousOn_const hCc.measurableSet
  have hWe (ω : Ω) : C.indicator V ((ρ ω : ℝ), fun k ↦ X k (ρ ω) ω)
      = V ((ρ ω : ℝ), fun k ↦ X k (ρ ω) ω) :=
    indicator_of_mem (show _ ∈ C from
      ⟨⟨(ρ ω).coe_nonneg, NNReal.coe_le_coe.2 (hρT ω)⟩, hρK ω⟩) V
  have hj : Measurable fun p : ℝ≥0 × Ω ↦ (p.1, (fun k ↦ X k p.1 p.2), u p.1 p.2) :=
    h.measurable_joint.mono ℱ.predictable_le_prod le_rfl
  simp only [← hWe]
  exact hg.comp ((measurable_coe_nnreal_real.comp hρ).prodMk
    ((measurable_fst.comp (measurable_snd.comp hj)).comp (hρ.prodMk measurable_id)))

omit [IsProbabilityMeasure μ] mΩ [Fintype J] [Fintype ι] [DecidableEq ι] in
/-- Open sets with compact neighbourhoods in the domain that contain the starting point and each
path, up to any time before it leaves the domain. -/
private theorem exists_exhaustion [Finite ι] (T : ℝ≥0)
    (hc : ∀ ω, Continuous fun t ↦ fun i ↦ X i t ω) (hx : x ∈ P.domain) :
    ∃ D K : ℕ → Set (ι → ℝ), (∀ n, IsOpen (D n)) ∧ (∀ n, IsCompact (K n)) ∧
      (∀ n, D n ⊆ K n) ∧ (∀ n, K n ⊆ P.domain) ∧ (∀ n, x ∈ D n) ∧
      ∀ ω, ∀ s < (P.withHorizon T).exit X ω,
        ∀ᶠ n in atTop, s < exitCap T (fun t ω i ↦ X i t ω) (D n) ω := by
  have : LocallyCompactSpace P.domain := P.isOpen_domain.locallyCompactSpace
  let E : CompactExhaustion P.domain := default
  let D : ℕ → Set (ι → ℝ) := fun n ↦ Subtype.val '' interior (E n)
  let K : ℕ → Set (ι → ℝ) := fun n ↦ Subtype.val '' (E n : Set P.domain)
  have hD (n : ℕ) : IsOpen (D n) := P.isOpen_domain.isOpenMap_subtype_val _ isOpen_interior
  have hDK (n : ℕ) : D n ⊆ K n := image_mono interior_subset
  have hDm {m n : ℕ} (hmn : m < n) : K m ⊆ D n :=
    image_mono ((E.subset_interior_succ m).trans (interior_mono (E.subset hmn)))
  obtain ⟨n₀, hn₀⟩ := E.exists_mem ⟨x, hx⟩
  refine ⟨fun n ↦ D (n + (n₀ + 1)), fun n ↦ K (n + (n₀ + 1)), fun n ↦ hD _,
    fun n ↦ (E.isCompact _).image continuous_subtype_val, fun n ↦ hDK _, fun n ↦ ?_,
    fun n ↦ hDm (by omega) ⟨_, hn₀, rfl⟩, fun ω s hs ↦ ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · let p : Icc (0 : ℝ≥0) s → P.domain := fun r ↦
      ⟨fun i ↦ X i r ω, mem_domain_of_lt_exit (P := P.withHorizon T) (r.2.2.trans_lt hs)⟩
    have hp : Continuous p := ((hc ω).comp continuous_subtype_val).subtype_mk _
    obtain ⟨N, hN⟩ := E.exists_superset_of_isCompact (isCompact_range hp)
    filter_upwards [eventually_gt_atTop N] with n hn
    refine lt_exitCap (hD _) (hc ω) (hs.trans_le ((P.withHorizon T).exit_le X ω)) fun r hr ↦ ?_
    exact hDm (show N < n + (n₀ + 1) by omega) ⟨p ⟨r, zero_le, hr⟩, hN ⟨_, rfl⟩, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Up to the end of control the state is in `states`, and a function that is continuous there is
continuous along the path. -/
private theorem ae_mem_and_tendsto {T : ℝ≥0} (h : (P.withHorizon T).IsControlled hB t₀ x u X)
    (hVc : ContinuousOn V (Ici 0 ×ˢ P.states)) :
    ∀ᵐ ω ∂μ, (∀ s ≤ (P.withHorizon T).exit X ω, (fun k ↦ X k s ω) ∈ P.states) ∧
      ∀ (r : ℕ → ℝ≥0) (s : ℝ≥0), (∀ n, r n ≤ s) → s ≤ (P.withHorizon T).exit X ω →
        Tendsto r atTop (𝓝 s) → Tendsto (fun n ↦ V ((r n : ℝ), fun k ↦ X k (r n) ω)) atTop
          (𝓝 (V ((s : ℝ), fun k ↦ X k s ω))) := by
  filter_upwards [h.mem_states] with ω hS
  have hm (s : ℝ≥0) (hs : s ≤ (P.withHorizon T).exit X ω) : (fun k ↦ X k s ω) ∈ P.states := by
    rcases hs.lt_or_eq with h1 | h1
    · exact P.domain_subset (mem_domain_of_lt_exit (P := P.withHorizon T) h1)
    · rw [h1]; exact hS
  refine ⟨hm, fun r s hr hs hrs ↦ ?_⟩
  have hC (s : ℝ≥0) (hs : s ≤ (P.withHorizon T).exit X ω) :
      ((s : ℝ), fun k ↦ X k s ω) ∈ Ici (0 : ℝ) ×ˢ P.states := ⟨s.coe_nonneg, hm s hs⟩
  refine (hVc _ (hC s hs)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨?_, Eventually.of_forall fun n ↦ hC _ ((hr n).trans hs)⟩)
  exact ((NNReal.continuous_coe.prodMk (h.continuous_state ω)).tendsto _).comp hrs

omit [Fintype ι] [DecidableEq ι] in
/-- A function that is continuous on `states`, at a random time until control ends. -/
private theorem aemeasurable_value [Finite ι] {T : ℝ≥0}
    (h : (P.withHorizon T).IsControlled hB t₀ x u X) (hx : x ∈ P.domain)
    (hVc : ContinuousOn V (Ici 0 ×ˢ P.states)) {σ : Ω → ℝ≥0}
    (hσ : Measurable σ) (hle : ∀ ω, σ ω ≤ (P.withHorizon T).exit X ω) :
    AEMeasurable (fun ω ↦ V ((σ ω : ℝ), fun k ↦ X k (σ ω) ω)) μ := by
  have := Fintype.ofFinite ι
  have hcs := h.continuous_state
  obtain ⟨D, K, hD, hK, hDK, hKP, hxD, hρt⟩ := exists_exhaustion T hcs hx
  have hρm (n : ℕ) : Measurable (exitCap T (fun t ω i ↦ X i t ω) (D n)) :=
    measurable_of_Iic fun r ↦ ℱ.le r _ (isStop_exitCap (hD n) (fun t ↦ by
      have h1 (k : ι) : Measurable[ℱ t] (X k t) := (h.adapted k t).measurable
      let : MeasurableSpace Ω := ℱ t
      exact (Measurable.of_eval h1).stronglyMeasurable) hcs r)
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n ω ↦ V ((min (σ ω) (exitCap T (fun t ω i ↦ X i t ω) (D n) ω) : ℝ≥0),
      fun k ↦ X k (min (σ ω) (exitCap T (fun t ω i ↦ X i t ω) (D n) ω)) ω)) (fun n ↦ ?_) ?_
  · refine (measurable_value h (hK n) (T := T) (hVc.mono (prod_mono (fun s hs ↦ hs.1)
      ((hKP n).trans P.domain_subset))) (hσ.min (hρm n))
      (fun ω ↦ (min_le_right _ _).trans (exitCap_le _ _ _)) fun ω ↦ ?_).aemeasurable
    refine mem_of_le_exitCap (X := fun t ω i ↦ X i t ω) (T := T) (V := D n) (hcs ω)
      (hK n).isClosed (hDK n) ?_ (min_le_right _ _)
    rw [show (fun i ↦ X i 0 ω) = x from funext fun i ↦ h.initial 0 zero_le i ω]
    exact hDK n (hxD n)
  · filter_upwards [ae_mem_and_tendsto h hVc] with ω hω
    refine hω.2 _ _ (fun n ↦ min_le_left _ _) (hle ω) (tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦
      Eventually.of_forall fun n ↦ (min_le_left _ _).trans_lt ha⟩)
    filter_upwards [hρt ω a (ha.trans_le (hle ω))] with n hn using lt_min ha hn

/-- The balance of the finite horizon, for a state that is stopped when it leaves an open set with a
compact neighbourhood in the domain. There the value function is bounded. -/
private theorem local_le (hU : IsOpen U) (hmem : ∀ t : ℝ≥0, ∀ x ∈ P.domain, ((t : ℝ), x) ∈ U)
    (hC : HasC12On V V_t V_x V_xx U)
    (hgap : ∀ t : ℝ≥0, ∀ x ∈ P.domain, ∀ a, 0 ≤ P.gap V_t V_x V_xx t x a)
    {T : ℝ≥0} (h : (P.withHorizon T).IsControlled hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (ht₀ : t₀ < T) {D K : Set (ι → ℝ)} (hD : IsOpen D)
    (hK : IsCompact K) (hDK : D ⊆ K) (hKP : K ⊆ P.domain) (hx : x ∈ D)
    {τ : Ω → ℝ≥0} (hτ : τ = exitCap T (fun t ω i ↦ X i t ω) D)
    (hf : ∫⁻ p in between t₀ τ, ENNReal.ofReal (-P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
      ∂(timeMeasure.prod μ) ≠ ∞) :
    (Measurable fun ω ↦ V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω)) ∧
    Balanced μ (V ((t₀ : ℝ), x)) (fun p ↦ P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
      (fun p ↦ P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) (between t₀ τ)
      fun ω ↦ V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω) := by
  classical
  -- the value on the compact set, as a measurable bounded function
  let C : Set (ℝ × (ι → ℝ)) := Icc 0 (T : ℝ) ×ˢ K
  have hCc : IsCompact C := isCompact_Icc.prod hK
  have hCU : C ⊆ U := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact hmem ⟨t, ht.1⟩ y (hKP hy)
  have hVC : ContinuousOn V C := hC.continuousOn.mono hCU
  have hg : Measurable (C.indicator V) := by
    rw [← piecewise_eq_indicator]
    exact hVC.measurable_piecewise continuousOn_const hCc.measurableSet
  obtain ⟨c, hc⟩ := hCc.exists_bound_of_continuousOn hVC
  let Q : ControlProblem ι J A := P.restrict T hD hDK hg
  have hQe : Q.exit X = τ := hτ.symm
  have hcs := h.continuous_state
  have hle (ω : Ω) : τ ω ≤ (P.withHorizon T).exit X ω := by
    rw [hτ]; exact exitCap_mono le_rfl (hDK.trans hKP) _ ω
  have hτK (ω : Ω) : (fun k ↦ X k (τ ω) ω) ∈ K := by
    refine mem_of_le_exitCap (X := fun t ω i ↦ X i t ω) (T := T) (V := D) (hcs ω) hK.isClosed hDK
      ?_ (congrFun hτ ω).le
    rw [show (fun i ↦ X i 0 ω) = x from funext fun i ↦ h.initial 0 zero_le i ω]
    exact hDK hx
  have hτT (ω : Ω) : τ ω ≤ T := (hle ω).trans ((P.withHorizon T).exit_le X ω)
  have hτC (ω : Ω) : ((τ ω : ℝ), fun k ↦ X k (τ ω) ω) ∈ C :=
    ⟨⟨(τ ω).coe_nonneg, NNReal.coe_le_coe.2 (hτT ω)⟩, hτK ω⟩
  have hQ : Q.IsControlled hB t₀ x u X := by
    obtain ⟨b, hb, h1, h2⟩ := h.equation
    refine ⟨h.control, h.adapted, h.continuous, h.initial, ae_of_all _ fun ω ↦ ?_, ?_, ?_,
      b, hb, ?_, ?_⟩
    · rw [hQe]; exact hτK ω
    · filter_upwards [h.integrableOn_drift] with ω hω i
      rw [hQe]; exact (hω i).mono_set (Ioc_subset_Ioc_right (hle ω))
    · filter_upwards [h.integrableOn_running] with ω hω
      rw [hQe]; exact hω.mono_set (Ioc_subset_Ioc_right (hle ω))
    · filter_upwards [h1] with ω hω
      rw [hQe]
      exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (hle ω)) le_rfl) hω
    · filter_upwards [h2] with ω hω t ht₀ ht
      rw [hQe] at ht
      exact hω t ht₀ (ht.trans (hle ω))
  have hS : Q.IsSupersolution V V_t V_x V_xx U := by
    refine ⟨hU, fun t _ y hy ↦ hmem t y (hKP (hDK hy)), hC, hVC,
      fun t _ y hy a ↦ hgap t y (hKP (hDK hy)) a, fun t ht y hy _ ↦ ?_⟩
    exact (indicator_of_mem (show ((t : ℝ), y) ∈ C from
      ⟨⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩, hy⟩) V).le
  have hτm : Measurable τ := hQe ▸ hQ.measurable_exit
  have hj : Measurable fun p : ℝ≥0 × Ω ↦ (p.1, (fun k ↦ X k p.1 p.2), u p.1 p.2) :=
    h.measurable_joint.mono ℱ.predictable_le_prod le_rfl
  have hfm : Measurable fun p : ℝ≥0 × Ω ↦ P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) :=
    P.measurable_running.comp hj
  have hWe (ω : Ω) : C.indicator V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω)
      = V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω) := indicator_of_mem (hτC ω) V
  have hWm : Measurable fun ω ↦ V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω) :=
    measurable_value h hK hVC hτm hτT hτK
  refine ⟨hWm, ?_⟩
  have hWi : Integrable (fun ω ↦ V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω)) μ :=
    Integrable.of_bound hWm.aestronglyMeasurable c (ae_of_all _ fun ω ↦ hc _ (hτC ω))
  -- the running reward, positive and negative part
  let a (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc t₀ (τ ω),
    ENNReal.ofReal (P.running s (fun k ↦ X k s ω) (u s ω)) ∂timeMeasure
  let b (ω : Ω) : ℝ≥0∞ := ∫⁻ s in Ioc t₀ (τ ω),
    ENNReal.ofReal (-P.running s (fun k ↦ X k s ω) (u s ω)) ∂timeMeasure
  have ham : Measurable a := measurable_lintegral_Ioc t₀ hτm hfm.ennreal_ofReal
  have hbm : Measurable b := measurable_lintegral_Ioc t₀ hτm hfm.neg.ennreal_ofReal
  have hae : ∫⁻ p in between t₀ τ, ENNReal.ofReal (P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
      ∂(timeMeasure.prod μ) = ∫⁻ ω, a ω ∂μ :=
    lintegral_between t₀ hτm hfm.ennreal_ofReal fun _ _ ↦ rfl
  have hbe : ∫⁻ p in between t₀ τ, ENNReal.ofReal
      (-P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = ∫⁻ ω, b ω ∂μ :=
    lintegral_between t₀ hτm hfm.neg.ennreal_ofReal fun _ _ ↦ rfl
  rw [hbe] at hf
  have hbi : Integrable (fun ω ↦ (b ω).toReal) μ := integrable_toReal_of_lintegral_ne_top
    hbm.aemeasurable hf
  have hbt := ae_lt_top hbm hf
  have hrun : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ P.running s (fun k ↦ X k s ω) (u s ω))
      (Ioc t₀ (τ ω)) timeMeasure := by
    have := hQ.integrableOn_running
    rw [hQe] at this
    exact this
  have hlow : Q.IsLowerBounded μ V t₀ u X := by
    refine ⟨fun ω ↦ c + (b ω).toReal, (integrable_const c).add hbi, ?_⟩
    filter_upwards [hrun, hbt] with ω h1 h2 t ht₀ ht
    rw [hQe] at ht
    have h3 : ((t : ℝ), fun k ↦ X k t ω) ∈ C := by
      refine ⟨⟨t.coe_nonneg, NNReal.coe_le_coe.2 (ht.trans (hτT ω))⟩, ?_⟩
      rcases ht.lt_or_eq with h4 | h4
      · exact hDK (mem_of_lt_exitCap (hτ ▸ h4))
      · rw [h4]; exact hτK ω
    have h4 := (abs_le.1 (hc _ h3)).1
    have h5 : -(b ω).toReal ≤ ∫ s in Ioc t₀ t, P.running s (fun k ↦ X k s ω) (u s ω)
        ∂timeMeasure := by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        (h1.mono_set (Ioc_subset_Ioc_right ht))]
      have h6 := ENNReal.toReal_mono h2.ne (lintegral_mono_set (μ := timeMeasure)
        (f := fun s ↦ ENNReal.ofReal (-P.running s (fun k ↦ X k s ω) (u s ω)))
        (show Ioc t₀ t ⊆ Ioc t₀ (τ ω) from Ioc_subset_Ioc_right ht))
      linarith [ENNReal.toReal_nonneg (a := ∫⁻ s in Ioc t₀ t,
        ENNReal.ofReal (P.running s (fun k ↦ X k s ω) (u s ω)) ∂timeMeasure)]
    change -(c + (b ω).toReal) ≤ _ + ∫ s in Ioc t₀ t, P.running s (fun k ↦ X k s ω) (u s ω)
      ∂timeMeasure
    linarith
  -- the reward of the local problem
  have hRe : Q.reward t₀ u X =ᵐ[μ]
      fun ω ↦ (a ω).toReal - (b ω).toReal + V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω) := by
    filter_upwards [hrun] with ω h1
    rw [reward, hQe]
    exact congrArg₂ (· + ·) (integral_eq_lintegral_pos_part_sub_lintegral_neg_part h1) (hWe ω)
  have hRi : Integrable (Q.reward t₀ u X) μ := by
    have h1 := hS.integrable_reward_posPart hQ hBc ht₀ hx hlow
    refine (h1.add ((integrable_const c).add hbi)).mono'
      hQ.stronglyMeasurable_reward.aestronglyMeasurable ?_
    filter_upwards [hRe] with ω h2
    have h3 := (abs_le.1 (hc _ (hτC ω))).1
    have h4 := (norm_nonneg _).trans (hc _ (hτC ω))
    have h5 := ENNReal.toReal_nonneg (a := a ω)
    have h6 := ENNReal.toReal_nonneg (a := b ω)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_total 0 (Q.reward t₀ u X ω) with h7 | h7
    · rw [abs_of_nonneg h7, max_eq_left h7]
      linarith
    · rw [abs_of_nonpos h7, max_eq_right h7, h2]
      linarith
  have hai : Integrable (fun ω ↦ (a ω).toReal) μ := by
    refine ((hRi.add hbi).sub hWi).congr ?_
    filter_upwards [hRe] with ω h1
    simp only [Pi.sub_apply, Pi.add_apply, h1]
    ring
  have hat : ∀ᵐ ω ∂μ, a ω < ∞ := by
    filter_upwards [hrun] with ω h1 using h1.lintegral_lt_top
  have hAt : ∫⁻ ω, a ω ∂μ ≠ ∞ := by
    rw [lintegral_congr_ae (hat.mono fun ω h1 ↦ (ENNReal.ofReal_toReal h1.ne).symm)]
    exact hai.lintegral_lt_top.ne
  have hI : ∫ ω, Q.reward t₀ u X ω ∂μ = (∫⁻ ω, a ω ∂μ).toReal - (∫⁻ ω, b ω ∂μ).toReal
      + ∫ ω, V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω) ∂μ := by
    refine (integral_congr_ae hRe).trans ((integral_add (hai.sub hbi) hWi).trans ?_)
    refine congrArg (· + _) ((integral_sub hai hbi).trans ?_)
    rw [integral_toReal ham.aemeasurable hat, integral_toReal hbm.aemeasurable hbt]
  obtain ⟨h1, h2⟩ := hS.lintegral_gap_le hQ hBc ht₀ hx hlow hRi
  have hge : ∫⁻ p in between t₀ τ, ENNReal.ofReal
      (P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ)
      ≤ ENNReal.ofReal (V ((t₀ : ℝ), x) - ∫ ω, Q.reward t₀ u X ω ∂μ) := by
    refine (lintegral_between (μ := μ) t₀ hτm (measurable_gap h hU hC).ennreal_ofReal
      fun p hp ↦ ?_).trans_le (hQe ▸ h2)
    have h3 : ((p.1 : ℝ), fun k ↦ X k p.1 p.2) ∈ U :=
      hmem _ _ (hKP (hDK (mem_of_lt_exitCap (hτ ▸ hp.2))))
    simp only [gap, hamiltonian, indicator_of_mem h3]
  exact .of_real (hae ▸ hAt) (hbe ▸ hf) hWi (hae ▸ hbe ▸ hI) h1 hge

/-- The balance for a finite horizon: the state is stopped on compact parts that exhaust the domain.
The negative parts of the value at these times converge since they are uniformly integrable. -/
private theorem horizon_le (hU : IsOpen U) (hmem : ∀ t : ℝ≥0, ∀ x ∈ P.domain, ((t : ℝ), x) ∈ U)
    (hC : HasC12On V V_t V_x V_xx U) (hVc : ContinuousOn V (Ici 0 ×ˢ P.states))
    (hgap : ∀ t : ℝ≥0, ∀ x ∈ P.domain, ∀ a, 0 ≤ P.gap V_t V_x V_xx t x a)
    {T : ℝ≥0} (h : (P.withHorizon T).IsControlled hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (ht₀ : t₀ < T) (hx : x ∈ P.domain)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X)
    {τ : Ω → ℝ≥0} (hτ : τ = (P.withHorizon T).exit X)
    (hf : ∫⁻ p in between t₀ τ, ENNReal.ofReal (-P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
      ∂(timeMeasure.prod μ) ≠ ∞) :
    AEMeasurable (fun ω ↦ V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω)) μ ∧
    Balanced μ (V ((t₀ : ℝ), x)) (fun p ↦ P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
      (fun p ↦ P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) (between t₀ τ)
      fun ω ↦ V ((τ ω : ℝ), fun k ↦ X k (τ ω) ω) := by
  subst hτ
  have hcs := h.continuous_state
  have h0 (ω : Ω) (s : ℝ≥0) (hs : s ≤ t₀) : (fun i ↦ X i s ω) = x :=
    funext fun i ↦ h.initial s hs i ω
  obtain ⟨D, K, hD, hK, hDK, hKP, hxD, hρt⟩ := exists_exhaustion T hcs hx
  let ρ (n : ℕ) : Ω → ℝ≥0 := exitCap T (fun t ω i ↦ X i t ω) (D n)
  have hρτ (n : ℕ) (ω : Ω) : ρ n ω ≤ (P.withHorizon T).exit X ω :=
    exitCap_mono le_rfl ((hDK n).trans (hKP n)) _ ω
  have hlim (ω : Ω) : Tendsto (fun n ↦ ρ n ω) atTop (𝓝 ((P.withHorizon T).exit X ω)) :=
    tendsto_order.2 ⟨hρt ω, fun a ha ↦ Eventually.of_forall fun n ↦ (hρτ n ω).trans_lt ha⟩
  have hsub (n : ℕ) : between t₀ (ρ n) ⊆ between t₀ ((P.withHorizon T).exit X) :=
    fun p hp ↦ ⟨hp.1, hp.2.trans_le (hρτ n p.2)⟩
  have hloc (n : ℕ) := local_le hU hmem hC hgap h hBc ht₀ (hD n) (hK n) (hDK n) (hKP n)
    (hxD n) (τ := ρ n) rfl (ne_top_of_le_ne_top hf (lintegral_mono_set (hsub n)))
  -- the value converges along almost every path
  have hWlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ V ((ρ n ω : ℝ), fun k ↦ X k (ρ n ω) ω)) atTop
      (𝓝 (V (((P.withHorizon T).exit X ω : ℝ), fun k ↦ X k ((P.withHorizon T).exit X ω) ω))) := by
    filter_upwards [ae_mem_and_tendsto h hVc] with ω hω
      using hω.2 _ _ (fun n ↦ hρτ n ω) le_rfl (hlim ω)
  refine ⟨aemeasurable_value h hx hVc h.measurable_exit fun ω ↦ le_rfl, ?_⟩
  -- uniform integrability of the negative parts
  have hle (ω : Ω) : t₀ ≤ (P.withHorizon T).exit X ω := (h.lt_exit ht₀ hx ω).le
  let σ (n : ℕ) : {σ : Ω → ℝ≥0 // IsStop ℱ σ ∧
      ∀ ω, t₀ ≤ σ ω ∧ σ ω ≤ (P.withHorizon T).exit X ω} :=
    ⟨ρ n, isStop_exitCap (hD _) (fun t ↦ by
        have h1 (k : ι) : Measurable[ℱ t] (X k t) := (h.adapted k t).measurable
        let : MeasurableSpace Ω := ℱ t
        exact (Measurable.of_eval h1).stronglyMeasurable) hcs,
      fun ω ↦ ⟨(lt_exitCap (hD _) (hcs ω) ht₀ fun s hs ↦ by rw [h0 ω s hs]; exact hxD n).le,
        hρτ n ω⟩⟩
  have hUI := hT.uniformIntegrable T
  have hg := hUI.memLp ⟨(P.withHorizon T).exit X, h.isStop_exit, fun ω ↦ ⟨hle ω, le_rfl⟩⟩
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n ↦ hUI.aestronglyMeasurable (σ n)) hg (hUI.unifIntegrable.comp σ)
    (hWlim.mono fun ω hω ↦ (hω.neg.max tendsto_const_nhds))
  have hint := tendsto_integral_of_L1' _
    (Eventually.of_forall fun n ↦ memLp_one_iff_integrable.1 (hUI.memLp (σ n))) hL1
  have hconv {W : Ω → ℝ} (hW : Integrable (fun ω ↦ max (-W ω) 0) μ) :
      ENNReal.ofReal (∫ ω, max (-W ω) 0 ∂μ) = ∫⁻ ω, ENNReal.ofReal (-W ω) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hW (ae_of_all _ fun ω ↦ le_max_right _ _)]
    exact lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  refine Balanced.of_tendsto (fun n ↦ (hloc n).2) hsub
    (fun p hp ↦ (hρt p.2 p.1 hp.2).mono fun n hn ↦ ⟨hp.1, hn⟩)
    (fun n ↦ (hloc n).1.aemeasurable) (hWlim.mono fun ω hω ↦
      (((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq).ge) (fun n ↦ le_rfl) ?_
  rw [← hconv (memLp_one_iff_integrable.1 hg)]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hint).congr fun n ↦
    hconv (memLp_one_iff_integrable.1 (hUI.memLp (σ n)))

end Local

/-! ### The estimate on the infinite horizon -/

section Perpetual

variable {ι J A : Type*} [MeasurableSpace A] {P : ControlProblem ι J A}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {X : ι → ℝ≥0 → Ω → ℝ} {ω : Ω} {T : ℝ≥0}

omit mΩ in
private theorem coe_exit_withHorizon (T : ℝ≥0) (X : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ((P.withHorizon T).exit X ω : WithTop ℝ≥0) = min (T : WithTop ℝ≥0) (P.lifetime X ω) :=
  coe_exitCap _ _ _ _

omit mΩ in
/-- Up to a finite horizon control ends with the lifetime of the state, if this comes first. -/
theorem exit_withHorizon_of_lifetime_eq {τ : ℝ≥0} (h : P.lifetime X ω = τ) (hT : τ ≤ T) :
    (P.withHorizon T).exit X ω = τ := by
  rw [← WithTop.coe_inj, coe_exit_withHorizon, h, min_eq_right (WithTop.coe_le_coe.2 hT)]

omit mΩ in
/-- A state that is alive after the time `T` is controlled up to the horizon `T`. -/
theorem exit_withHorizon_of_lt_lifetime (h : (T : WithTop ℝ≥0) < P.lifetime X ω) :
    (P.withHorizon T).exit X ω = T := by
  rw [← WithTop.coe_inj, coe_exit_withHorizon, min_eq_left h.le]

omit mΩ in
/-- The value at the exit, for a state that leaves the domain at the time `τ`. -/
theorem atExit_of_lifetime_eq (g : ℝ × (ι → ℝ) → ℝ) {τ : ℝ≥0} (h : P.lifetime X ω = τ) :
    P.atExit g X ω = g ((τ : ℝ), fun k ↦ X k τ ω) := by
  rw [atExit, h]
  rfl

omit mΩ in
/-- The value at the exit is `0` for a state that never leaves the domain. -/
theorem atExit_of_lifetime_eq_top (g : ℝ × (ι → ℝ) → ℝ) (h : P.lifetime X ω = ⊤) :
    P.atExit g X ω = 0 := by
  rw [atExit, h]
  rfl

omit mΩ in
private theorem lt_exit_withHorizon_iff {s : ℝ≥0} :
    s < (P.withHorizon T).exit X ω ↔ s < T ∧ (s : WithTop ℝ≥0) < P.lifetime X ω := by
  rw [← WithTop.coe_lt_coe, coe_exit_withHorizon, lt_min_iff, WithTop.coe_lt_coe]

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {t₀ : ℝ≥0}
  {x : ι → ℝ} {u : ℝ≥0 → Ω → A}
variable [Fintype ι] [Fintype J] [DecidableEq ι] {hB : IsBrownianFamily B ℱ μ}
  {V V_t : ℝ × (ι → ℝ) → ℝ} {V_x : ι → ℝ × (ι → ℝ) → ℝ} {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

omit [Fintype ι] [DecidableEq ι] in
/-- The event that the state is still in the domain at the time `T` is measurable. -/
theorem measurableSet_lt_lifetime [Finite ι] (h : P.IsPerpetualControl hB t₀ x u X)
    (T : ℝ≥0) : MeasurableSet {ω | (T : WithTop ℝ≥0) < P.lifetime X ω} := by
  have h1 : {ω | (T : WithTop ℝ≥0) < P.lifetime X ω}
      = {ω | T < (P.withHorizon (T + 1)).exit X ω} := by
    ext ω
    exact ⟨fun h2 ↦ lt_exit_withHorizon_iff.2 ⟨lt_add_one T, h2⟩,
      fun h2 ↦ (lt_exit_withHorizon_iff.1 h2).2⟩
  rw [h1]
  exact measurableSet_lt measurable_const (h (T + 1)).measurable_exit

omit [Fintype J] [Fintype ι] [DecidableEq ι] mΩ in
/-- As long as the state is controlled it is in the domain. -/
theorem mem_domain_of_mem_activeSet {p : ℝ≥0 × Ω} (hp : p ∈ P.activeSet t₀ X) :
    (fun k ↦ X k p.1 p.2) ∈ P.domain :=
  mem_domain_of_lt_exit (P := P.withHorizon (p.1 + 1))
    (lt_exit_withHorizon_iff.2 ⟨lt_add_one p.1, hp.2⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- The times and outcomes at which the state of an admissible control is controlled form a
measurable set. -/
theorem IsPerpetualControl.measurableSet_activeSet [Finite ι]
    (h : P.IsPerpetualControl hB t₀ x u X) : MeasurableSet (P.activeSet t₀ X) := by
  have h1 : P.activeSet t₀ X = ⋃ n : ℕ, between t₀ ((P.withHorizon n).exit X) := by
    ext p
    simp only [activeSet, between, mem_iUnion, mem_ofPred_eq, lt_exit_withHorizon_iff]
    refine ⟨fun h2 ↦ ?_, fun ⟨n, h2⟩ ↦ ⟨h2.1, h2.2.2⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_gt p.1
    exact ⟨n, h2.1, hn, h2.2⟩
  rw [h1]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_between t₀ (h n).measurable_exit

/-- The balance on the infinite horizon: the horizons tend to infinity along a sequence on which the
negative part of the value on the surviving paths vanishes. -/
private theorem perpetual_le (hU : IsOpen U) (hmem : ∀ t : ℝ≥0, ∀ x ∈ P.domain, ((t : ℝ), x) ∈ U)
    (hC : HasC12On V V_t V_x V_xx U) (hVc : ContinuousOn V (Ici 0 ×ˢ P.states))
    (hgap : ∀ t : ℝ≥0, ∀ x ∈ P.domain, ∀ a, 0 ≤ P.gap V_t V_x V_xx t x a)
    (h : P.IsPerpetualControl hB t₀ x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hx : x ∈ P.domain) (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X)
    (hf : ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
      (-P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) ≠ ∞) :
    Balanced μ (V ((t₀ : ℝ), x)) (fun p ↦ P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
      (fun p ↦ P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) (P.activeSet t₀ X)
      (P.atExit V X) := by
  let m (T : ℝ≥0) : ℝ≥0∞ := ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < P.lifetime X ω},
    ENNReal.ofReal (max (-V ((T : ℝ), fun k ↦ X k T ω)) 0) ∂μ
  -- horizons along which the value on the surviving paths vanishes
  have hex (n : ℕ) : ∃ T : ℝ≥0, max (n : ℝ≥0) (t₀ + 1) ≤ T ∧ m T < (n + 1 : ℝ≥0∞)⁻¹ := by
    have h1 : liminf m atTop < (n + 1 : ℝ≥0∞)⁻¹ := by
      rw [show liminf m atTop = 0 from hT.liminf_eq_zero]
      exact ENNReal.inv_pos.2 (by finiteness)
    obtain ⟨T, h2, h3⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) h1).and_eventually
      (eventually_ge_atTop (max (n : ℝ≥0) (t₀ + 1)))).exists
    exact ⟨T, h3, h2⟩
  choose T hTn hTm using hex
  have hT₀ (n : ℕ) : t₀ < T n := (lt_add_one t₀).trans_le ((le_max_right _ _).trans (hTn n))
  have hTt : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_left _ _).trans (hTn n)) tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n ↦ m (T n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)) (fun _ ↦ zero_le)
      fun n ↦ ?_
    simpa using (hTm n).le
  have hsub (n : ℕ) : between t₀ ((P.withHorizon (T n)).exit X) ⊆ P.activeSet t₀ X :=
    fun p hp ↦ ⟨hp.1, (lt_exit_withHorizon_iff.1 hp.2).2⟩
  have hhor (n : ℕ) := horizon_le hU hmem hC hVc hgap (h (T n)) hBc (hT₀ n) hx hT rfl
    (ne_top_of_le_ne_top hf (lintegral_mono_set (hsub n)))
  refine Balanced.of_tendsto (r := fun n ↦ ∫⁻ ω, ENNReal.ofReal (-P.atExit V X ω) ∂μ + m (T n))
    (fun n ↦ (hhor n).2) hsub (fun p hp ↦ ?_) (fun n ↦ (hhor n).1) (ae_of_all _ fun ω ↦ ?_)
    (fun n ↦ ?_) (by simpa using tendsto_const_nhds.add hm)
  · filter_upwards [hTt.eventually_gt_atTop p.1] with n hn
      using ⟨hp.1, lt_exit_withHorizon_iff.2 ⟨hn, hp.2⟩⟩
  · cases hl : P.lifetime X ω with
    | top => simp [atExit_of_lifetime_eq_top V hl]
    | coe τ =>
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).ge
      filter_upwards [hTt.eventually_ge_atTop τ] with n hn
      rw [exit_withHorizon_of_lifetime_eq hl hn, atExit_of_lifetime_eq V hl]
  · rw [← lintegral_add_compl _ (measurableSet_lt_lifetime h (T n)), add_comm]
    refine add_le_add ((setLIntegral_mono' (measurableSet_lt_lifetime h (T n)).compl
      fun ω hω ↦ ?_).trans (setLIntegral_le_lintegral _ _))
      (setLIntegral_mono' (measurableSet_lt_lifetime h (T n)) fun ω hω ↦ ?_)
    · obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.1
        (((not_lt.1 hω).trans_lt (WithTop.coe_lt_top (T n))).ne)
      have h1 : τ ≤ T n := WithTop.coe_le_coe.1 (hτ.trans_le (not_lt.1 hω))
      rw [exit_withHorizon_of_lifetime_eq hτ.symm h1, atExit_of_lifetime_eq V hτ.symm]
    · rw [exit_withHorizon_of_lt_lifetime hω]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

end Perpetual

section Verification

variable {ι J A : Type*} [MeasurableSpace A] {P : ControlProblem ι J A}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ} {t₀ : ℝ≥0} {x : ι → ℝ}
  {u : ℝ≥0 → Ω → A} {X : ι → ℝ≥0 → Ω → ℝ}
variable [Fintype ι] [Fintype J] [DecidableEq ι] {hB : IsBrownianFamily B ℱ μ}
  {V V_t : ℝ × (ι → ℝ) → ℝ} {V_x : ι → ℝ × (ι → ℝ) → ℝ} {V_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
  {U : Set (ℝ × (ι → ℝ))}

omit [Fintype ι] [DecidableEq ι] in
private theorem expectedReward_eq_sub [Finite ι] (h : P.IsPerpetualControl hB t₀ x u X) :
    P.expectedReward μ t₀ u X
      = ((∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal (P.running p.1 (fun k ↦ X k p.1 p.2)
            (u p.1 p.2)) ∂(timeMeasure.prod μ) : ℝ≥0∞) : EReal)
          - ((∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal (-P.running p.1 (fun k ↦ X k p.1 p.2)
            (u p.1 p.2)) ∂(timeMeasure.prod μ) : ℝ≥0∞) : EReal)
        + (((∫⁻ ω, ENNReal.ofReal (P.exitReward X ω) ∂μ : ℝ≥0∞) : EReal)
          - ((∫⁻ ω, ENNReal.ofReal (-P.exitReward X ω) ∂μ : ℝ≥0∞) : EReal)) := by
  have hS := h.measurableSet_activeSet
  rw [← lintegral_indicator hS, ← lintegral_indicator hS]
  refine congrArg₂ (· + ·) (congrArg₂ (fun a b : ℝ≥0∞ ↦ (a : EReal) - b)
    (lintegral_congr fun p ↦ ?_) (lintegral_congr fun p ↦ ?_)) rfl
  all_goals
    by_cases hp : p ∈ P.activeSet t₀ X
    · simp only [runningReward, indicator_of_mem hp]
      rfl
    · simp only [runningReward, indicator_of_notMem hp]
      simp

omit [Fintype ι] [DecidableEq ι] in
private theorem Balanced.expectedReward_add_le [Finite ι] {v : ℝ} {g : ℝ≥0 × Ω → ℝ}
    (hb : Balanced μ v (fun p ↦ P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) g
      (P.activeSet t₀ X) (P.exitReward X)) (h : P.IsPerpetualControl hB t₀ x u X) :
    P.expectedReward μ t₀ u X + ((∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal (g p)
      ∂(timeMeasure.prod μ) : ℝ≥0∞) : EReal) ≤ v := by
  rw [expectedReward_eq_sub h]
  rw [Balanced] at hb
  generalize ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
    (P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = A at *
  generalize ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
    (-P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = B at *
  generalize ∫⁻ ω, ENNReal.ofReal (P.exitReward X ω) ∂μ = C at *
  generalize ∫⁻ ω, ENNReal.ofReal (-P.exitReward X ω) ∂μ = D at *
  generalize ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal (g p) ∂(timeMeasure.prod μ) = G at *
  by_cases hB : B = ∞
  · simp [hB]
  by_cases hD : D = ∞
  · simp [hD]
  have h1 := ne_top_of_le_ne_top (by finiteness) hb
  have hC : C ≠ ∞ := ne_top_of_le_ne_top h1 le_add_self
  have h2 := ne_top_of_le_ne_top h1 le_self_add
  have hG : G ≠ ∞ := ne_top_of_le_ne_top h2 le_add_self
  have hA : A ≠ ∞ := ne_top_of_le_ne_top (ne_top_of_le_ne_top h2 le_self_add) le_add_self
  lift A to ℝ≥0 using hA
  lift B to ℝ≥0 using hB
  lift C to ℝ≥0 using hC
  lift D to ℝ≥0 using hD
  lift G to ℝ≥0 using hG
  simp only [ENNReal.ofReal] at hb
  norm_cast at hb
  rw [← NNReal.coe_le_coe] at hb
  push_cast at hb
  rw [Real.coe_toNNReal', Real.coe_toNNReal'] at hb
  simp only [EReal.coe_nnreal_eq_coe_real]
  norm_cast
  rcases le_total 0 v with h3 | h3
  · rw [max_eq_right (by linarith), max_eq_left h3] at hb
    linarith
  · rw [max_eq_left (by linarith), max_eq_right h3] at hb
    linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem Balanced.le_expectedReward [Finite ι] {v : ℝ} {g : ℝ≥0 × Ω → ℝ}
    (hb : Balanced μ (-v) (fun p ↦ -P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) g
      (P.activeSet t₀ X) fun ω ↦ -P.exitReward X ω) (h : P.IsPerpetualControl hB t₀ x u X)
    (hJ : P.expectedReward μ t₀ u X ≠ ⊥) : (v : EReal) ≤ P.expectedReward μ t₀ u X := by
  rw [expectedReward_eq_sub h] at hJ ⊢
  simp only [Balanced, neg_neg] at hb
  replace hb := (add_le_add_left le_self_add _).trans hb
  generalize ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
    (P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = A at *
  generalize ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
    (-P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = B at *
  generalize ∫⁻ ω, ENNReal.ofReal (P.exitReward X ω) ∂μ = C at *
  generalize ∫⁻ ω, ENNReal.ofReal (-P.exitReward X ω) ∂μ = D at *
  have hB : B ≠ ∞ := fun h1 ↦ hJ (by simp [h1])
  have hD : D ≠ ∞ := fun h1 ↦ hJ (by simp [h1])
  lift B to ℝ≥0 using hB
  lift D to ℝ≥0 using hD
  by_cases hC : C = ∞
  · subst hC
    rw [EReal.coe_nnreal_eq_coe_real D, EReal.coe_ennreal_top, EReal.top_sub_coe,
      EReal.add_top_of_ne_bot]
    · exact le_top
    · by_cases hA : A = ∞
      · rw [hA, EReal.coe_ennreal_top, EReal.coe_nnreal_eq_coe_real, EReal.top_sub_coe]
        exact top_ne_bot
      · lift A to ℝ≥0 using hA
        rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
        exact EReal.coe_ne_bot _
  by_cases hA : A = ∞
  · subst hA
    lift C to ℝ≥0 using hC
    rw [EReal.coe_nnreal_eq_coe_real B, EReal.coe_ennreal_top, EReal.top_sub_coe,
      EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
      EReal.top_add_coe]
    exact le_top
  lift A to ℝ≥0 using hA
  lift C to ℝ≥0 using hC
  simp only [ENNReal.ofReal] at hb
  norm_cast at hb
  rw [← NNReal.coe_le_coe] at hb
  push_cast at hb
  rw [Real.coe_toNNReal', Real.coe_toNNReal'] at hb
  simp only [EReal.coe_nnreal_eq_coe_real]
  norm_cast
  rcases le_total 0 v with h3 | h3
  · rw [max_eq_left h3, max_eq_right (by linarith)] at hb
    linarith
  · rw [max_eq_right h3, max_eq_left (by linarith)] at hb
    linarith

omit [IsProbabilityMeasure μ] [Fintype J] [DecidableEq ι] [Fintype ι] in
/-- The expected reward is nonnegative if the running reward and the payoff are. -/
theorem expectedReward_nonneg (hr : ∀ t y a, 0 ≤ P.running t y a) (hp : ∀ t y, 0 ≤ P.payoff t y) :
    0 ≤ P.expectedReward μ t₀ u X := by
  refine add_nonneg (erealIntegral_nonneg (ae_of_all _ fun p ↦
    EReal.coe_nonneg.2 (indicator_nonneg (fun _ _ ↦ hr _ _ _) _)))
    (erealIntegral_nonneg (ae_of_all _ fun ω ↦ EReal.coe_nonneg.2 ?_))
  rw [exitReward]
  cases P.lifetime X ω with
  | top => exact le_rfl
  | coe τ => exact hp _ _

omit [Fintype J] [DecidableEq ι] [Fintype ι] in
/-- **The expected reward of an integrable reward.** If the running reward is integrable in time and
outcome and the payoff at the exit is integrable, then the expected reward is the mean of the
running reward collected along the path plus the payoff. -/
theorem expectedReward_eq_integral
    (hr : Integrable (P.runningReward t₀ u X) (timeMeasure.prod μ))
    (he : Integrable (P.exitReward X) μ) :
    P.expectedReward μ t₀ u X
      = ((∫ ω, (∫ s, P.runningReward t₀ u X (s, ω) ∂timeMeasure) + P.exitReward X ω ∂μ : ℝ)
        : EReal) := by
  rw [expectedReward, erealIntegral_coe hr, erealIntegral_coe he, ← EReal.coe_add,
    integral_prod_symm _ hr, ← integral_add hr.integral_prod_right he]

omit [DecidableEq ι] [Fintype ι] in
/-- At the exit from the domain the state under an admissible control is almost surely in `states`,
but not in the domain. -/
theorem exit_mem_states {hB : IsBrownianFamily B ℱ μ}
    (h : P.IsPerpetualControl hB t₀ x u X) :
    ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      (fun k ↦ X k τ ω) ∈ P.states ∧ (fun k ↦ X k τ ω) ∉ P.domain := by
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ (h n).mem_states] with ω hω τ hτ
  obtain ⟨n, hn⟩ := exists_nat_ge τ
  have h1 := hω n
  rw [exit_withHorizon_of_lifetime_eq hτ hn] at h1
  exact ⟨h1, hittingAfter_mem_of_isClosed P.isOpen_domain.isClosed_compl
    ((h 0).continuous_state ω) hτ⟩

/-- The problem with another running reward. -/
private def withRunning (P : ControlProblem ι J A) {f : ℝ≥0 → (ι → ℝ) → A → ℝ}
    (hf : Measurable fun q : ℝ≥0 × (ι → ℝ) × A ↦ f q.1 q.2.1 q.2.2) : ControlProblem ι J A :=
  { P with
    running := f
    measurable_running := hf }

omit [Fintype ι] [DecidableEq ι] in
/-- A control stays admissible if the running reward along its path is multiplied by a constant. -/
private theorem IsPerpetualControl.withRunning_of_eq [Finite ι]
    (h : P.IsPerpetualControl hB t₀ x u X) {f : ℝ≥0 → (ι → ℝ) → A → ℝ}
    (hf : Measurable fun q : ℝ≥0 × (ι → ℝ) × A ↦ f q.1 q.2.1 q.2.2) {c : ℝ}
    (hc : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      f p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)
        = c * P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) :
    (P.withRunning hf).IsPerpetualControl hB t₀ x u X := fun T ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h T
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
  have h9 : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure, (s, ω) ∈ P.activeSet t₀ X →
      f s (fun k ↦ X k s ω) (u s ω) = c * P.running s (fun k ↦ X k s ω) (u s ω) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((ae_restrict_iff' h.measurableSet_activeSet).1 hc))
  filter_upwards [h7, h9] with ω h10 h11
  refine (h10.const_mul c).congr ?_
  filter_upwards [ae_restrict_of_ae h11, ae_restrict_of_ae (timeMeasure.ae_ne
    ((P.withHorizon T).exit X ω)), ae_restrict_mem measurableSet_Ioc] with s h12 h13 hs
  exact (h12 ⟨hs.1, (lt_exit_withHorizon_iff.1 (hs.2.lt_of_ne h13)).2⟩).symm

omit [DecidableEq ι] in
private theorem gap_indicator (P : ControlProblem ι J A) {t : ℝ≥0} {y : ι → ℝ}
    (hy : ((t : ℝ), y) ∈ U) (a : A) :
    P.gap (U.indicator V_t) (fun i ↦ U.indicator (V_x i)) (fun i k ↦ U.indicator (V_xx i k)) t y a
      = P.gap V_t V_x V_xx t y a := by
  simp only [gap, hamiltonian, indicator_of_mem hy]

/-- The balance for a control along whose path the shortfall is nonnegative. The estimate for a
supersolution is applied to the problem whose running reward is reduced where the shortfall is
negative. -/
private theorem balanced_of_gap_nonneg (h : P.IsPerpetualControl hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain) (hU : IsOpen U)
    (hmem : ∀ t : ℝ≥0, ∀ y ∈ P.domain, ((t : ℝ), y) ∈ U) (hC : HasC12On V V_t V_x V_xx U)
    (hVc : ContinuousOn V (Ici 0 ×ˢ P.states))
    (hgap : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      0 ≤ P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X)
    (hf : ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
      (-P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) ≠ ∞) :
    Balanced μ (V ((t₀ : ℝ), x)) (fun p ↦ P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
      (fun p ↦ P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) (P.activeSet t₀ X)
      (P.atExit V X) := by
  have hr : Measurable fun q : ℝ≥0 × (ι → ℝ) × A ↦ P.running q.1 q.2.1 q.2.2
      + min (P.gap (U.indicator V_t) (fun i ↦ U.indicator (V_x i))
        (fun i k ↦ U.indicator (V_xx i k)) q.1 q.2.1 q.2.2) 0 :=
    P.measurable_running.add ((measurable_indicator_gap hU hC.continuousOn_time
      hC.continuousOn_space hC.continuousOn_space_space).min measurable_const)
  let Q : ControlProblem ι J A := P.withRunning (f := fun t y a ↦ P.running t y a
    + min (P.gap (U.indicator V_t) (fun i ↦ U.indicator (V_x i))
      (fun i k ↦ U.indicator (V_xx i k)) t y a) 0) hr
  have hQ (t : ℝ≥0) (y : ι → ℝ) (hy : y ∈ P.domain) (a : A) :
      Q.gap V_t V_x V_xx t y a = max (P.gap V_t V_x V_xx t y a) 0 := by
    have h1 : Q.gap V_t V_x V_xx t y a
        = P.gap V_t V_x V_xx t y a - min (P.gap V_t V_x V_xx t y a) 0 := by
      rw [← P.gap_indicator (hmem t y hy) a]
      simp only [Q, withRunning, gap, hamiltonian, indicator_of_mem (hmem t y hy)]
      ring
    rw [h1, sub_eq_iff_eq_add, max_add_min, add_zero]
  have hrun : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      Q.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)
        = P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) := by
    filter_upwards [hgap, ae_restrict_mem h.measurableSet_activeSet] with p h1 hp
    rw [← P.gap_indicator (hmem p.1 _ (mem_domain_of_mem_activeSet hp))] at h1
    simp only [Q, withRunning, min_eq_right h1, add_zero]
  have hf' : ∫⁻ p in Q.activeSet t₀ X, ENNReal.ofReal
      (-Q.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) ≠ ∞ := by
    refine ne_of_eq_of_ne (lintegral_congr_ae ?_) hf
    filter_upwards [hrun] with p hp
    rw [hp]
  refine (perpetual_le (P := Q) hU hmem hC hVc (fun t y hy a ↦ ?_) (h.withRunning_of_eq hr (c := 1)
    (hrun.mono fun p hp ↦ hp.trans (one_mul _).symm)) hBc hx ⟨hT.1, hT.2⟩ hf').mono hrun ?_
      (ae_of_all _ fun _ ↦ le_rfl)
  · exact (le_max_right _ _).trans_eq (hQ t y hy a).symm
  · filter_upwards [ae_restrict_mem h.measurableSet_activeSet] with p hp
    exact (le_max_left _ _).trans_eq (hQ _ _ (mem_domain_of_mem_activeSet hp) _).symm

/-- **Upper bound along one path.** Let `V` be of class `C^{1,2}` on an open set that contains the
domain at each time, and continuous on `[0, ∞) × states`. Let the shortfall `-∂ₜV - hamiltonian` of
a control be nonnegative at almost all times along its path, let `V` be at least the payoff where
the state leaves the domain, and let the negative part of `V` along the path satisfy the
transversality condition. Then the expected reward of the control plus its expected shortfall over
time is at most `V (t₀, x)`. Nothing is asked of other controls. -/
theorem IsPerpetualControl.expectedReward_add_lintegral_gap_le
    (h : P.IsPerpetualControl hB t₀ x u X) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hx : x ∈ P.domain) (hU : IsOpen U) (hmem : ∀ t : ℝ≥0, ∀ y ∈ P.domain, ((t : ℝ), y) ∈ U)
    (hC : HasC12On V V_t V_x V_xx U) (hVc : ContinuousOn V (Ici 0 ×ˢ P.states))
    (hgap : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      0 ≤ P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2))
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      P.payoff τ (fun k ↦ X k τ ω) ≤ V ((τ : ℝ), fun k ↦ X k τ ω))
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X) :
    P.expectedReward μ t₀ u X
      + ((∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
        (P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) :
          ℝ≥0∞) : EReal) ≤ (V ((t₀ : ℝ), x) : EReal) := by
  by_cases hf : ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
      (-P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = ∞
  · simp [expectedReward_eq_sub h, hf]
  refine Balanced.expectedReward_add_le ((balanced_of_gap_nonneg h hBc hx hU hmem hC hVc hgap hT
    hf).mono (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ le_rfl) ?_) h
  filter_upwards [hpay] with ω hω
  cases hl : P.lifetime X ω with
  | top => rw [atExit_of_lifetime_eq_top V hl, exitReward, hl]; rfl
  | coe τ =>
    rw [atExit_of_lifetime_eq V hl, exitReward, hl]
    exact hω τ hl

/-- **Lower bound along one path.** Let `V` be of class `C^{1,2}` on an open set that contains the
domain at each time, and continuous on `[0, ∞) × states`. Let the shortfall `-∂ₜV - hamiltonian` of
a control be at most `0` at almost all times along its path, let `V` be at most the payoff where the
state leaves the domain, and let the positive part of `V` along the path satisfy the transversality
condition. If the expected reward is not `-∞`, it is at least `V (t₀, x)`. Nothing is asked of other
controls. -/
theorem IsPerpetualControl.le_expectedReward (h : P.IsPerpetualControl hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain) (hU : IsOpen U)
    (hmem : ∀ t : ℝ≥0, ∀ y ∈ P.domain, ((t : ℝ), y) ∈ U) (hC : HasC12On V V_t V_x V_xx U)
    (hVc : ContinuousOn V (Ici 0 ×ˢ P.states))
    (hgap : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) ≤ 0)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      V ((τ : ℝ), fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (V p) 0) t₀ X)
    (hJ : P.expectedReward μ t₀ u X ≠ ⊥) :
    (V ((t₀ : ℝ), x) : EReal) ≤ P.expectedReward μ t₀ u X := by
  by_cases hA : ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
      (P.running p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = ∞
  · exact Balanced.le_expectedReward (g := fun _ ↦ 0) (by simp [Balanced, hA]) h hJ
  -- the bound for `-V` and the problem with the opposite running reward
  let Q : ControlProblem ι J A := P.withRunning (f := fun t y a ↦ -P.running t y a)
    P.measurable_running.neg
  have hneg (t : ℝ≥0) (y : ι → ℝ) (a : A) : Q.gap (fun p ↦ -V_t p) (fun i p ↦ -V_x i p)
      (fun i k p ↦ -V_xx i k p) t y a = -P.gap V_t V_x V_xx t y a := by
    simp only [Q, withRunning, gap, hamiltonian, neg_mul, Finset.sum_neg_distrib]
    ring
  have key := balanced_of_gap_nonneg (P := Q) (V := fun p ↦ -V p)
    (h.withRunning_of_eq P.measurable_running.neg (c := -1)
      (ae_of_all _ fun p ↦ (neg_one_mul _).symm)) hBc hx hU hmem hC.neg hVc.neg
    (hgap.mono fun p hp ↦ (neg_nonneg.2 hp).trans_eq (hneg _ _ _).symm)
    (by simp only [neg_neg]; exact ⟨hT.1, hT.2⟩)
    (by simp only [Q, withRunning, neg_neg]; exact hA)
  refine Balanced.le_expectedReward (key.mono (ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun _ ↦ le_rfl) ?_) h hJ
  filter_upwards [hpay] with ω hω
  cases hl : P.lifetime X ω with
  | top =>
    rw [atExit_of_lifetime_eq_top (P := Q) _ hl, exitReward, hl]
    exact neg_zero.le
  | coe τ =>
    rw [atExit_of_lifetime_eq (P := Q) _ hl, exitReward, hl]
    exact neg_le_neg (hω τ hl)

/-- **The value of a control on an infinite horizon.** Let `V` be of class `C^{1,2}` on an open set
that contains the domain at each time, and continuous on `[0, ∞) × states`. Let the shortfall
`-∂ₜV - hamiltonian` of a control be `0` at almost all times along its path, let `V` be the payoff
where the state leaves the domain, and let both parts of `V` along the path satisfy the
transversality condition. If the expected reward of the control is not `-∞`, it is `V (t₀, x)`. The
control need not be optimal. -/
theorem IsPerpetualControl.expectedReward_eq (h : P.IsPerpetualControl hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain) (hU : IsOpen U)
    (hmem : ∀ t : ℝ≥0, ∀ y ∈ P.domain, ((t : ℝ), y) ∈ U) (hC : HasC12On V V_t V_x V_xx U)
    (hVc : ContinuousOn V (Ici 0 ×ˢ P.states))
    (hgap : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) = 0)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      P.payoff τ (fun k ↦ X k τ ω) = V ((τ : ℝ), fun k ↦ X k τ ω))
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X)
    (hT' : P.IsTransversal ℱ μ (fun p ↦ max (V p) 0) t₀ X)
    (hJ : P.expectedReward μ t₀ u X ≠ ⊥) : P.expectedReward μ t₀ u X = V ((t₀ : ℝ), x) :=
  ((le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans
    (h.expectedReward_add_lintegral_gap_le hBc hx hU hmem hC hVc (hgap.mono fun _ hp ↦ hp.ge)
      (hpay.mono fun _ hω τ hτ ↦ (hω τ hτ).le) hT)).antisymm
    (h.le_expectedReward hBc hx hU hmem hC hVc (hgap.mono fun _ hp ↦ hp.le)
      (hpay.mono fun _ hω τ hτ ↦ (hω τ hτ).ge) hT' hJ)

/-- **Verification theorem on an infinite horizon, upper bound.** Let `V` be a supersolution of the
Hamilton–Jacobi–Bellman equation in the domain that is at least the payoff outside, and let its
negative part along the path of an admissible control satisfy the transversality condition. Then
the expected reward of the control plus its expected shortfall over time is at most `V (t₀, x)`. No
reward has to be integrable: the expected reward is a number in `[-∞, ∞]`. -/
theorem IsPerpetualSupersolution.expectedReward_add_lintegral_gap_le
    (hV : P.IsPerpetualSupersolution V V_t V_x V_xx U) (h : P.IsPerpetualControl hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X) :
    P.expectedReward μ t₀ u X
      + ((∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
        (P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) :
          ℝ≥0∞) : EReal) ≤ (V ((t₀ : ℝ), x) : EReal) :=
  h.expectedReward_add_lintegral_gap_le hBc hx hV.isOpen hV.mem hV.hasC12On hV.continuousOn
    ((ae_restrict_mem h.measurableSet_activeSet).mono fun _ hp ↦
      hV.gap_nonneg _ _ (mem_domain_of_mem_activeSet hp) _)
    ((exit_mem_states h).mono fun _ hω τ hτ ↦ hV.payoff_le τ _ (hω τ hτ).1 (hω τ hτ).2) hT

/-- The expected reward of a control is at most the value of a supersolution whose negative part
along the path satisfies the transversality condition. -/
theorem IsPerpetualSupersolution.expectedReward_le
    (hV : P.IsPerpetualSupersolution V V_t V_x V_xx U) (h : P.IsPerpetualControl hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X) :
    P.expectedReward μ t₀ u X ≤ (V ((t₀ : ℝ), x) : EReal) :=
  (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans
    (hV.expectedReward_add_lintegral_gap_le h hBc hx hT)

/-- **Attainment only by maximisers.** Let the negative part of a supersolution along the path of a
control satisfy the transversality condition. If the expected reward of the control is the value of
the supersolution, then the control attains the maximum in the Hamilton–Jacobi–Bellman equation at
almost all times before the state leaves the domain. -/
theorem IsPerpetualSupersolution.gap_ae_eq_zero
    (hV : P.IsPerpetualSupersolution V V_t V_x V_xx U) (h : P.IsPerpetualControl hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X)
    (heq : P.expectedReward μ t₀ u X = V ((t₀ : ℝ), x)) :
    ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) = 0 := by
  have h1 := hV.expectedReward_add_lintegral_gap_le h hBc hx hT
  rw [heq] at h1
  have h2 : ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
      (P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = 0 := by
    generalize ∫⁻ p in P.activeSet t₀ X, ENNReal.ofReal
      (P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2)) ∂(timeMeasure.prod μ) = G at h1
    by_cases hG : G = ∞
    · simp [hG] at h1
    lift G to ℝ≥0 using hG
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have h3 : (G : ℝ) = 0 := le_antisymm (by linarith) G.coe_nonneg
    exact_mod_cast h3
  have hS := h.measurableSet_activeSet
  have hm := (measurable_gap (h 0) hV.isOpen hV.hasC12On).ennreal_ofReal
  have he {p : ℝ≥0 × Ω} (hp : p ∈ P.activeSet t₀ X) :
      P.gap (U.indicator V_t) (fun i ↦ U.indicator (V_x i)) (fun i k ↦ U.indicator (V_xx i k)) p.1
        (fun k ↦ X k p.1 p.2) (u p.1 p.2)
      = P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) :=
    P.gap_indicator (hV.mem p.1 _ (mem_domain_of_mem_activeSet hp)) _
  rw [setLIntegral_congr_fun hS fun p hp ↦ congrArg ENNReal.ofReal (he hp).symm,
    lintegral_eq_zero_iff hm] at h2
  filter_upwards [h2, ae_restrict_mem hS] with p h3 hp
  refine le_antisymm (ENNReal.ofReal_eq_zero.1 ((congrArg ENNReal.ofReal (he hp).symm).trans h3))
    (hV.gap_nonneg _ _ (mem_domain_of_mem_activeSet hp) _)

/-- **Verification theorem on an infinite horizon, lower bound.** Let a control attain the maximum
in the Hamilton–Jacobi–Bellman equation for the supersolution `V` at almost all times, let `V` be at
most the payoff where the state leaves the domain, and let the positive part of `V` along the path
satisfy the transversality condition. If the expected reward is not `-∞`, it is at least
`V (t₀, x)`. That `V` is a supersolution is not needed, see
`IsPerpetualControl.le_expectedReward`. -/
theorem IsPerpetualSupersolution.le_expectedReward
    (hV : P.IsPerpetualSupersolution V V_t V_x V_xx U) (h : P.IsPerpetualControl hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain)
    (hgap : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) = 0)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      V ((τ : ℝ), fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (V p) 0) t₀ X)
    (hJ : P.expectedReward μ t₀ u X ≠ ⊥) :
    (V ((t₀ : ℝ), x) : EReal) ≤ P.expectedReward μ t₀ u X :=
  h.le_expectedReward hBc hx hV.isOpen hV.mem hV.hasC12On hV.continuousOn
    (hgap.mono fun _ hp ↦ hp.le) hpay hT hJ

/-- **Verification theorem on an infinite horizon.** If the conditions of the upper and of the lower
bound hold for a control, its expected reward is `V (t₀, x)`. -/
theorem IsPerpetualSupersolution.expectedReward_eq
    (hV : P.IsPerpetualSupersolution V V_t V_x V_xx U) (h : P.IsPerpetualControl hB t₀ x u X)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain)
    (hgap : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) = 0)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      V ((τ : ℝ), fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X)
    (hT' : P.IsTransversal ℱ μ (fun p ↦ max (V p) 0) t₀ X)
    (hJ : P.expectedReward μ t₀ u X ≠ ⊥) : P.expectedReward μ t₀ u X = V ((t₀ : ℝ), x) :=
  (hV.expectedReward_le h hBc hx hT).antisymm (hV.le_expectedReward h hBc hx hgap hpay hT' hJ)

/-- **The value function of a problem on an infinite horizon.** Let `V` be a supersolution of the
Hamilton–Jacobi–Bellman equation, and `𝒜` a class of controls with their states along which the
negative part of `V` satisfies the transversality condition. If one of them attains the maximum in
the equation, collects the payoff `V` at the exit, has an expected reward other than `-∞`, and the
positive part of `V` satisfies the transversality condition along its path, then `V (t₀, x)` is the
greatest expected reward over the class. -/
theorem IsPerpetualSupersolution.isGreatest
    (hV : P.IsPerpetualSupersolution V V_t V_x V_xx U)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hx : x ∈ P.domain)
    {𝒜 : (ℝ≥0 → Ω → A) → (ι → ℝ≥0 → Ω → ℝ) → Prop}
    (h𝒜 : ∀ u X, 𝒜 u X → P.IsPerpetualControl hB t₀ x u X ∧
      P.IsTransversal ℱ μ (fun p ↦ max (-V p) 0) t₀ X) (hu : 𝒜 u X)
    (hgap : ∀ᵐ p ∂(timeMeasure.prod μ).restrict (P.activeSet t₀ X),
      P.gap V_t V_x V_xx p.1 (fun k ↦ X k p.1 p.2) (u p.1 p.2) = 0)
    (hpay : ∀ᵐ ω ∂μ, ∀ τ : ℝ≥0, P.lifetime X ω = τ →
      V ((τ : ℝ), fun k ↦ X k τ ω) ≤ P.payoff τ fun k ↦ X k τ ω)
    (hT : P.IsTransversal ℱ μ (fun p ↦ max (V p) 0) t₀ X)
    (hJ : P.expectedReward μ t₀ u X ≠ ⊥) :
    IsGreatest {r | ∃ w Y, 𝒜 w Y ∧ r = P.expectedReward μ t₀ w Y} (V ((t₀ : ℝ), x) : EReal) := by
  refine ⟨⟨u, X, hu, (hV.expectedReward_eq (h𝒜 u X hu).1 hBc hx hgap hpay (h𝒜 u X hu).2 hT
    hJ).symm⟩, ?_⟩
  rintro _ ⟨w, Y, hw, rfl⟩
  exact hV.expectedReward_le (h𝒜 w Y hw).1 hBc hx (h𝒜 w Y hw).2

omit [Fintype ι] [DecidableEq ι] in
/-- **Transversality from domination.** Let `Y` be continuous on `[0, ∞) × states`. Suppose that for
each `T` the values `|Y (t, X_t)|`, `t ≤ T`, taken in `states`, are below one integrable variable,
and that on the event that the state is still in the domain at the time `T` the mean of
`Y (T, X_T)` tends to `0`. Then `Y` satisfies the transversality condition along the path. -/
theorem IsPerpetualControl.isTransversal_of_dominated [Finite ι]
    (h : P.IsPerpetualControl hB t₀ x u X) (hx : x ∈ P.domain) {Y : ℝ × (ι → ℝ) → ℝ}
    (hY : ContinuousOn Y (Ici 0 ×ˢ P.states))
    (hdom : ∀ T : ℝ≥0, ∃ M : Ω → ℝ, Integrable M μ ∧ ∀ᵐ ω ∂μ, ∀ t ≤ T,
      (fun k ↦ X k t ω) ∈ P.states → |Y ((t : ℝ), fun k ↦ X k t ω)| ≤ M ω)
    (hlim : Tendsto (fun T : ℝ≥0 ↦ ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < P.lifetime X ω},
      ENNReal.ofReal (Y ((T : ℝ), fun k ↦ X k T ω)) ∂μ) atTop (𝓝 0)) :
    P.IsTransversal ℱ μ Y t₀ X := by
  refine ⟨fun T ↦ ?_, hlim.liminf_eq⟩
  obtain ⟨M, hM, hMb⟩ := hdom T
  have hm (σ : {σ : Ω → ℝ≥0 // IsStop ℱ σ ∧
      ∀ ω, t₀ ≤ σ ω ∧ σ ω ≤ (P.withHorizon T).exit X ω}) :
      AEStronglyMeasurable (fun ω ↦ Y ((σ.1 ω : ℝ), fun k ↦ X k (σ.1 ω) ω)) μ :=
    (aemeasurable_value (h T) hx hY (measurable_of_Iic fun r ↦ ℱ.le r _ (σ.2.1 r))
      fun ω ↦ (σ.2.2 ω).2).aestronglyMeasurable
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hm fun ε hε ↦ ?_
  obtain ⟨C, hC⟩ := (uniformIntegrable_const (ι := Unit) le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hM)).spec one_ne_zero ENNReal.one_ne_top
    hε
  refine ⟨C, fun σ ↦ (eLpNorm_mono_ae ((hm σ).indicator₀
    (nullMeasurableSet_le aemeasurable_const (hm σ).aemeasurable.nnNorm)) ?_).trans (hC ())⟩
  filter_upwards [ae_mem_and_tendsto (h T) hY, hMb] with ω hω hω'
  by_cases hc : C ≤ ‖Y ((σ.1 ω : ℝ), fun k ↦ X k (σ.1 ω) ω)‖₊
  · have h1 : ‖Y ((σ.1 ω : ℝ), fun k ↦ X k (σ.1 ω) ω)‖ ≤ ‖M ω‖ :=
      (hω' _ ((σ.2.2 ω).2.trans ((P.withHorizon T).exit_le X ω))
        (hω.1 _ (σ.2.2 ω).2)).trans (le_abs_self _)
    have h2 : C ≤ ‖M ω‖₊ := hc.trans h1
    rwa [indicator_of_mem (s := {ω | C ≤ ‖Y ((σ.1 ω : ℝ), fun k ↦ X k (σ.1 ω) ω)‖₊}) hc,
      indicator_of_mem (s := {ω | C ≤ ‖M ω‖₊}) h2]
  · rw [indicator_of_notMem (s := {ω | C ≤ ‖Y ((σ.1 ω : ℝ), fun k ↦ X k (σ.1 ω) ω)‖₊}) hc,
      norm_zero]
    exact norm_nonneg _

omit [Fintype ι] [DecidableEq ι] in
/-- **Transversality for a bounded function that vanishes at infinity.** Let `Y` be continuous on
`[0, ∞) × states`. If `|Y (t, ·)| ≤ b t` on `states` with a bounded `b` that tends to `0`, then `Y`
satisfies the transversality condition along every admissible path. -/
theorem IsPerpetualControl.isTransversal [Finite ι] (h : P.IsPerpetualControl hB t₀ x u X)
    (hx : x ∈ P.domain) {Y : ℝ × (ι → ℝ) → ℝ} (hY : ContinuousOn Y (Ici 0 ×ˢ P.states))
    {b : ℝ≥0 → ℝ} (hYb : ∀ t : ℝ≥0, ∀ y ∈ P.states, |Y (t, y)| ≤ b t) {C : ℝ} (hbC : ∀ t, b t ≤ C)
    (hb : Tendsto b atTop (𝓝 0)) : P.IsTransversal ℱ μ Y t₀ X := by
  refine h.isTransversal_of_dominated hx hY (fun T ↦ ⟨fun _ ↦ C, integrable_const C,
    ae_of_all _ fun ω t _ hy ↦ (hYb t _ hy).trans (hbC t)⟩) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hb) (fun _ ↦ zero_le) fun T ↦ ?_
  refine (setLIntegral_mono' (measurableSet_lt_lifetime h T) fun ω hω ↦
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hYb T _ (P.domain_subset ?_)))).trans ?_
  · exact mem_domain_of_lt_exit (P := P.withHorizon (T + 1))
      (lt_exit_withHorizon_iff.2 ⟨lt_add_one T, hω⟩)
  · rw [setLIntegral_const]
    exact mul_le_of_le_one_right' prob_le_one

omit [Fintype ι] [DecidableEq ι] in
/-- **States from an Itô differential.** A continuous adapted process from `x` at the time `0` with
the Itô differential `dXⁱ = drift i dt + ∑ⱼ noise i j dBʲ` for a predictable control, the
coefficients taken along the path, is the state of this control, if the running reward is integrable
in time along the path up to each `T`, and the state is in `states` at its exit from the domain or
at `T`. -/
theorem IsPerpetualControl.of_hasItoDifferential [Finite ι]
    (hu : Measurable[ℱ.predictable] (Function.uncurry u)) (hX : ∀ i, StronglyAdapted ℱ (X i))
    (hXc : ∀ i ω, Continuous fun t ↦ X i t ω) (hx : ∀ i ω, X i 0 ω = x i)
    (hS : ∀ᵐ ω ∂μ, ∀ T, (fun i ↦ X i ((P.withHorizon T).exit X ω) ω) ∈ P.states)
    (hr : ∀ᵐ ω ∂μ, ∀ T, IntegrableOn (fun s ↦ P.running s (fun k ↦ X k s ω) (u s ω)) (Ioc 0 T)
      timeMeasure)
    (h : ∀ T i, HasItoDifferential hB T (X i) (fun t ω ↦ P.drift i t (fun k ↦ X k t ω) (u t ω))
      fun j t ω ↦ P.noise i j t (fun k ↦ X k t ω) (u t ω)) :
    P.IsPerpetualControl hB 0 x u X := fun T ↦ by
  choose y a b hb _ _ hai hae hbe heq using h T
  have hle (ω : Ω) := (P.withHorizon T).exit_le X ω
  refine ⟨hu, hX, hXc, fun t ht i ω ↦ by rw [nonpos_iff_eq_zero.1 ht, hx], hS.mono fun ω hω ↦ hω T,
    ?_, hr.mono fun ω hω ↦ (hω T).mono_set (Ioc_subset_Ioc_right (hle ω)), b, hb, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hae] with ω hω i
    exact IntegrableOn.mono_set ((hai i ω).congr (hω i)) (Ioc_subset_Ioc_right (hle ω))
  · filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hbe i)] with ω hω
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (hle ω)) le_rfl)
      (ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hω i j)
  · filter_upwards [ae_all_iff.2 hae, ae_all_iff.2 heq] with ω h1 h2 t _ ht i
    have ht' := ht.trans (hle ω)
    have h3 : ∫ s in Ioc 0 t, a i s ω ∂timeMeasure
        = ∫ s in Ioc 0 t, P.drift i s (fun k ↦ X k s ω) (u s ω) ∂timeMeasure :=
      integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht') le_rfl) (h1 i))
    have h4 := h2 i t ht'
    have h5 := h2 i 0 zero_le
    rw [hx, AdaptedDrift.driftPath, Ioc_self, setIntegral_empty] at h5
    rw [AdaptedDrift.driftPath, h3] at h4
    have key {x y D N N₀ : ℝ} (h : x = y + 0 + N₀) : y + D + N = x + D + (N - N₀) := by
      rw [h]; ring
    rw [Finset.sum_sub_distrib]
    exact h4.trans (key h5)

end Verification

end ControlProblem

end MathFinLib.StochasticControl
