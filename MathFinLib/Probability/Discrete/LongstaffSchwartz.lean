/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Probability.Discrete.LongstaffSchwartz.Population

/-!
# Population Longstaff-Schwartz convergence

For adapted square-integrable discounted rewards on a filtered probability space, nested
finite-dimensional regression spaces measurable at each decision date and approximating
the exact Snell continuations produce stopping rules whose expected rewards converge to
the Snell value. Density in each date's
measurable `L2` space is a sufficient special case. Regressions use all paths and exact
population projections. Simulated-sample convergence is not asserted.

## Main definitions

* `LongstaffSchwartz.timeAux`: the backward exercise rule.
* `LongstaffSchwartz.rule`: the resulting finite-horizon `StoppingRule`.

## Main results

* `LongstaffSchwartz.regression_future_payoff`: regression of future realized cashflows
  agrees with the regression used in the population recursion.
* `LongstaffSchwartz.valueAux_tendsto_of_mem_closure`: conditional policy values converge in
  `L2` when the regression spaces approximate the exact continuations.
* `LongstaffSchwartz.integral_rule_payoff_tendsto_of_mem_closure`: expected stopped rewards
  converge to the existing `stoppingValue` under the same approximation hypothesis.
* `LongstaffSchwartz.integral_rule_payoff_tendsto`: density in each date's measurable `L2`
  space suffices for expected-payoff convergence.

## References

* [Clement, Lamberton and Protter, *An analysis of a least squares regression method for
  American option pricing*][ClementLambertonProtter2002].
* [Longstaff and Schwartz, *Valuing American Options by Simulation: A Simple Least-Squares
  Approach*][LongstaffSchwartz2001].

## Tags

Longstaff-Schwartz, population regression, Bermudan option, optimal stopping, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.LongstaffSchwartz

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
  (Z : ℕ → Ω → ℝ) (ha : Adapted 𝓕 Z) (hZ : ∀ i, MemLp (Z i) 2 P)
  (K : ℕ → Submodule ℝ (Lp ℝ 2 P)) [∀ i, (K i).HasOrthogonalProjection]

/-- Exercise region with `n + 1` steps left at the current date. -/
noncomputable def exerciseSet (n i : ℕ) : Set Ω :=
  {ω | regression P 𝓕 i (K i)
    ((valueAux P 𝓕 Z ha hZ K n (i + 1)).2.2.toLp
      (valueAux P 𝓕 Z ha hZ K n (i + 1)).1) ω ≤ Z i ω}

theorem measurableSet_exerciseSet (n i : ℕ) :
    MeasurableSet[𝓕 i] (exerciseSet P 𝓕 Z ha hZ K n i) :=
  measurableSet_le (measurable_regression P 𝓕 i (K i) _) (ha i)

@[simp] theorem valueAux_zero (i : ℕ) :
    (valueAux P 𝓕 Z ha hZ K 0 i).1 = Z i := rfl

open Classical in
theorem valueAux_succ (n i : ℕ) :
    (valueAux P 𝓕 Z ha hZ K (n + 1) i).1 =
      (exerciseSet P 𝓕 Z ha hZ K n i).piecewise (Z i)
        (P[(valueAux P 𝓕 Z ha hZ K n (i + 1)).1 | 𝓕 i]) := rfl

open Classical in
/-- The policy uses the same exercise decision as `valueAux` and otherwise follows
the next date's policy. Its terminal date is `i + n`. -/
noncomputable def timeAux : ℕ → ℕ → Ω → ℕ
  | 0, i => fun _ ↦ i
  | n + 1, i => (exerciseSet P 𝓕 Z ha hZ K n i).piecewise
      (fun _ ↦ i) (timeAux n (i + 1))

theorem le_timeAux (n i : ℕ) (ω : Ω) :
    i ≤ timeAux P 𝓕 Z ha hZ K n i ω := by
  classical
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases hω : ω ∈ exerciseSet P 𝓕 Z ha hZ K n i
    · simp [timeAux, Set.piecewise, hω]
    · simpa [timeAux, Set.piecewise, hω] using
        (Nat.le_succ i).trans (ih (i + 1))

theorem timeAux_le (n i : ℕ) (ω : Ω) :
    timeAux P 𝓕 Z ha hZ K n i ω ≤ i + n := by
  classical
  induction n generalizing i with
  | zero => simp [timeAux]
  | succ n ih =>
    by_cases hω : ω ∈ exerciseSet P 𝓕 Z ha hZ K n i
    · simp [timeAux, Set.piecewise, hω]
    · simpa [timeAux, Set.piecewise, hω, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using ih (i + 1)

theorem timeAux_stopping (n i : ℕ) :
    IsStoppingTime 𝓕 (fun ω ↦ (timeAux P 𝓕 Z ha hZ K n i ω : WithTop ℕ)) := by
  classical
  induction n generalizing i with
  | zero => simpa [timeAux] using isStoppingTime_const 𝓕 i
  | succ n ih =>
    have htime : (fun ω ↦ (timeAux P 𝓕 Z ha hZ K (n + 1) i ω : WithTop ℕ)) =
        (exerciseSet P 𝓕 Z ha hZ K n i).piecewise (fun _ ↦ (i : WithTop ℕ))
          (fun ω ↦ (timeAux P 𝓕 Z ha hZ K n (i + 1) ω : WithTop ℕ)) := by
      funext ω
      by_cases hω : ω ∈ exerciseSet P 𝓕 Z ha hZ K n i <;>
        simp [timeAux, Set.piecewise, hω]
    rw [htime]
    exact (isStoppingTime_const 𝓕 i).piecewise_of_le (ih (i + 1))
      (fun _ ↦ le_rfl)
      (fun ω ↦ WithTop.coe_le_coe.mpr
        ((Nat.le_succ i).trans (le_timeAux P 𝓕 Z ha hZ K n (i + 1) ω)))
      (measurableSet_exerciseSet P 𝓕 Z ha hZ K n i)

theorem memLp_timeAux_payoff (n i : ℕ) :
    MemLp (fun ω ↦ Z (timeAux P 𝓕 Z ha hZ K n i ω) ω) 2 P := by
  convert! memLp_stoppedValue (timeAux_stopping P 𝓕 Z ha hZ K n i) hZ
    (fun ω ↦ WithTop.coe_le_coe.mpr (timeAux_le P 𝓕 Z ha hZ K n i ω)) using 1

open Classical in
theorem timeAux_payoff_succ (n i : ℕ) :
    (fun ω ↦ Z (timeAux P 𝓕 Z ha hZ K (n + 1) i ω) ω) =
      (exerciseSet P 𝓕 Z ha hZ K n i).piecewise (Z i)
        (fun ω ↦ Z (timeAux P 𝓕 Z ha hZ K n (i + 1) ω) ω) := by
  funext ω
  by_cases hω : ω ∈ exerciseSet P 𝓕 Z ha hZ K n i <;>
    simp [timeAux, Set.piecewise, hω]

variable [IsProbabilityMeasure P]

/-- The backward policy value is the conditional expectation of its actual stopped
reward. This identifies the conditional-evaluation recursion with a feasible policy. -/
theorem condExp_timeAux_payoff (n i : ℕ) :
    P[fun ω ↦ Z (timeAux P 𝓕 Z ha hZ K n i ω) ω | 𝓕 i] =ᵐ[P]
      (valueAux P 𝓕 Z ha hZ K n i).1 := by
  classical
  induction n generalizing i with
  | zero =>
    simpa [timeAux] using
      (condExp_of_stronglyMeasurable (𝓕.le i) (ha i).stronglyMeasurable
        ((hZ i).integrable (by norm_num))).eventuallyEq
  | succ n ih =>
    have htower :
        P[fun ω ↦ Z (timeAux P 𝓕 Z ha hZ K n (i + 1) ω) ω | 𝓕 i] =ᵐ[P]
          P[(valueAux P 𝓕 Z ha hZ K n (i + 1)).1 | 𝓕 i] :=
      (condExp_condExp_of_le (𝓕.mono (Nat.le_succ i)) (𝓕.le (i + 1))).symm.trans
        (condExp_congr_ae (ih (i + 1)))
    have hs := measurableSet_exerciseSet P 𝓕 Z ha hZ K n i
    have hf := (hZ i).integrable (by norm_num)
    have hg := (memLp_timeAux_payoff P 𝓕 Z ha hZ K n (i + 1)).integrable (by norm_num)
    rw [timeAux_payoff_succ, valueAux_succ, ← Set.indicator_add_compl_eq_piecewise]
    filter_upwards [condExp_add (hf.indicator ((𝓕.le i) _ hs))
        (hg.indicator ((𝓕.le i) _ hs.compl)) (𝓕 i),
      condExp_indicator hf hs, condExp_indicator hg hs.compl, htower]
      with ω hadd hfω hgω htω
    rw [Pi.add_apply, hfω, hgω,
      condExp_of_stronglyMeasurable (𝓕.le i) (ha i).stronglyMeasurable hf] at hadd
    rw [hadd]
    by_cases hω : ω ∈ exerciseSet P 𝓕 Z ha hZ K n i <;>
      simp [Set.piecewise, hω, htω]

/-- The fitted continuation is exactly the population regression of the future realized
stopped reward. Thus `valueAux` evaluates the Longstaff-Schwartz cashflow policy. -/
theorem regression_future_payoff (n i : ℕ)
    (hK : K i ≤ lpMeas ℝ ℝ (𝓕 i) 2 P) :
    regression P 𝓕 i (K i)
      ((memLp_timeAux_payoff P 𝓕 Z ha hZ K n (i + 1)).toLp
        (fun ω ↦ Z (timeAux P 𝓕 Z ha hZ K n (i + 1) ω) ω)) =
      regression P 𝓕 i (K i)
        ((valueAux P 𝓕 Z ha hZ K n (i + 1)).2.2.toLp
          (valueAux P 𝓕 Z ha hZ K n (i + 1)).1) := by
  let f := fun ω ↦ Z (timeAux P 𝓕 Z ha hZ K n (i + 1) ω) ω
  have hf : MemLp f 2 P := memLp_timeAux_payoff P 𝓕 Z ha hZ K n (i + 1)
  have hvalue :
      (valueAux P 𝓕 Z ha hZ K n (i + 1)).2.2.toLp
          (valueAux P 𝓕 Z ha hZ K n (i + 1)).1 =
        (hf.condExp (m := 𝓕 (i + 1)) (by norm_num)).toLp (P[f | 𝓕 (i + 1)]) := by
    exact MemLp.toLp_congr _ _
      (condExp_timeAux_payoff P 𝓕 Z ha hZ K n (i + 1)).symm
  rw [hvalue, regression_condExp P 𝓕 (Nat.le_succ i) (K i) hK f hf]

/-- Expected realized reward equals expected conditional policy value at every start date. -/
theorem integral_timeAux_payoff (n i : ℕ) :
    (∫ ω, Z (timeAux P 𝓕 Z ha hZ K n i ω) ω ∂P) =
      ∫ ω, (valueAux P 𝓕 Z ha hZ K n i).1 ω ∂P := by
  rw [← integral_condExp (𝓕.le i)]
  exact integral_congr_ae (condExp_timeAux_payoff P 𝓕 Z ha hZ K n i)

/-- The population regression policy, packaged in the library's finite-horizon rule type. -/
noncomputable def rule (N : ℕ) : StoppingRule 𝓕 N where
  time := timeAux P 𝓕 Z ha hZ K N 0
  stopping := timeAux_stopping P 𝓕 Z ha hZ K N 0
  le_horizon ω := by simpa using timeAux_le P 𝓕 Z ha hZ K N 0 ω

theorem integral_rule_payoff (N : ℕ) :
    (∫ ω, Z ((rule P 𝓕 Z ha hZ K N).time ω) ω ∂P) =
      ∫ ω, (valueAux P 𝓕 Z ha hZ K N 0).1 ω ∂P :=
  integral_timeAux_payoff P 𝓕 Z ha hZ K N 0

/-- The policy value is bounded by the existing optimal-stopping value. -/
theorem integral_valueAux_le_stoppingValue (N : ℕ) :
    (∫ ω, (valueAux P 𝓕 Z ha hZ K N 0).1 ω ∂P) ≤ stoppingValue P 𝓕 Z N := by
  rw [← integral_rule_payoff P 𝓕 Z ha hZ K N,
    stoppingValue_eq_integral_snellEnvelope ha
      (fun i ↦ (hZ i).integrable (by norm_num)) N]
  exact expected_discrete_payoff_le_snellEnvelope ha
    (fun i ↦ (hZ i).integrable (by norm_num))
    (rule P 𝓕 Z ha hZ K N).stopping (rule P 𝓕 Z ha hZ K N).le_horizon
    fun _ ↦ .inl (Set.mem_univ _)

end MathFinLib.LongstaffSchwartz

namespace MathFinLib.LongstaffSchwartz

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (Z : ℕ → Ω → ℝ)
  (ha : Adapted 𝓕 Z) (hZ : ∀ i, MemLp (Z i) 2 P)
  (K : ℕ → ℕ → Submodule ℝ (Lp ℝ 2 P))
  [∀ i m, FiniteDimensional ℝ (K i m)]
  (hK : ∀ i m, K i m ≤ lpMeas ℝ ℝ (𝓕 i) 2 P)
  (hmono : ∀ i, Monotone (K i))

include hK hmono

/-- Approximability of the exact continuation values suffices for population policy-value
convergence. The spaces may be smaller than the full information space at each date. -/
theorem valueAux_tendsto_of_mem_closure (N : ℕ)
    (happrox : ∀ j < N,
      (condExpL2 ℝ ℝ (𝓕.le j) ((memLp_snellEnvelope 𝓕 Z hZ N (j + 1)).toLp
        (snellEnvelope P 𝓕 Set.univ Z N (j + 1))) : Lp ℝ 2 P) ∈
          (⨆ m, K j m).topologicalClosure)
    (n i : ℕ) (horizon : i + n = N) :
    Tendsto (fun m ↦ (valueAux P 𝓕 Z ha hZ (fun j ↦ K j m) n i).2.2.toLp
      (valueAux P 𝓕 Z ha hZ (fun j ↦ K j m) n i).1) atTop
      (𝓝 ((memLp_snellEnvelopeAux 𝓕 Z hZ n i).toLp
        (snellEnvelopeAux P 𝓕 Set.univ Z n i))) := by
  induction n generalizing i with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    let v (m : ℕ) := valueAux P 𝓕 Z ha hZ (fun j ↦ K j m) n (i + 1)
    let u := snellEnvelopeAux P 𝓕 Set.univ Z n (i + 1)
    have hu : MemLp u 2 P := memLp_snellEnvelopeAux 𝓕 Z hZ n (i + 1)
    have hv : Tendsto (fun m ↦ (v m).2.2.toLp (v m).1) atTop
        (𝓝 (hu.toLp u)) := ih (i + 1) (by omega)
    have hc : Tendsto (fun m ↦ ((v m).2.2.condExp (m := 𝓕 i) (by norm_num)).toLp
        (P[(v m).1 | 𝓕 i])) atTop
        (𝓝 ((hu.condExp (m := 𝓕 i) (by norm_num)).toLp (P[u | 𝓕 i]))) := by
      have heq : (fun m ↦ ((v m).2.2.condExp (m := 𝓕 i) (by norm_num)).toLp
          (P[(v m).1 | 𝓕 i])) =
          fun m ↦ (condExpL2 ℝ ℝ (𝓕.le i) ((v m).2.2.toLp (v m).1) : Lp ℝ 2 P) :=
        funext fun m ↦ toLp_condExp P 𝓕 i (v m).1 (v m).2.2
      rw [heq, toLp_condExp P 𝓕 i u hu]
      exact (((lpMeas ℝ ℝ (𝓕 i) 2 P).subtypeL.comp
        (condExpL2 ℝ ℝ (𝓕.le i))).continuous.tendsto _).comp hv
    have hu_eq : snellEnvelope P 𝓕 Set.univ Z N (i + 1) = u := by
      dsimp only [snellEnvelope, u]
      rw [min_eq_left (show i + 1 ≤ N by omega)]
      congr 1
      omega
    have happrox_i : (condExpL2 ℝ ℝ (𝓕.le i) (hu.toLp u) : Lp ℝ 2 P) ∈
        (⨆ m, K i m).topologicalClosure := by
      simpa only [hu_eq] using happrox i (by omega)
    have hr := regression_tendsto_of_mem_closure P 𝓕 i (K i) (hK i) (hmono i)
      happrox_i hv
    have hr' : Tendsto (fun m ↦ (memLp_regression P 𝓕 i (K i m)
        ((v m).2.2.toLp (v m).1)).toLp
          (regression P 𝓕 i (K i m) ((v m).2.2.toLp (v m).1))) atTop
        (𝓝 ((hu.condExp (m := 𝓕 i) (by norm_num)).toLp (P[u | 𝓕 i]))) := by
      have heq : ((Lp.memLp (hu.toLp u)).condExp (m := 𝓕 i) (by norm_num)).toLp
          (P[(hu.toLp u : Ω → ℝ) | 𝓕 i]) =
          (hu.condExp (m := 𝓕 i) (by norm_num)).toLp (P[u | 𝓕 i]) :=
        MemLp.toLp_congr _ _ (condExp_congr_ae hu.coeFn_toLp)
      rwa [heq] at hr
    have hstep := exercise_tendsto (hZ i) (hu.condExp (m := 𝓕 i) (by norm_num))
      (fun m ↦ memLp_regression P 𝓕 i (K i m) ((v m).2.2.toLp (v m).1))
      (fun m ↦ (v m).2.2.condExp (m := 𝓕 i) (by norm_num))
      (fun m ↦ (valueAux P 𝓕 Z ha hZ (fun j ↦ K j m) (n + 1) i).2.2) hc hr'
    convert hstep using 1
    · funext m
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall fun ω ↦ by
        rw [valueAux_succ]
        simp only [Set.piecewise, exerciseSet]
        rfl
    · congr 1
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall fun ω ↦
        congrFun (snellEnvelopeAux_succ_of_mem (Set.mem_univ i)) ω

/-- Expected stopped rewards converge to the optimal-stopping value when the regression
spaces can approximate each exact continuation. No sampling limit is asserted. -/
theorem integral_rule_payoff_tendsto_of_mem_closure (N : ℕ)
    (happrox : ∀ j < N,
      (condExpL2 ℝ ℝ (𝓕.le j) ((memLp_snellEnvelope 𝓕 Z hZ N (j + 1)).toLp
        (snellEnvelope P 𝓕 Set.univ Z N (j + 1))) : Lp ℝ 2 P) ∈
          (⨆ m, K j m).topologicalClosure) :
    Tendsto (fun m ↦ ∫ ω, Z ((rule P 𝓕 Z ha hZ (fun j ↦ K j m) N).time ω) ω ∂P)
      atTop (𝓝 (stoppingValue P 𝓕 Z N)) := by
  have hv := valueAux_tendsto_of_mem_closure P 𝓕 Z ha hZ K hK hmono N happrox N 0
    (Nat.zero_add N)
  let oneL2 := indicatorConstLp (E := ℝ) 2 MeasurableSet.univ (measure_ne_top P Set.univ) 1
  have hint := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := oneL2)) hv
  have hinner (f : Ω → ℝ) (hf : MemLp f 2 P) :
      inner ℝ oneL2 (hf.toLp f) = ∫ ω, f ω ∂P := by
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
    exact integral_congr_ae hf.coeFn_toLp
  simp_rw [hinner] at hint
  simp_rw [integral_rule_payoff]
  rw [stoppingValue_eq_integral_snellEnvelope ha
    (fun i ↦ (hZ i).integrable (by norm_num)) N]
  simpa only [snellEnvelope, Nat.sub_zero, min_eq_left (Nat.zero_le N)] using hint

variable (hdense : ∀ i, (⨆ m, K i m).topologicalClosure = lpMeas ℝ ℝ (𝓕 i) 2 P)

include hdense
omit hK

/-- Density in each date's measurable `L2` space implies convergence of the population
conditional policy values to the Snell recursion. -/
theorem valueAux_tendsto (n i : ℕ) :
    Tendsto (fun m ↦ (valueAux P 𝓕 Z ha hZ (fun j ↦ K j m) n i).2.2.toLp
      (valueAux P 𝓕 Z ha hZ (fun j ↦ K j m) n i).1) atTop
      (𝓝 ((memLp_snellEnvelopeAux 𝓕 Z hZ n i).toLp
        (snellEnvelopeAux P 𝓕 Set.univ Z n i))) := by
  have hK (j m : ℕ) : K j m ≤ lpMeas ℝ ℝ (𝓕 j) 2 P := by
    rw [← hdense j]
    exact (le_iSup (K j) m).trans (Submodule.le_topologicalClosure _)
  apply valueAux_tendsto_of_mem_closure P 𝓕 Z ha hZ K hK hmono (i + n) _ n i rfl
  intro j _
  rw [hdense]
  exact (condExpL2 ℝ ℝ (𝓕.le j) _).property

/-- **Population Longstaff-Schwartz convergence.** Nested finite-dimensional regression
spaces dense in each date's measurable `L2` space yield feasible exercise rules whose
expected rewards tend to the existing Snell optimal-stopping value. Regression uses all
paths and exact population projections; simulated-sample convergence is separate. -/
theorem integral_rule_payoff_tendsto (N : ℕ) :
    Tendsto (fun m ↦ ∫ ω, Z ((rule P 𝓕 Z ha hZ (fun j ↦ K j m) N).time ω) ω ∂P)
      atTop (𝓝 (stoppingValue P 𝓕 Z N)) := by
  have hK (j m : ℕ) : K j m ≤ lpMeas ℝ ℝ (𝓕 j) 2 P := by
    rw [← hdense j]
    exact (le_iSup (K j) m).trans (Submodule.le_topologicalClosure _)
  apply integral_rule_payoff_tendsto_of_mem_closure P 𝓕 Z ha hZ K hK hmono N
  intro j _
  rw [hdense]
  exact (condExpL2 ℝ ℝ (𝓕.le j) _).property

end MathFinLib.LongstaffSchwartz
