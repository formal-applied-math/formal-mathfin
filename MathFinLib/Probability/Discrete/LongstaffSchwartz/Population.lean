/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Probability.Discrete.DiscreteStoppingValue
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Population Longstaff-Schwartz regression

Finite-horizon regression policies use orthogonal projections in `L2`, followed by the
exercise decision and exact conditional evaluation of the resulting policy.

## Main definitions

* `LongstaffSchwartz.regression`: a measurable representative of a projected continuation.
* `LongstaffSchwartz.valueAux`: the backward population policy-value recursion.

## Main results

* `LongstaffSchwartz.exercise_error_le`: a one-step bound separating evaluation and
  regression errors, including exercise-boundary ties.
* `LongstaffSchwartz.regression_tendsto_of_mem_closure`: projection convergence follows
  from approximation of the exact conditional continuation, also for convergent inputs.
* `LongstaffSchwartz.exercise_tendsto`: convergence of evaluation and regression values
  to the same continuation implies convergence of the exercise decision's value.

## References

* [Clement, Lamberton and Protter, *An analysis of a least squares regression method for
  American option pricing*][ClementLambertonProtter2002].

## Tags

Longstaff-Schwartz, population regression, Bermudan option, optimal stopping, MSC 60G40,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.LongstaffSchwartz

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The error of exercising against a fitted continuation is controlled by the errors in
the fitted continuation and the actual continuation value of the policy. -/
theorem exercise_error_le (z r q c : ℝ) :
    |(if r ≤ z then z else q) - max z c| ≤ |q - c| + |r - c| := by
  by_cases hr : r ≤ z <;> by_cases hc : c ≤ z
  · simpa [hr, max_eq_left hc] using add_nonneg (abs_nonneg (q - c)) (abs_nonneg (r - c))
  · rw [ite_eq_left hr, max_eq_right (le_of_not_ge hc), abs_of_nonpos (by linarith)]
    have h := neg_le_abs (r - c)
    have hq := abs_nonneg (q - c)
    linarith
  · rw [ite_eq_right hr, max_eq_left hc]
    calc
      |q - z| ≤ |q - c| + |c - z| := abs_sub_le q c z
      _ ≤ |q - c| + |r - c| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hc)]
        have h := le_abs_self (r - c)
        linarith
  · rw [ite_eq_right hr, max_eq_right (le_of_not_ge hc)]
    exact le_add_of_nonneg_right (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)

/-- Conditional expectation chooses an exactly measurable representative of an `L2`
projection. For finite `P`, when `K` lies in `L2(𝓕 i)`, this equals the projection
almost everywhere. -/
noncomputable def regression (i : ℕ) (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (v : Lp ℝ 2 P) : Ω → ℝ :=
  P[(K.starProjection v : Ω → ℝ) | 𝓕 i]

theorem measurable_regression (i : ℕ) (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (v : Lp ℝ 2 P) :
    Measurable[𝓕 i] (regression P 𝓕 i K v) :=
  stronglyMeasurable_condExp.measurable

theorem memLp_regression (i : ℕ) (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (v : Lp ℝ 2 P) :
    MemLp (regression P 𝓕 i K v) 2 P :=
  (Lp.memLp (K.starProjection v)).condExp (by norm_num)

variable (Z : ℕ → Ω → ℝ) (ha : Adapted 𝓕 Z) (hZ : ∀ i, MemLp (Z i) 2 P)
  (K : ℕ → Submodule ℝ (Lp ℝ 2 P)) [∀ i, (K i).HasOrthogonalProjection]

open scoped Classical in
/-- Backward regression/evaluation recursion with `n` steps left at date `i`.
On a probability space, `condExp_timeAux_payoff` identifies this recursion with the
conditional expected stopped reward. -/
noncomputable def valueAux : (n i : ℕ) →
    {f : Ω → ℝ // Measurable[𝓕 i] f ∧ MemLp f 2 P}
  | 0, i => ⟨Z i, ha i, hZ i⟩
  | n + 1, i =>
    let v := valueAux n (i + 1)
    let r := regression P 𝓕 i (K i) (v.2.2.toLp v.1)
    let s := {ω | r ω ≤ Z i ω}
    have hs : MeasurableSet[𝓕 i] s :=
      measurableSet_le (measurable_regression P 𝓕 i (K i) _) (ha i)
    ⟨s.piecewise (Z i) (P[v.1 | 𝓕 i]),
      (ha i).piecewise hs stronglyMeasurable_condExp.measurable,
      MemLp.piecewise ((𝓕.le i) s hs).nullMeasurableSet
        ((hZ i).restrict s) ((v.2.2.condExp (by norm_num)).restrict sᶜ)⟩

end MathFinLib.LongstaffSchwartz

namespace MathFinLib.LongstaffSchwartz

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) [IsFiniteMeasure P]

/-- The function-level conditional expectation represents the Hilbert-space projection. -/
theorem toLp_condExp (i : ℕ) (f : Ω → ℝ) (hf : MemLp f 2 P) :
    (hf.condExp (m := 𝓕 i) (by norm_num)).toLp (P[f | 𝓕 i]) =
      (condExpL2 ℝ ℝ (𝓕.le i) (hf.toLp f) : Lp ℝ 2 P) := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans
    (MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (𝓕.le i) hf).symm

/-- A regression space measurable at the decision date has the stated projection as its
almost-everywhere representative. -/
theorem regression_ae_eq_projection (i : ℕ) (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (hK : K ≤ lpMeas ℝ ℝ (𝓕 i) 2 P)
    (v : Lp ℝ 2 P) :
    regression P 𝓕 i K v =ᵐ[P] (K.starProjection v : Ω → ℝ) :=
  condExp_of_aestronglyMeasurable' (𝓕.le i)
    (mem_lpMeas_iff_aestronglyMeasurable.mp (hK (K.starProjection_apply_mem v)))
    ((Lp.memLp (K.starProjection v)).integrable (by norm_num))

/-- Passing the measurable regression representative back to `L2` recovers its projection. -/
theorem toLp_regression (i : ℕ) (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (hK : K ≤ lpMeas ℝ ℝ (𝓕 i) 2 P)
    (v : Lp ℝ 2 P) :
    (memLp_regression P 𝓕 i K v).toLp (regression P 𝓕 i K v) = K.starProjection v := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (regression_ae_eq_projection P 𝓕 i K hK v)

/-- Nested finite-dimensional population regressions converge for convergent `L2` inputs
when their closed span contains the limiting conditional continuation. -/
theorem regression_tendsto_of_mem_closure (i : ℕ) (K : ℕ → Submodule ℝ (Lp ℝ 2 P))
    [∀ m, FiniteDimensional ℝ (K m)]
    (hK : ∀ m, K m ≤ lpMeas ℝ ℝ (𝓕 i) 2 P) (hmono : Monotone K)
    {vseq : ℕ → Lp ℝ 2 P} {v : Lp ℝ 2 P}
    (happrox : (condExpL2 ℝ ℝ (𝓕.le i) v : Lp ℝ 2 P) ∈ (⨆ m, K m).topologicalClosure)
    (hv : Tendsto vseq atTop (𝓝 v)) :
    Tendsto
      (fun m ↦ (memLp_regression P 𝓕 i (K m) (vseq m)).toLp
        (regression P 𝓕 i (K m) (vseq m))) atTop
      (𝓝 (((Lp.memLp v).condExp (m := 𝓕 i) (by norm_num)).toLp (P[v | 𝓕 i]))) := by
  let : Fact (𝓕 i ≤ ‹MeasurableSpace Ω›) := ⟨𝓕.le i⟩
  have hfixed := Submodule.starProjection_tendsto_closure_iSup K hmono v
  have hclosure : (⨆ m, K m).topologicalClosure ≤ lpMeas ℝ ℝ (𝓕 i) 2 P :=
    (⨆ m, K m).topologicalClosure_minimal (iSup_le hK)
      (isClosed_aestronglyMeasurable (𝓕.le i))
  have hlimit : (⨆ m, K m).topologicalClosure.starProjection v =
      (lpMeas ℝ ℝ (𝓕 i) 2 P).starProjection v := by
    calc
      _ = (⨆ m, K m).topologicalClosure.starProjection
          ((lpMeas ℝ ℝ (𝓕 i) 2 P).starProjection v) :=
        (congrArg (fun L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P ↦ L v)
          (Submodule.starProjection_comp_starProjection_of_le hclosure)).symm
      _ = _ := ((⨆ m, K m).topologicalClosure.starProjection_eq_self_iff).mpr happrox
  have hdist : Tendsto
      (fun m ↦ dist ((K m).starProjection v) ((K m).starProjection (vseq m)))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ dist_nonneg)
      (fun m ↦ by simpa using (K m).lipschitzWith_starProjection.dist_le_mul v (vseq m))
    simpa using (show Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 v) from tendsto_const_nhds).dist hv
  have hmoving : Tendsto (fun m ↦ (K m).starProjection (vseq m)) atTop
      (𝓝 ((lpMeas ℝ ℝ (𝓕 i) 2 P).starProjection v)) := by
    simpa only [hlimit] using hfixed.congr_dist hdist
  have hrep (m : ℕ) :
      (memLp_regression P 𝓕 i (K m) (vseq m)).toLp
        (regression P 𝓕 i (K m) (vseq m)) = (K m).starProjection (vseq m) :=
    toLp_regression P 𝓕 i (K m) (hK m) (vseq m)
  have htarget :
      ((Lp.memLp v).condExp (m := 𝓕 i) (by norm_num)).toLp (P[v | 𝓕 i]) =
        (lpMeas ℝ ℝ (𝓕 i) 2 P).starProjection v := by
    rw [toLp_condExp P 𝓕 i (v : Ω → ℝ) (Lp.memLp v), Lp.toLp_coeFn]
    rfl
  simpa only [hrep, htarget] using hmoving

/-- Conditioning the input at a later date does not change its earlier regression. -/
theorem regression_condExp {i j : ℕ} (hij : i ≤ j) (K : Submodule ℝ (Lp ℝ 2 P))
    [K.HasOrthogonalProjection] (hK : K ≤ lpMeas ℝ ℝ (𝓕 i) 2 P)
    (f : Ω → ℝ) (hf : MemLp f 2 P) :
    regression P 𝓕 i K ((hf.condExp (m := 𝓕 j) (by norm_num)).toLp (P[f | 𝓕 j]))
      = regression P 𝓕 i K (hf.toLp f) := by
  let : Fact (𝓕 j ≤ ‹MeasurableSpace Ω›) := ⟨𝓕.le j⟩
  have hKj : K ≤ lpMeas ℝ ℝ (𝓕 j) 2 P := by
    intro x hx
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      (AEStronglyMeasurable.mono (𝓕.mono hij)
        (mem_lpMeas_iff_aestronglyMeasurable.mp (hK hx)))
  have hprojection :
      K.starProjection ((hf.condExp (m := 𝓕 j) (by norm_num)).toLp (P[f | 𝓕 j])) =
        K.starProjection (hf.toLp f) := by
    rw [toLp_condExp P 𝓕 j f hf]
    change K.starProjection ((lpMeas ℝ ℝ (𝓕 j) 2 P).starProjection (hf.toLp f)) = _
    exact congrArg (fun L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P ↦ L (hf.toLp f))
      (Submodule.starProjection_comp_starProjection_of_le hKj)
  unfold regression
  rw [hprojection]

end MathFinLib.LongstaffSchwartz

namespace MathFinLib.LongstaffSchwartz

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem exercise_error_norm_le {z r q c : Ω → ℝ}
    (hz : MemLp z 2 P) (hr : MemLp r 2 P) (hq : MemLp q 2 P) (hc : MemLp c 2 P)
    (hf : MemLp (fun ω ↦ if r ω ≤ z ω then z ω else q ω) 2 P) :
    ‖hf.toLp _ - (hz.sup hc).toLp (fun ω ↦ max (z ω) (c ω))‖ ≤
      ‖hq.toLp q - hc.toLp c‖ + ‖hr.toLp r - hc.toLp c‖ := by
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, ← MemLp.toLp_sub]
  simp only [Lp.norm_toLp, toReal_eLpNorm]
  calc
    _ ≤ lpNorm (fun ω ↦ |q ω - c ω| + |r ω - c ω|) 2 P :=
      lpNorm_mono_real ((hq.sub hc).norm.add (hr.sub hc).norm) fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.sub_apply, Pi.sup_apply] using
          exercise_error_le (z ω) (r ω) (q ω) (c ω)
    _ ≤ lpNorm (fun ω ↦ |q ω - c ω|) 2 P + lpNorm (fun ω ↦ |r ω - c ω|) 2 P :=
      lpNorm_add_le (hq.sub hc).norm (by norm_num)
    _ = _ := congrArg₂ (fun a b : ℝ ↦ a + b)
      (lpNorm_fun_abs (hq.sub hc).aestronglyMeasurable 2)
      (lpNorm_fun_abs (hr.sub hc).aestronglyMeasurable 2)

theorem memLp_snellEnvelopeAux (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, MemLp (Z i) 2 P) (n i : ℕ) :
    MemLp (snellEnvelopeAux P 𝓕 Set.univ Z n i) 2 P := by
  induction n generalizing i with
  | zero => exact hZ i
  | succ n ih =>
    rw [snellEnvelopeAux_succ_of_mem (Set.mem_univ i)]
    exact (hZ i).sup ((ih (i + 1)).condExp (by norm_num))

theorem memLp_snellEnvelope (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, MemLp (Z i) 2 P) (N i : ℕ) :
    MemLp (snellEnvelope P 𝓕 Set.univ Z N i) 2 P :=
  memLp_snellEnvelopeAux 𝓕 Z hZ (N - i) (min i N)

theorem exercise_tendsto {z c : Ω → ℝ} {r q : ℕ → Ω → ℝ}
    (hz : MemLp z 2 P) (hc : MemLp c 2 P)
    (hr : ∀ m, MemLp (r m) 2 P) (hq : ∀ m, MemLp (q m) 2 P)
    (hf : ∀ m, MemLp (fun ω ↦ if r m ω ≤ z ω then z ω else q m ω) 2 P)
    (hqr : Tendsto (fun m ↦ (hq m).toLp (q m)) atTop (𝓝 (hc.toLp c)))
    (hrr : Tendsto (fun m ↦ (hr m).toLp (r m)) atTop (𝓝 (hc.toLp c))) :
    Tendsto (fun m ↦ (hf m).toLp _) atTop
      (𝓝 ((hz.sup hc).toLp (fun ω ↦ max (z ω) (c ω)))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ exercise_error_norm_le hz (hr m) (hq m) hc (hf m))
  simpa using ((hqr.sub (tendsto_const_nhds (x := hc.toLp c))).norm.add
    (hrr.sub (tendsto_const_nhds (x := hc.toLp c))).norm)

end MathFinLib.LongstaffSchwartz
