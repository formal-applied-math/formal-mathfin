/-
Copyright (c) 2026 Aleksey Salkutsan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksey Salkutsan, Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Choice.Performance.Ratios
public import MathFinLib.Pricing.Value
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Downside performance metrics

Finite-state Omega ratio, maximum drawdown of a finite price path, and the
positive-scaling invariance of the Calmar ratio.

## Main definitions

* `finiteExpectedReturn`: the expected return `∑ᵢ wᵢ Rᵢ` of the returns `R` under the weights `w`;
  the theorems take `w` in the standard simplex `stdSimplex ℝ ι`.
* `omegaUpside`, `omegaDownside`: the expected gain above and the expected shortfall below a
  threshold.
* `omegaRatio`: the Omega ratio at a threshold in a finite state space.
* `maximumDrawdown`: the largest decline of a finite price path below its running peak.
* `calmarRatio`: the annual return divided by the maximum drawdown.

## Main results

* `omega_upside_sub_downside`: expected upside minus expected downside is the mean excess return.
* `omegaRatio_nonneg`: the finite-state Omega ratio is nonnegative.
* `omegaRatio_eq_value_call_div_value_put`: valued under the weights as a measure on the
  states, with no discounting, the Omega ratio is the value of the call struck at the threshold over the value of
  the put, and the two values differ by the mean excess return (put–call parity).
* `omegaRatio_threshold_identity`: when the expected downside is nonzero,
  `omegaRatio − 1 = (𝔼[R] − threshold) / omegaDownside`.
* `sub_le_maximumDrawdown`: every chronological peak-to-trough decline `E s − E t`, `s ≤ t`, is at
  most `maximumDrawdown E`.
* `maximumDrawdown_nonneg`, `maximumDrawdown_scale`: nonnegativity, and positive homogeneity for
  scaling by `c ≥ 0`.
* `calmarRatio_scale_invariant`: the Calmar ratio is unchanged by a common scaling `c > 0`.
* `downsideMetrics_bundle`: one conjunction collecting the Omega, drawdown and Calmar facts.

## References

* [Keating and Shadwick (2002)][KeatingShadwick2002]
* [Young (1991)][Young1991]

## Tags

Omega ratio, maximum drawdown, Calmar ratio, downside risk, performance measurement, MSC 91G10,
JEL G11
-/

@[expose] public section

namespace MathFinLib

open Contracts MeasureTheory
open scoped BigOperators NNReal

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

/-- Expected return of the returns `R` under the state weights `w`. -/
def finiteExpectedReturn (w R : ι → ℝ) : ℝ :=
  ∑ i, w i * R i

/-- Expected gain above a threshold. -/
def omegaUpside (w R : ι → ℝ) (threshold : ℝ) : ℝ :=
  ∑ i, w i * max (R i - threshold) 0

/-- Expected shortfall below a threshold. -/
def omegaDownside (w R : ι → ℝ) (threshold : ℝ) : ℝ :=
  ∑ i, w i * max (threshold - R i) 0

/-- Omega ratio at a threshold in a finite state space. -/
noncomputable def omegaRatio (w R : ι → ℝ) (threshold : ℝ) : ℝ :=
  omegaUpside w R threshold / omegaDownside w R threshold

/-- Expected upside minus expected downside equals mean excess return, for probability
weights `w`. -/
theorem omega_upside_sub_downside (hw : w ∈ stdSimplex ℝ ι) (R : ι → ℝ) (threshold : ℝ) :
    omegaUpside w R threshold - omegaDownside w R threshold =
      finiteExpectedReturn w R - threshold := by
  unfold omegaUpside omegaDownside finiteExpectedReturn
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i, (w i * max (R i - threshold) 0 - w i * max (threshold - R i) 0)) =
        ∑ i, w i * (R i - threshold) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← mul_sub]
          congr 1
          exact Payoff.eval_call_sub_put (fun (_ : Unit) _ ↦ R i) (.obs () 0) threshold
    _ = ∑ i, (w i * R i - threshold * w i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = (∑ i, w i * R i) - threshold * (∑ i, w i) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ i, w i * R i) - threshold := by
          rw [hw.2, mul_one]

/-- The finite-state Omega ratio is nonnegative under probability weights. -/
theorem omegaRatio_nonneg (hw : w ∈ stdSimplex ℝ ι) (R : ι → ℝ) (threshold : ℝ) :
    0 ≤ omegaRatio w R threshold := by
  unfold omegaRatio omegaUpside omegaDownside
  apply div_nonneg
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (le_max_right _ _)
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (le_max_right _ _)

/-- Threshold identity for the Omega ratio when expected downside is nonzero. -/
theorem omegaRatio_threshold_identity (hw : w ∈ stdSimplex ℝ ι) (R : ι → ℝ) (threshold : ℝ)
    (hdown : omegaDownside w R threshold ≠ 0) :
    omegaRatio w R threshold - 1 =
      (finiteExpectedReturn w R - threshold) / omegaDownside w R threshold := by
  calc
    omegaRatio w R threshold - 1 =
        (omegaUpside w R threshold - omegaDownside w R threshold) /
          omegaDownside w R threshold := by
            unfold omegaRatio
            field_simp [hdown]
    _ = (finiteExpectedReturn w R - threshold) / omegaDownside w R threshold := by
          rw [omega_upside_sub_downside hw]

/-- **Omega is a call over a put.** Take the states `ι` with the weights `w` as a measure on them, no
discounting, and the return `R` as the observed underlying. The Omega ratio at the threshold
`L` is the value of the call struck at `L` over the value of the put struck at `L`, and the call
less the put is worth `𝔼[R] − L`, which is put–call parity. -/
theorem omegaRatio_eq_value_call_div_value_put [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hw : w ∈ stdSimplex ℝ ι) (R : ι → ℝ) (threshold : ℝ) (T : ℝ≥0) :
    let V (a : Payoff Unit) : ℝ := (Contract.pay T a).value
      (∑ i, ENNReal.ofReal (w i) • Measure.dirac i) (fun _ _ ↦ 1) (fun _ _ ↦ R)
    let u : Payoff Unit := .obs () T
    omegaRatio w R threshold = V (u.call threshold) / V (u.put threshold) ∧
      V (u.call threshold) - V (u.put threshold) = finiteExpectedReturn w R - threshold := by
  intro V u
  have hV (a : Payoff Unit) : V a = ∑ i, w i * a.eval (fun _ _ ↦ R i) := by
    simp only [V, Contract.value_pay, one_mul]
    rw [integral_finsetSum_measure fun i _ ↦
      (Integrable.of_finite (μ := Measure.dirac i)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw.1 i), smul_eq_mul]
    rfl
  have hc : V (u.call threshold) = omegaUpside w R threshold := hV _
  have hp : V (u.put threshold) = omegaDownside w R threshold := hV _
  rw [hc, hp]
  exact ⟨rfl, omega_upside_sub_downside hw R threshold⟩

/-- The running peak is positively homogeneous: multiplication by `c > 0` is an order
isomorphism, so it commutes with the finite suprema defining `partialSups`. This is the
group-with-zero version of Mathlib's `[Group α]` lemma `partialSups_const_mul`. -/
theorem partialSups_const_mul₀ {ι : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    {G₀ : Type*} [GroupWithZero G₀] [SemilatticeSup G₀] [PosMulReflectLT G₀] {c : G₀}
    (hc : 0 < c) (E : ι → G₀) (t : ι) :
    partialSups (fun s ↦ c * E s) t = c * partialSups E t :=
  map_partialSups (OrderIso.mulLeft₀ c hc) E t

/-- **Maximum drawdown** of a finite price path: the largest decline `max_{s ≤ t} E s − E t` of
the path below its running peak (Mathlib's `partialSups`), which is the largest chronological
peak-to-trough loss `E s − E t`, `s ≤ t` (`sub_le_maximumDrawdown`). The empty path has drawdown
`0`. -/
noncomputable def maximumDrawdown {n : ℕ} (price : Fin n → ℝ) : ℝ :=
  ⨆ t, partialSups price t - price t

/-- The decline below the running peak at any date is at most the maximum drawdown. -/
theorem partialSups_sub_le_maximumDrawdown {n : ℕ} (price : Fin n → ℝ) (t : Fin n) :
    partialSups price t - price t ≤ maximumDrawdown price :=
  le_ciSup (f := fun t ↦ partialSups price t - price t) (Set.finite_range _).bddAbove t

/-- Every chronological peak-to-trough decline `E s − E t` (`s ≤ t`) of a finite path is at
most its `maximumDrawdown`. -/
theorem sub_le_maximumDrawdown {n : ℕ} (E : Fin n → ℝ) {s t : Fin n} (hst : s ≤ t) :
    E s - E t ≤ maximumDrawdown E :=
  (sub_le_sub_right (le_partialSups_of_le E hst) _).trans (partialSups_sub_le_maximumDrawdown E t)

/-- Maximum drawdown is nonnegative, including for an empty path. -/
theorem maximumDrawdown_nonneg {n : ℕ} (price : Fin n → ℝ) :
    0 ≤ maximumDrawdown price :=
  Real.iSup_nonneg fun t ↦ sub_nonneg.2 (le_partialSups_of_le price (le_refl t))

/-- Maximum drawdown is positively homogeneous for nonnegative scaling. -/
theorem maximumDrawdown_scale {n : ℕ} (price : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    maximumDrawdown (fun i => c * price i) = c * maximumDrawdown price := by
  rcases hc.eq_or_lt with rfl | hc
  · have h0 (t : Fin n) : partialSups (fun _ : Fin n ↦ (0 : ℝ)) t = 0 :=
      le_antisymm (partialSups_le _ _ _ fun _ _ ↦ le_rfl)
        (le_partialSups_of_le (fun _ : Fin n ↦ (0 : ℝ)) (le_refl t))
    simp [maximumDrawdown, h0]
  · rw [maximumDrawdown, maximumDrawdown, Real.mul_iSup_of_nonneg hc.le]
    refine iSup_congr fun t ↦ ?_
    rw [partialSups_const_mul₀ hc]
    ring

/-- Calmar ratio: annual return divided by maximum drawdown. -/
noncomputable def calmarRatio (annualReturn maxDrawdown : ℝ) : ℝ :=
  annualReturn / maxDrawdown

/-- Calmar ratio is invariant under strictly positive common scaling. -/
theorem calmarRatio_scale_invariant (annualReturn maxDrawdown c : ℝ) (hc : 0 < c) :
    calmarRatio (c * annualReturn) (c * maxDrawdown) =
      calmarRatio annualReturn maxDrawdown := by
  simpa [calmarRatio] using
    (diff_div_scale_invariant (c := c) hc.ne' annualReturn 0 maxDrawdown)

/-- One acceptance bundle covering Omega, maximum drawdown, and Calmar. -/
theorem downsideMetrics_bundle (hw : w ∈ stdSimplex ℝ ι) (R : ι → ℝ) (threshold : ℝ)
    (hdown : omegaDownside w R threshold ≠ 0)
    {n : ℕ} (price : Fin n → ℝ) (annualReturn c : ℝ) (hc : 0 < c) :
    (0 ≤ omegaRatio w R threshold ∧
      omegaRatio w R threshold - 1 =
        (finiteExpectedReturn w R - threshold) / omegaDownside w R threshold) ∧
    (0 ≤ maximumDrawdown price ∧
      maximumDrawdown (fun i => c * price i) = c * maximumDrawdown price) ∧
    calmarRatio (c * annualReturn) (c * maximumDrawdown price) =
      calmarRatio annualReturn (maximumDrawdown price) := by
  exact
    ⟨⟨omegaRatio_nonneg hw R threshold,
        omegaRatio_threshold_identity hw R threshold hdown⟩,
      ⟨maximumDrawdown_nonneg price,
        maximumDrawdown_scale price c hc.le⟩,
      calmarRatio_scale_invariant annualReturn (maximumDrawdown price) c hc⟩

end MathFinLib
