/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Exponential weights in interval integrals

## Main results

* `integral_exp_neg_mul_interval` integrates a decaying exponential.
* `integral_weighted_deriv_of_monotone` integrates across the exit from an initial plateau.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

interval integral, weighted derivative, monotone function
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set Filter Complex
open scoped Topology ComplexOrder ContDiff
noncomputable section

/-- The interval integral of a decaying exponential at positive rate. -/
theorem integral_exp_neg_mul_interval {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (∫ x in a..b, Real.exp (-c*x)) = (Real.exp (-c*a) - Real.exp (-c*b)) / c := by
  have hd (x : ℝ) : HasDerivAt (fun y => -Real.exp (-c*y) / c) (Real.exp (-c*x)) x := by
    convert! (((hasDerivAt_id' x).const_mul (-c)).exp.neg.div_const c) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => Real.exp (-c*x)) by fun_prop).intervalIntegrable _ _)]
  ring

/-- A monotone continuous function may leave its initial plateau without a derivative.
Split at the last point of the plateau to integrate its weighted derivative. -/
theorem integral_weighted_deriv_of_monotone {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : Continuous f) (hm : Monotone f)
    (hd : ∀ t > 0, f 0 < f t → DifferentiableAt ℝ f t) (s d : ℝ) :
    (∫ t in (0:ℝ)..T, Real.exp (-s*t) * (deriv f t - s * (f t - d))) =
      Real.exp (-s*T) * (f T - d) - (f 0 - d) := by
  let S := Icc 0 T ∩ {t | f t = f 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨u, hu, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩
  have hleft (t) (ht : t ∈ Ioo 0 u) : DifferentiableAt ℝ f t := by
    apply (hasDerivAt_const t (f 0)).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact le_antisymm ((hm hy.2.le).trans_eq hu.2) (hm hy.1.le)
  have hright (t) (ht : t ∈ Ioo u T) : DifferentiableAt ℝ f t := by
    have ht0 := hu.1.1.trans_lt ht.1
    apply hd t ht0
    exact lt_of_le_of_ne (hm ht0.le) fun he =>
      ht.1.not_ge (hmax (show t ∈ S from ⟨⟨ht0.le,ht.2.le⟩, he.symm⟩))
  let F := fun t => Real.exp (-s*t) * (f t - d)
  let D := fun t => Real.exp (-s*t) * (deriv f t - s * (f t - d))
  have he : Continuous (fun t : ℝ => Real.exp (-s*t)) := by fun_prop
  have hp : Continuous (fun t => f t - d) := hc.sub continuous_const
  have hF : Continuous F := he.mul hp
  have hD (a b : ℝ) : IntervalIntegrable D volume a b :=
    ((hm.monotoneOn _).intervalIntegrable_deriv.sub
      ((hp.intervalIntegrable a b).const_mul s)).continuousOn_mul he.continuousOn
  have hdiff (t) (ht : DifferentiableAt ℝ f t) : HasDerivAt F (D t) t := by
    unfold F D
    convert! ((hasDerivAt_id' t).const_mul (-s)).exp.fun_mul
      (ht.hasDerivAt.sub_const d) using 1
    ring
  have left := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.1
    hF.continuousOn (fun t ht => hdiff t (hleft t ht)) (hD 0 u)
  have right := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.2
    hF.continuousOn (fun t ht => hdiff t (hright t ht)) (hD u T)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hD 0 u) (hD u T), left, right]
  simp only [F, mul_zero, Real.exp_zero, one_mul]
  ring

end
end MathFinLib
