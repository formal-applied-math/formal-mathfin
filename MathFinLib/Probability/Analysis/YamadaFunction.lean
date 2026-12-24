/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Yamada function

A `C²` function `φ` that approximates the positive part `x ↦ max x 0` from below, up to `b`, and
whose second derivative is so small near zero that `|φ''(x)| · |x| ≤ ε`. With it Itô's formula
bounds the positive part of a process `D` whose squared diffusion coefficient is at most
`A (D + D²)`: the first term is that of a square root, and the second is absorbed because
`|φ''(x)| x² ≤ ε b`.

Such a function exists for all positive `b` and `ε`. The first derivative climbs from `0` to `1`
between `a = b e^{-m}` and `b`, on the logarithmic scale: it is a smooth step of `log (x / a) / m`.
Its derivative is at most a constant over `m x`, and `m` is free, because `1 / x` is not integrable
at zero.

## Main definitions

* `IsYamadaFunction φ b ε`

## Main results

* `exists_isYamadaFunction`: there is one for all `b, ε > 0`.
* `IsYamadaFunction.max_le`: `max x 0 ≤ b + φ x`.
* `IsYamadaFunction.exists_abs_deriv2_le`: the second derivative is bounded.
* `IsYamadaFunction.deriv2_mul_sq_le`: `|φ''(x)| x² ≤ ε b`.

## References

* [T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential
  equations*][YamadaWatanabe1971]

## Tags

Yamada function, smooth approximation, positive part, MSC 60H10
-/

@[expose] public section

namespace MathFinLib

open Set Filter Topology

/-- `φ` is a **Yamada function**: `C²`, zero on `(-∞, 0]`, between `x - b` and `x` for `x ≥ 0`, with
a slope between `0` and `1`, and with a second derivative that is supported in a compact interval
of `(0, ∞)` and is at most `ε / |x|`. -/
structure IsYamadaFunction (φ : ℝ → ℝ) (b ε : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 φ
  eq_zero : ∀ x ≤ 0, φ x = 0
  sub_le : ∀ x, x - b ≤ φ x
  deriv_mem : ∀ x, deriv φ x ∈ Icc (0 : ℝ) 1
  deriv2_eq_zero : ∃ a > 0, ∀ x ∉ Icc a b, deriv (deriv φ) x = 0
  deriv2_mul_le : ∀ x, |deriv (deriv φ) x| * |x| ≤ ε

namespace IsYamadaFunction

variable {φ : ℝ → ℝ} {b ε : ℝ}

theorem nonneg (h : IsYamadaFunction φ b ε) (x : ℝ) : 0 ≤ φ x := by
  rcases le_total x 0 with hx | hx
  · exact (h.eq_zero x hx).ge
  · exact (h.eq_zero 0 le_rfl).ge.trans (monotone_of_deriv_nonneg
      (h.contDiff.differentiable two_ne_zero) (fun y ↦ (h.deriv_mem y).1) hx)

/-- A Yamada function is least on `(-∞, 0]`, so its slope vanishes there. -/
theorem deriv_eq_zero (h : IsYamadaFunction φ b ε) (x : ℝ) (hx : x ≤ 0) : deriv φ x = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y ↦ (h.eq_zero x hx).trans_le (h.nonneg y))

theorem max_le (h : IsYamadaFunction φ b ε) (x : ℝ) : max x 0 ≤ b + φ x := by
  have h0 := h.sub_le 0
  rw [h.eq_zero 0 le_rfl] at h0
  exact _root_.max_le (by linarith [h.sub_le x]) (by linarith [h.nonneg x])

theorem deriv2_eq_zero_of_nonpos (h : IsYamadaFunction φ b ε) {x : ℝ} (hx : x ≤ 0) :
    deriv (deriv φ) x = 0 := by
  obtain ⟨a, ha, h1⟩ := h.deriv2_eq_zero
  exact h1 x fun h2 ↦ (ha.trans_le h2.1).not_ge hx

theorem continuous_deriv2 (h : IsYamadaFunction φ b ε) : Continuous (deriv (deriv φ)) :=
  (h.contDiff.deriv' : ContDiff ℝ 1 (deriv φ)).continuous_deriv le_rfl

theorem hasCompactSupport_deriv2 (h : IsYamadaFunction φ b ε) :
    HasCompactSupport (deriv (deriv φ)) := by
  obtain ⟨a, -, ha⟩ := h.deriv2_eq_zero
  exact HasCompactSupport.intro isCompact_Icc ha

theorem exists_abs_deriv2_le (h : IsYamadaFunction φ b ε) :
    ∃ M, ∀ x, |deriv (deriv φ) x| ≤ M :=
  h.continuous_deriv2.bounded_above_of_compact_support h.hasCompactSupport_deriv2

/-- The second derivative vanishes beyond `b`, so against `x²` it is even smaller than against
`|x|`. -/
theorem deriv2_mul_sq_le (h : IsYamadaFunction φ b ε) (x : ℝ) :
    |deriv (deriv φ) x| * x ^ 2 ≤ ε * b := by
  obtain ⟨a, ha, h1⟩ := h.deriv2_eq_zero
  have hb : 0 ≤ b := by linarith [h.sub_le 0, h.eq_zero 0 le_rfl]
  have hε : 0 ≤ ε := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h.deriv2_mul_le 0)
  by_cases hx : x ∈ Icc a b
  · have hx0 : 0 < x := ha.trans_le hx.1
    have h2 := h.deriv2_mul_le x
    rw [abs_of_pos hx0] at h2
    calc |deriv (deriv φ) x| * x ^ 2 = |deriv (deriv φ) x| * x * x := by ring
      _ ≤ ε * b := mul_le_mul h2 hx.2 hx0.le hε
  · rw [h1 x hx, abs_zero, zero_mul]
    exact mul_nonneg hε hb

end IsYamadaFunction

/-- **There is a Yamada function** for all positive `b` and `ε`. -/
theorem exists_isYamadaFunction {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ φ, IsYamadaFunction φ b ε := by
  have hS : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hS.continuous_deriv le_rfl).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  set m : ℝ := C / ε + 1 with hmdef
  have hm : 0 < m := by positivity
  have hCm : C / m ≤ ε := by
    rw [div_le_iff₀ hm, hmdef, mul_add, mul_div_cancel₀ _ hε.ne']
    linarith
  set a : ℝ := b * Real.exp (-m) with hadef
  have ha : 0 < a := by positivity
  have hloga : Real.log a = Real.log b - m := by
    rw [hadef, Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]
  -- the slope, a smooth step on the logarithmic scale
  let r (x : ℝ) : ℝ := (Real.log x - Real.log a) / m
  let ψ (x : ℝ) : ℝ := if x ≤ 0 then 0 else Real.smoothTransition (r x)
  have hψr {x : ℝ} (hx : 0 < x) : ψ =ᶠ[𝓝 x] fun y ↦ Real.smoothTransition (r y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using ite_eq_right (not_le.2 hy)
  have hψ0 (x : ℝ) (hx : x ≤ a) : ψ x = 0 := by
    by_cases h0 : x ≤ 0
    · exact ite_eq_left h0
    · refine (ite_eq_right h0).trans (Real.smoothTransition.zero_of_nonpos ?_)
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (Real.log_le_log (not_le.1 h0) hx)) hm.le
  have hψ1 (x : ℝ) (hx : b ≤ x) : ψ x = 1 := by
    refine (ite_eq_right (not_le.2 (hb.trans_le hx))).trans
      (Real.smoothTransition.one_of_one_le ?_)
    rw [le_div_iff₀ hm, one_mul, hloga]
    linarith [Real.log_le_log hb hx]
  have hr {x : ℝ} (hx : 0 < x) : HasDerivAt r (x⁻¹ / m) x :=
    ((Real.hasDerivAt_log hx.ne').sub_const _).div_const m
  have hψz {x : ℝ} (hx : x < a) : ψ =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy using hψ0 y (le_of_lt hy)
  have hψc : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.2 fun x ↦ by
    rcases lt_or_ge x a with hx | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (hψz hx)
    · have hx0 := ha.trans_le hx
      exact (hS.contDiffAt.comp x (((Real.contDiffAt_log.2 hx0.ne').sub
        contDiffAt_const).div_const m)).congr_of_eventuallyEq (hψr hx0)
  have hψn (x : ℝ) : ψ x ∈ Icc (0 : ℝ) 1 := by
    by_cases h0 : x ≤ 0
    · rw [show ψ x = 0 from ite_eq_left h0]
      exact left_mem_Icc.2 zero_le_one
    · rw [show ψ x = _ from ite_eq_right h0]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the derivative of the slope
  have hd0 (x : ℝ) (hx : x ∉ Icc a b) : deriv ψ x = 0 := by
    rcases lt_or_ge x a with h | h
    · rw [(hψz h).deriv_eq, deriv_const]
    · have h' : b < x := lt_of_not_ge fun hxb ↦ hx ⟨h, hxb⟩
      have : ψ =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds h'] with y hy using hψ1 y (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  have hd (x : ℝ) : |deriv ψ x| * |x| ≤ ε := by
    by_cases hx : x ∈ Icc a b
    · have hx0 := ha.trans_le hx.1
      have hrx : r x ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.2 (Real.log_le_log ha hx.1)) hm.le, ?_⟩
        rw [div_le_one hm, hloga]
        linarith [Real.log_le_log hx0 hx.2]
      have h1 : deriv ψ x = deriv Real.smoothTransition (r x) * (x⁻¹ / m) := by
        rw [(hψr hx0).deriv_eq]
        exact ((hS.differentiable one_ne_zero (r x)).hasDerivAt.comp x (hr hx0)).deriv
      have h2 : |deriv ψ x| * |x| = |deriv Real.smoothTransition (r x)| / m := by
        rw [h1, abs_mul, abs_of_pos (by positivity : 0 < x⁻¹ / m), abs_of_pos hx0]
        field_simp
      rw [h2]
      exact (div_le_div_of_nonneg_right (hC _ hrx) hm.le).trans hCm
    · rw [hd0 x hx, abs_zero, zero_mul]
      exact hε.le
  -- the function
  let φ (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, ψ t
  have hψi (u v : ℝ) : IntervalIntegrable ψ MeasureTheory.volume u v :=
    hψc.continuous.intervalIntegrable u v
  have hφ (x : ℝ) : HasDerivAt φ (ψ x) x := intervalIntegral.integral_hasDerivAt_right (hψi 0 x)
    (hψc.continuous.stronglyMeasurableAtFilter _ _) hψc.continuous.continuousAt
  have hφ' : deriv φ = ψ := funext fun x ↦ (hφ x).deriv
  have hφ0 (x : ℝ) (hx : x ≤ 0) : φ x = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_).trans (by simp)
    rw [uIcc_of_ge hx] at ht
    exact hψ0 t (ht.2.trans ha.le)
  have hφn (x : ℝ) : 0 ≤ φ x := by
    rcases le_total x 0 with hx | hx
    · exact (hφ0 x hx).ge
    · exact intervalIntegral.integral_nonneg hx fun t _ ↦ (hψn t).1
  refine ⟨φ, ⟨?_, hφ0, fun x ↦ ?_, fun x ↦ hφ' ▸ hψn x,
    ⟨a, ha, fun x hx ↦ hφ' ▸ hd0 x hx⟩, fun x ↦ hφ' ▸ hd x⟩⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hφ x).differentiableAt, by norm_num, hφ' ▸ hψc⟩
  · rcases le_total x b with hx | hx
    · exact (sub_nonpos.2 hx).trans (hφn x)
    · have h1 : ∫ t in b..x, ψ t = x - b := by
        refine (intervalIntegral.integral_congr (g := fun _ ↦ 1) fun t ht ↦ ?_).trans (by simp)
        rw [uIcc_of_le hx] at ht
        exact hψ1 t ht.1
      have h2 : φ b + ∫ t in b..x, ψ t = φ x :=
        intervalIntegral.integral_add_adjacent_intervals (hψi 0 b) (hψi b x)
      linarith [hφn b]

end MathFinLib
