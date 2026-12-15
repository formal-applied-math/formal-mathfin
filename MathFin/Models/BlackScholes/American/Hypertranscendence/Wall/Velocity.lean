/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Core
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Tau
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Wall.Jump
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

/-! # The wall velocity from the layer flux

Under the exterior heat identity and the local Lipschitz modulus, the gap `F` is differentiable
at every `t > 0`, with derivative `-exp (-ρ t) * (J t / q (F t))`. Since `F` is decreasing, `J`
is nonnegative on `(0, ∞)`.

## Main results

* `Data.velocity`: under `D.Exterior` and `D.Lip`, for `t > 0`,
  `HasDerivAt F (-exp (-ρ t) * (J t / q (F t))) t`.
* `Data.J_nonneg`: under `D.Exterior` and `D.Lip`, `0 ≤ J t` for `t > 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

wall velocity, free boundary, heat flux, exercise boundary, MSC 35R35, MSC 35K10, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
open MeasureTheory Set Filter
open scoped Topology

variable (D : Data)

/-- Differentiate the jump identity around t, keeping t/2 fixed as the
left endpoint. The primitive of mass has nonzero derivative at F(t). -/
private theorem velocity_of_jump
    (hc : ∀ {t : ℝ}, 0 < t → ContinuousAt D.J t)
    (hj : ∀ {a b : ℝ}, 0 < a → a < b →
      (∫ t in Ioo a b, D.J t) = ∫ y in Ioo (D.F b) (D.F a), D.mass y)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt D.F (-Real.exp (-D.ρ * t) * (D.J t / D.q (D.F t))) t := by
  let a := t/2
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have hJ : ContinuousOn D.J (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun _ hu => hc hu
  have hji : IntervalIntegrable D.J volume a t :=
    ContinuousOn.intervalIntegrable_of_Icc hat.le (hJ.mono (fun _ hu => ha.trans_le hu.1))
  have hJd := intervalIntegral.integral_hasDerivAt_right hji
    (hJ.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc ht)
  have hm : ContinuousAt D.mass (D.F t) :=
    D.qc.continuousAt.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (D.tau_continuousAt (D.pos ht))))
  have hmi : IntervalIntegrable D.mass volume (D.F t) (D.F a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (D.anti ha ht hat).le).mpr
      (D.int.mono_set (Icc_subset_Ioo (D.pos ht) (D.lt ha)))
  have hmd := intervalIntegral.integral_hasDerivAt_left hmi
    D.mass_meas.stronglyMeasurable.stronglyMeasurableAtFilter hm
  have hmp : 0 < D.mass (D.F t) := by
    rw [mass, D.time ht]
    exact mul_pos (D.qp ht) (Real.exp_pos _)
  have heq : (fun u => ∫ y in u..D.F a, D.mass y) ∘ D.F =ᶠ[𝓝 t]
      (fun b => ∫ v in a..b, D.J v) := by
    filter_upwards [Ioi_mem_nhds hat] with b hab
    have hb := ha.trans (show a < b from hab)
    rw [Function.comp_apply, intervalIntegral.integral_of_le (D.anti ha hb hab).le,
      intervalIntegral.integral_of_le (show a ≤ b from le_of_lt hab),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hj ha hab]
  have hd := HasDerivAt.of_comp_left (D.cont ht) hmd hJd (neg_ne_zero.mpr hmp.ne') heq
  convert! hd using 1
  have hq := D.qp ht
  have hx := Real.exp_pos (D.ρ * t)
  rw [mass, D.time ht, neg_mul D.ρ, Real.exp_neg]
  field_simp

/-- The wall velocity is the negative boundary current divided by the
mass density at the level reached by the wall. -/
theorem velocity (he : D.Exterior) (hl : D.Lip) {t : ℝ} (ht : 0 < t) :
    HasDerivAt D.F (-Real.exp (-D.ρ * t) * (D.J t / D.q (D.F t))) t :=
  D.velocity_of_jump (fun hu => D.J_cont hl hu) (fun ha hab => D.jump he hl ha hab) ht

theorem J_nonneg (he : D.Exterior) (hl : D.Lip) {t : ℝ} (ht : 0 < t) :
    0 ≤ D.J t := by
  have hd := D.velocity he hl ht
  have h := D.anti.antitoneOn.derivWithin_nonpos (x := t)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds ht), hd.deriv, neg_mul, neg_nonpos] at h
  have hq := nonneg_of_mul_nonneg_right h (Real.exp_pos _)
  simpa only [div_mul_cancel₀ _ (D.qp ht).ne'] using mul_nonneg hq (D.qp ht).le

end MathFin.BlackScholes.AmericanPut.Hyper.Wall.Data
