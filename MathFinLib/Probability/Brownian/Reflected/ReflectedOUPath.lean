/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Reflected.ReflectedODE

/-!
# The reflected Ornstein–Uhlenbeck equation, path by path

The scalar equation `x = Γ(−ν ∫ x + w)` of `ReflectedODE` with the drift `z ↦ −ν z`, the start `0`
and a continuous driver `w` with `w 0 = 0`. The integrating factor `e^{νt}` removes the drift:
with the lift `M t = e^{νt} w t − ∫₀ᵗ ν e^{νs} w s ds`, the solution is

  `x t = e^{−νt} · Γ(M) t`,

the Skorokhod reflection of the lifted driver, scaled back. The proof checks that this path, with
regulator `k t = e^{−νt} K t + ∫₀ᵗ ν e^{−νs} K s ds` for `K` the regulator of `M`, solves the
Skorokhod problem for the free input `−ν ∫ x + w`; by uniqueness of the Skorokhod problem its
regulator is the running maximum, so `x` is a fixed point of the Picard map, hence the unique
one.

The same file holds the deterministic clock `τ(t) = G² (e^{2νt} − 1) / (2ν)` of the lifted driver
`G · w` at the level of paths: its inverse and monotonicity, used to compare `Γ(M)` at time `t` with
a reflection on the clocked time axis.

## Main definitions

* `MathFinLib.ReflectedOU.ouDrift`: the drift `z ↦ −ν z`.
* `MathFinLib.ReflectedOU.lift`: the integrating-factor transform of a driver.
* `MathFinLib.ReflectedOU.clock`, `MathFinLib.ReflectedOU.inverseClock`: the quadratic-variation
  clock of
  the lifted driver and its inverse.
* `MathFinLib.ReflectedOU.ouVariance`: `G² (1 − e^{−2νt}) / (2ν)`.

## Main results

* `MathFinLib.ReflectedOU.scalarPicard_decay_reflection_lift`: the explicit path is a fixed point of
  the reflected Picard map.
* `MathFinLib.ReflectedOU.eq_decay_reflection_lift`: every solution of the reflected equation is
  `e^{−νt} Γ(M) t`.
* `MathFinLib.ReflectedOU.exp_neg_sq_mul_clock`: `e^{−2νt} τ(t) = G² (1 − e^{−2νt}) / (2ν)`.

## Source

Anoop R. Menon's: from MindFormal (commit `f21542b`, `MindFormal/Tools/ReflectedOU/`:
`Exponential.lean`, `Clock.lean`, `IntegratingFactor.lean`, Apache-2.0). Changes in this port:
the physical regulator of the explicit solution is shown to solve the Skorokhod problem, and
`IsRegulator.eq_regulatorCM` identifies it with the running maximum, where MindFormal compares two
solutions of the reflected integral equation by a last-contact argument; the variance
`ouVariance` replaces his `chi`.

## References

* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/ReflectedOU/`
* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

reflected Ornstein–Uhlenbeck, integrating factor, Skorokhod problem, deterministic clock,
MSC 60J60, MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFinLib.ReflectedOU

open Set MeasureTheory
open scoped NNReal
open MathFinLib.Skorokhod

/-! ### The clock and the variance -/

/-- The deterministic quadratic-variation clock of the integrating-factor driver `G · w`:
`G² (e^{2νt} − 1) / (2ν)`. -/
def clock (ν G t : ℝ) : ℝ := G ^ 2 * (Real.exp (2 * ν * t) - 1) / (2 * ν)

/-- The variance `G² (1 − e^{−2νt}) / (2ν)` of the Ornstein–Uhlenbeck process at time `t`. -/
def ouVariance (ν G t : ℝ) : ℝ := G ^ 2 * (1 - Real.exp (-2 * ν * t)) / (2 * ν)

theorem clock_pos {ν G t : ℝ} (hν : 0 < ν) (hG : 0 < G) (ht : 0 < t) :
    0 < clock ν G t := by
  unfold clock
  exact div_pos (mul_pos (sq_pos_of_pos hG)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))) (by positivity)

theorem clock_nonneg {ν G t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    0 ≤ clock ν G t := by
  unfold clock
  exact div_nonneg (mul_nonneg (sq_nonneg G)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))) (by positivity)

theorem ouVariance_nonneg {ν G t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    0 ≤ ouVariance ν G t := by
  unfold ouVariance
  exact div_nonneg (mul_nonneg (sq_nonneg G)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))) (by positivity)

/-- Scaling the clock by `e^{−2νt}` gives the variance of the process. -/
theorem exp_neg_sq_mul_clock {ν G t : ℝ} :
    Real.exp (-ν * t) ^ 2 * clock ν G t = ouVariance ν G t := by
  rw [ouVariance, clock]
  have he : Real.exp (-ν * t) ^ 2 * Real.exp (2 * ν * t) = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  have hn : Real.exp (-ν * t) ^ 2 = Real.exp (-2 * ν * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = G ^ 2 * (Real.exp (-ν * t) ^ 2 * Real.exp (2 * ν * t) -
      Real.exp (-ν * t) ^ 2) / (2 * ν) := by ring
    _ = _ := by rw [he, hn]

/-- The clock as a map `ℝ≥0 → ℝ≥0`. -/
def clockNN {ν : ℝ} (hν : 0 < ν) (G : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  ⟨clock ν G t, clock_nonneg hν t.coe_nonneg⟩

/-- The inverse of the clock: `s ↦ log (1 + 2 ν s / G²) / (2 ν)`. -/
def inverseClock {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (s : ℝ≥0) : ℝ≥0 :=
  ⟨Real.log (1 + 2 * ν * s / G ^ 2) / (2 * ν), div_nonneg
    (Real.log_nonneg (by
      have : 0 ≤ 2 * ν * s / G ^ 2 := by positivity
      linarith)) (by positivity)⟩

theorem clock_inverse {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (s : ℝ≥0) :
    clockNN hν G (inverseClock hν hG s) = s := by
  apply NNReal.eq
  change G ^ 2 * (Real.exp (2 * ν * (Real.log (1 + 2 * ν * s / G ^ 2) / (2 * ν))) - 1) /
    (2 * ν) = s
  rw [mul_div_cancel₀ _ (by positivity : 2 * ν ≠ 0),
    Real.exp_log (by positivity : 0 < 1 + 2 * ν * s / G ^ 2)]
  field_simp
  ring

theorem inverse_clock {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (t : ℝ≥0) :
    inverseClock hν hG (clockNN hν G t) = t := by
  apply NNReal.eq
  change Real.log (1 + 2 * ν * (G ^ 2 * (Real.exp (2 * ν * t) - 1) / (2 * ν)) / G ^ 2) /
    (2 * ν) = t
  have he : 1 + 2 * ν * (G ^ 2 * (Real.exp (2 * ν * t) - 1) / (2 * ν)) / G ^ 2 =
      Real.exp (2 * ν * t) := by
    field_simp
    ring
  rw [he, Real.log_exp]
  field_simp

theorem clockNN_strictMono {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) :
    StrictMono (clockNN hν G) := by
  intro a b hab
  change clock ν G a < clock ν G b
  unfold clock
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (by positivity))) 1)
      (sq_pos_of_pos hG)) (by positivity)

theorem inverseClock_continuous {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) :
    Continuous (inverseClock hν hG) := by
  apply Continuous.subtype_mk
  apply Continuous.div_const
  apply Continuous.log (by fun_prop)
  intro s
  exact ne_of_gt (by positivity : 0 < 1 + 2 * ν * (s : ℝ) / G ^ 2)

/-! ### The integrating-factor lift -/

/-- A continuous driver's integrating-factor transform, defined by ordinary integrals. The
extension is clamped to the working finite horizon. -/
def lift {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (w : C(HorizonTime H, ℝ)) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ Real.exp (ν * t) * w t -
      ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) * w.IccExtend hH s,
    (by
      have hc : Continuous (fun s : ℝ ↦ ν * Real.exp (ν * s) * w.IccExtend hH s) := by
        fun_prop
      exact (by fun_prop : Continuous (fun t : HorizonTime H ↦
        Real.exp (ν * t) * w t)).sub
          ((intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b)
            (a := (0 : ℝ))).comp continuous_subtype_val))⟩

theorem lift_zero {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (w : C(HorizonTime H, ℝ)) :
    lift hH ν w ⟨0, le_rfl, hH⟩ = w ⟨0, le_rfl, hH⟩ := by simp [lift]

/-- The elementary Volterra resolvent identity: `e^{−νt} M t + ∫₀ᵗ ν e^{−νs} M s ds = w t`. No
differentiability of the driver is assumed: only the accumulated integral is differentiated. -/
theorem lift_resolvent {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (w : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    Real.exp (-ν * t) * lift hH ν w t +
      (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (-ν * s) *
        (lift hH ν w).IccExtend hH s) = w t := by
  let W := w.IccExtend hH
  let J : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, ν * Real.exp (ν * s) * W s
  let F : ℝ → ℝ := fun r ↦ Real.exp (-ν * r) * J r
  have hc : Continuous (fun s : ℝ ↦ ν * Real.exp (ν * s) * W s) := by
    dsimp [W]; fun_prop
  have hJ (r : ℝ) : HasDerivAt J (ν * Real.exp (ν * r) * W r) r :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hF (r : ℝ) : HasDerivAt F (ν * (W r - F r)) r := by
    have hd := (((hasDerivAt_id r).const_mul (-ν)).exp.mul (hJ r))
    change HasDerivAt (fun s ↦ Real.exp (-ν * s) * J s) _ r
    apply hd.congr_deriv
    dsimp only [F, id_eq]
    simp only [mul_one]
    have he : Real.exp (-ν * r) * Real.exp (ν * r) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      _ = -ν * (Real.exp (-ν * r) * J r) + ν * W r *
        (Real.exp (-ν * r) * Real.exp (ν * r)) := by ring
      _ = _ := by rw [he]; ring
  have hFc : Continuous F := by dsimp [F, J]; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hF r) ((continuous_const.mul
      ((by dsimp [W]; fun_prop : Continuous W).sub hFc)).intervalIntegrable 0 (t : ℝ))
  have he (r : HorizonTime H) :
      Real.exp (-ν * r) * lift hH ν w r = w r - F r := by
    change Real.exp (-ν * r) * (Real.exp (ν * r) * w r - J r) = w r - F r
    dsimp only [F]
    have he : Real.exp (-ν * r) * Real.exp (ν * r) = 1 := by
      rw [← Real.exp_add]; simp
    rw [mul_sub, ← mul_assoc, he, one_mul]
  have hij : (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (-ν * s) *
      (lift hH ν w).IccExtend hH s) = F t := by
    have hF0 : F 0 = 0 := by simp [F, J]
    rw [hF0, sub_zero] at hi
    rw [← hi]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.property.1] at hr
    let s : HorizonTime H := ⟨r, hr.1, hr.2.trans t.property.2⟩
    change ν * Real.exp (-ν * r) * (lift hH ν w).IccExtend hH r = ν * (W r - F r)
    rw [show (lift hH ν w).IccExtend hH r = lift hH ν w s from
      Set.IccExtend_val hH (lift hH ν w) s]
    rw [mul_assoc, he s]
    rw [show W r = w s from Set.IccExtend_val hH w s]
  rw [hij, he]
  ring

/-! ### The explicit solution solves the Skorokhod problem -/

theorem decay_integral (ν a b : ℝ) :
    (∫ s in a..b, ν * Real.exp (-ν * s)) = Real.exp (-ν * a) - Real.exp (-ν * b) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ -Real.exp (-ν * r))
      (ν * Real.exp (-ν * s)) s := by
    have hd := (((hasDerivAt_id s).const_mul (-ν)).exp.neg)
    change HasDerivAt (fun r : ℝ ↦ -Real.exp (-ν * r)) _ s at hd
    apply hd.congr_deriv
    dsimp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ ν * Real.exp (-ν * s))).intervalIntegrable a b)
  linarith

/-- A path scaled back by `e^{−νt}`. -/
def decay {H : ℝ} (ν : ℝ) (f : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ Real.exp (-ν * t) * f t, by fun_prop⟩

/-- The physical regulator `e^{−νt} K t + ∫₀ᵗ ν e^{−νs} K s ds`, recovered from the
integrating-factor regulator `K`. -/
def lowerRegulator {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (k : C(HorizonTime H, ℝ)) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ decay ν k t + ∫ s in (0 : ℝ)..(t : ℝ), ν * (decay ν k).IccExtend hH s,
    (decay ν k).continuous.add
      ((intervalIntegral.continuous_primitive (fun a b ↦
        (continuous_const.mul ((decay ν k).IccExtend hH).continuous).intervalIntegrable a b)
        (a := (0 : ℝ))).comp continuous_subtype_val)⟩

theorem lowerRegulator_difference {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (k : C(HorizonTime H, ℝ)) (a b : HorizonTime H) :
    lowerRegulator hH ν k b - lowerRegulator hH ν k a =
      decay ν k b - decay ν k a +
        ∫ s in (a : ℝ)..(b : ℝ), ν * (decay ν k).IccExtend hH s := by
  have hc : Continuous (fun s : ℝ ↦ ν * (decay ν k).IccExtend hH s) := by fun_prop
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (a : ℝ))
    (hc.intervalIntegrable (μ := volume) (a : ℝ) (b : ℝ))
  change (decay ν k b + _) - (decay ν k a + _) = _
  linarith

theorem lowerRegulator_monotone {H : ℝ} (hH : 0 ≤ H) {ν : ℝ} (hν : 0 ≤ ν)
    (k : C(HorizonTime H, ℝ)) (hk : Monotone k) : Monotone (lowerRegulator hH ν k) := by
  intro a b hab
  have hc : Continuous (fun s : ℝ ↦ ν * (decay ν k).IccExtend hH s) := by fun_prop
  have hc' : Continuous (fun s : ℝ ↦ ν * Real.exp (-ν * s) * k a) := by fun_prop
  have hi : (∫ s in (a : ℝ)..(b : ℝ), ν * Real.exp (-ν * s) * k a) ≤
      ∫ s in (a : ℝ)..(b : ℝ), ν * (decay ν k).IccExtend hH s := by
    apply intervalIntegral.integral_mono_on hab
      (hc'.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro s hs
    let r : HorizonTime H := ⟨s, a.property.1.trans hs.1, hs.2.trans b.property.2⟩
    rw [show (decay ν k).IccExtend hH s = decay ν k r from
      Set.IccExtend_val hH (decay ν k) r]
    change ν * Real.exp (-ν * s) * k a ≤ ν * (Real.exp (-ν * s) * k r)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk hs.1) (mul_nonneg hν (Real.exp_pos _).le)
  rw [intervalIntegral.integral_mul_const, decay_integral] at hi
  have hm := mul_le_mul_of_nonneg_left (hk hab) (Real.exp_pos (-ν * (b : ℝ))).le
  have hd := lowerRegulator_difference hH ν k a b
  change lowerRegulator hH ν k b - lowerRegulator hH ν k a =
    Real.exp (-ν * b) * k b - Real.exp (-ν * a) * k a +
      (∫ s in (a : ℝ)..(b : ℝ), ν * (decay ν k).IccExtend hH s) at hd
  nlinarith

theorem lowerRegulator_flat {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (k : C(HorizonTime H, ℝ)) (a b : HorizonTime H) (hab : a ≤ b)
    (hk : ∀ r ∈ Icc a b, k r = k a) :
    lowerRegulator hH ν k a = lowerRegulator hH ν k b := by
  have hi : (∫ s in (a : ℝ)..(b : ℝ), ν * (decay ν k).IccExtend hH s) =
      (Real.exp (-ν * a) - Real.exp (-ν * b)) * k a := by
    calc
      _ = ∫ s in (a : ℝ)..(b : ℝ), ν * Real.exp (-ν * s) * k a := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (show (a : ℝ) ≤ b from hab)] at hs
        let r : HorizonTime H := ⟨s, a.property.1.trans hs.1, hs.2.trans b.property.2⟩
        change ν * (decay ν k).IccExtend hH s = _
        rw [show (decay ν k).IccExtend hH s = decay ν k r from
          Set.IccExtend_val hH (decay ν k) r]
        change ν * (Real.exp (-ν * s) * k r) = ν * Real.exp (-ν * s) * k a
        rw [hk r hs]
        ring
      _ = _ := by rw [intervalIntegral.integral_mul_const, decay_integral]
  have hd := lowerRegulator_difference hH ν k a b
  rw [hi] at hd
  change lowerRegulator hH ν k b - lowerRegulator hH ν k a =
    Real.exp (-ν * b) * k b - Real.exp (-ν * a) * k a +
      (Real.exp (-ν * a) - Real.exp (-ν * b)) * k a at hd
  rw [hk b ⟨hab, le_rfl⟩] at hd
  linarith

/-- The Ornstein–Uhlenbeck drift `z ↦ −ν z`. -/
def ouDrift (ν : ℝ≥0) (z : ℝ) : ℝ := -(ν : ℝ) * z

theorem ouDrift_lipschitz (ν : ℝ≥0) : LipschitzWith ν (ouDrift ν) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ le_of_eq ?_
  rw [Real.dist_eq, Real.dist_eq, ouDrift, ouDrift,
    show -(ν : ℝ) * x - -(ν : ℝ) * y = -(ν : ℝ) * (x - y) by ring, abs_mul, abs_neg,
    abs_of_nonneg ν.coe_nonneg]

/-- **The explicit integrating-factor reflection solves the reflected equation.** For a driver
with `w 0 = 0`, the path `e^{−νt} Γ(M) t` is a fixed point of the scalar Picard map with drift
`z ↦ −ν z` and start `0`. Its physical regulator solves the Skorokhod problem for the free input,
so by uniqueness it is the running maximum. -/
theorem scalarPicard_decay_reflection_lift {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) :
    scalarPicard hH (ouDrift ν) (ouDrift_lipschitz ν).continuous 0 w
      (decay ν (reflection (lift hH ν w))) = decay ν (reflection (lift hH ν w)) := by
  set M := lift hH (ν : ℝ) w
  set K := regulatorCM M
  set X := decay (ν : ℝ) (reflection M)
  set F := scalarInput hH (ouDrift ν) (ouDrift_lipschitz ν).continuous 0 w X
  have hM0 : M ⟨0, le_rfl, hH⟩ = 0 := (lift_zero hH ν w).trans hw
  have hK0 : K ⟨0, le_rfl, hH⟩ = 0 := (reflection_initial hH M hM0.ge).1
  have hX0 : X ⟨0, le_rfl, hH⟩ = 0 := by
    change Real.exp (-ν * 0) * reflection M ⟨0, le_rfl, hH⟩ = 0
    rw [(reflection_initial hH M hM0.ge).2, hM0, mul_zero]
  -- the identity `X = F + k`
  have hXeq (t : HorizonTime H) : F t + lowerRegulator hH ν K t = X t := by
    have hi : (∫ s in (0 : ℝ)..(t : ℝ), ouDrift ν (X.IccExtend hH s)) =
        -(∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * Real.exp (-ν * s) * M.IccExtend hH s) -
        (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (decay ν K).IccExtend hH s) := by
      rw [show -(∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * Real.exp (-ν * s) * M.IccExtend hH s) -
          (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (decay ν K).IccExtend hH s) =
        -((∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * Real.exp (-ν * s) * M.IccExtend hH s) +
          (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (decay ν K).IccExtend hH s)) by ring]
      rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun s : ℝ ↦
          (ν : ℝ) * Real.exp (-ν * s) * M.IccExtend hH s)).intervalIntegrable 0 (t : ℝ))
        ((by fun_prop : Continuous (fun s : ℝ ↦
          (ν : ℝ) * (decay ν K).IccExtend hH s)).intervalIntegrable 0 (t : ℝ)),
        ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
      change -(ν : ℝ) * X.IccExtend hH s =
        -((ν : ℝ) * Real.exp (-ν * s) * M.IccExtend hH s +
          (ν : ℝ) * (decay ν K).IccExtend hH s)
      rw [show X.IccExtend hH s = X r from Set.IccExtend_val hH X r,
        show M.IccExtend hH s = M r from Set.IccExtend_val hH M r,
        show (decay ν K).IccExtend hH s = decay ν K r from
          Set.IccExtend_val hH (decay ν K) r]
      change -(ν : ℝ) * (Real.exp (-ν * s) * (M r + K r)) =
        -((ν * Real.exp (-ν * s) * M r) + (ν * (Real.exp (-ν * s) * K r)))
      ring
    have he := lift_resolvent hH (ν : ℝ) w t
    change Real.exp (-ν * t) * M t + (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * Real.exp (-ν * s) *
      M.IccExtend hH s) = w t at he
    rw [show F t = 0 + (∫ s in (0 : ℝ)..(t : ℝ), ouDrift ν (X.IccExtend hH s)) + w t from
      scalarInput_apply hH _ _ 0 w X t]
    change (0 + (∫ s in (0 : ℝ)..(t : ℝ), ouDrift ν (X.IccExtend hH s)) + w t) +
      (Real.exp (-ν * t) * K t + _) = Real.exp (-ν * t) * (M t + K t)
    rw [hi]
    linarith
  have hreg : IsRegulator hH F (lowerRegulator hH ν K) := by
    refine ⟨?_, ?_, fun t ↦ ?_, fun a b hab hp ↦ ?_⟩
    · simp [lowerRegulator, decay, hK0]
    · exact lowerRegulator_monotone hH ν.coe_nonneg K (regulator_monotone M)
    · rw [hXeq]
      change 0 ≤ Real.exp (-ν * t) * reflection M t
      exact mul_nonneg (Real.exp_pos _).le (reflection_nonneg M t).2
    · apply lowerRegulator_flat hH ν K a b hab
      have he : K a = K b := regulator_flat M a b hab (by
        intro r hr
        have hh := hp r hr
        rw [hXeq] at hh
        change 0 < Real.exp (-ν * r) * reflection M r at hh
        exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hh)
      intro r hr
      exact le_antisymm ((regulator_monotone M hr.2).trans_eq he.symm)
        (regulator_monotone M hr.1)
  have hk := hreg.eq_regulatorCM
  change reflection F = X
  ext t
  have hkt : lowerRegulator hH ν K t = regulator F t :=
    congrArg (fun q : C(HorizonTime H, ℝ) ↦ q t) hk
  calc F t + regulator F t = F t + lowerRegulator hH ν K t := by rw [hkt]
    _ = X t := hXeq t

/-- **The reflected Ornstein–Uhlenbeck equation, solved by the integrating factor.** For a
continuous driver with `w 0 = 0`, every solution `x` of `x = Γ(−ν ∫ x + w)` is
`x t = e^{−νt} · Γ(M) t`, where `M` is the integrating-factor lift of `w`. -/
theorem eq_decay_reflection_lift {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (w x : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0)
    (hx : scalarPicard hH (ouDrift ν) (ouDrift_lipschitz ν).continuous 0 w x = x) :
    x = decay ν (reflection (lift hH ν w)) :=
  ((existsUnique_scalarPicard_fixed hH (ouDrift_lipschitz ν) 0 w).unique hx
    (scalarPicard_decay_reflection_lift hH ν w hw))

end MathFinLib.ReflectedOU
