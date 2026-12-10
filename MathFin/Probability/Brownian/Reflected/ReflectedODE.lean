/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon, Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Reflected.Skorokhod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The reflected ODE with a continuous driver

For a globally Lipschitz drift `b` on `I → ℝ` (`I` finite), a start and a continuous additive
driver `w`, the reflected integral equation

  `x = Γ (start + ∫₀ˢ b(x_u) du + w)`

(the Skorokhod map `Γ` applied to the coordinates marked by `reflect`) has exactly one continuous
solution on every horizon `H ≥ 0`. The Picard map `x ↦ Γ(start + ∫ b(x) + w)` is not a
contraction in the uniform norm for large `H`, but its `n`-th iterate moves two paths at time `t`
by at most `(2 L t)ⁿ / n!` times their distance (the Skorokhod map is `2`-Lipschitz,
`productReflection_lipschitz`), and `(2 L H)ⁿ / n! < 1` for `n` large. A contraction of an
iterate has a unique fixed point, which is the unique fixed point of the map.

The driver is a deterministic continuous path, so nothing here is stochastic: a Brownian path is
one input. This is the additive-noise reflected SDE, solved path by path.

## Main definitions

* `MathFin.Skorokhod.reflectedInput`: the free input `start + ∫ b(x) + w`.
* `MathFin.Skorokhod.reflectedPicard`: its Skorokhod reflection, the Picard map.

## Main results

* `MathFin.Skorokhod.reflectedPicard_integral_bound`: one step is an integral Lipschitz map.
* `MathFin.Skorokhod.reflectedPicard_iterate_bound`: the factorial estimate for the iterates.
* `MathFin.Skorokhod.existsUnique_reflectedPicard_fixed`: existence and uniqueness of the
  solution on every finite horizon.
* `MathFin.Skorokhod.reflectedPicard_initial`: the solution starts at `start`.
* `MathFin.Skorokhod.existsUnique_scalarPicard_fixed`: the one-coordinate case, `scalarPicard`.

## Source

The Picard map, the integral estimate, the factorial iteration and the contraction argument are
Anoop R. Menon's, from MindFormal (commit `f21542b`, `MindFormal/Tools/ReflectedODE.lean`,
Apache-2.0). Changes in this port: the names; the horizon-independent uniqueness is stated as
`∃!` for the fixed point of the map.

## References

* [P.-L. Lions, A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*][LionsSznitman1984]
* [A. R. Menon, *MindFormal*][MenonMindFormal], `MindFormal/Tools/ReflectedODE.lean`

## Tags

reflected ODE, Skorokhod problem, Picard iteration, factorial contraction, Lipschitz drift,
MSC 60H10
-/

@[expose] public section

noncomputable section

namespace MathFin.Skorokhod

open Set MeasureTheory Filter
open scoped Topology Nat NNReal

/-- The free input of the reflected integral equation: the start, the integrated drift `b ∘ x` and
a continuous additive driving path `w`. The extension of `x` outside `[0, H]` is constant at the
endpoints and does not affect any displayed time integral on that interval. -/
def reflectedInput {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (b : (I → ℝ) → (I → ℝ)) (hb : Continuous b) (start : I → ℝ)
    (w x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  ⟨fun t ↦ start + (∫ s in (0 : ℝ)..(t : ℝ), b (x.IccExtend hH s)) + w t,
    continuous_const.add
      ((intervalIntegral.continuous_primitive
        (hb.comp (x.IccExtend hH).continuous).intervalIntegrable 0).comp
          continuous_subtype_val) |>.add w.continuous⟩

/-- One reflected Picard iteration for a continuous additive driver: the Skorokhod reflection of
the free input `start + ∫ b(x) + w`. A fixed point is a solution of the reflected equation
`x = Γ(start + ∫ b(x) + w)`, with the coordinates marked by `reflect` held at or above `0`. -/
def reflectedPicard {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ)) (hb : Continuous b)
    (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  productReflection reflect (reflectedInput hH b hb start w x)

/-- **One Picard step is an integral Lipschitz map.** On `H ≥ 0`, let `b` be globally Lipschitz
with constant `L`, and fix a start and a continuous driver. For two continuous candidate paths
whose pointwise distance through `t` is bounded by a continuous function `D ≥ 0` on `[0, t]`, one
reflected Picard iteration has distance at `t` at most `2 L ∫₀ᵗ D`. The coordinate mask is
arbitrary. -/
theorem reflectedPicard_integral_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    {L : ℝ≥0} (hb : LipschitzWith L b) (start : I → ℝ)
    (w x y : C(HorizonTime H, I → ℝ)) (t : HorizonTime H)
    (D : ℝ → ℝ) (hDc : Continuous D)
    (hDn : ∀ s ∈ Set.Icc 0 (t : ℝ), 0 ≤ D s)
    (hD : ∀ s, s ≤ t → ‖x s - y s‖ ≤ D s) :
    ‖reflectedPicard hH reflect b hb.continuous start w x t -
      reflectedPicard hH reflect b hb.continuous start w y t‖ ≤
        2 * L * ∫ s in (0 : ℝ)..(t : ℝ), D s := by
  have hi : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), D s :=
    intervalIntegral.integral_nonneg t.property.1 hDn
  have hbx : Continuous (fun s ↦ b (x.IccExtend hH s)) :=
    hb.continuous.comp (x.IccExtend hH).continuous
  have hby : Continuous (fun s ↦ b (y.IccExtend hH s)) :=
    hb.continuous.comp (y.IccExtend hH).continuous
  have bound := productReflection_error reflect
    (reflectedInput hH b hb.continuous start w x)
    (reflectedInput hH b hb.continuous start w y) t
    (mul_nonneg L.coe_nonneg hi) (by
      intro r hr
      change ‖(start + (∫ s in (0 : ℝ)..(r : ℝ), b (x.IccExtend hH s)) + w r) -
        (start + (∫ s in (0 : ℝ)..(r : ℝ), b (y.IccExtend hH s)) + w r)‖ ≤ _
      rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hbx.intervalIntegrable _ _)
          (hby.intervalIntegrable _ _)]
      calc
        _ ≤ ∫ s in (0 : ℝ)..(r : ℝ), (L : ℝ) * D s := by
          apply (intervalIntegral.norm_integral_le_integral_norm r.property.1).trans
          apply intervalIntegral.integral_mono_on r.property.1
            ((hbx.sub hby).norm.intervalIntegrable _ _)
            ((continuous_const.mul hDc).intervalIntegrable _ _)
          intro s hs
          let s' : HorizonTime H := ⟨s, hs.1, hs.2.trans r.property.2⟩
          have hs't : s' ≤ t := hs.2.trans hr
          have hx : x.IccExtend hH s = x s' := Set.IccExtend_val hH x s'
          have hy : y.IccExtend hH s = y s' := Set.IccExtend_val hH y s'
          change ‖b (x.IccExtend hH s) - b (y.IccExtend hH s)‖ ≤ (L : ℝ) * D s
          rw [hx, hy, ← dist_eq_norm]
          exact (hb.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hD s' hs't)
            L.coe_nonneg)
        _ = (L : ℝ) * ∫ s in (0 : ℝ)..(r : ℝ), D s :=
          intervalIntegral.integral_const_mul _ _
        _ ≤ (L : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), D s := by
          gcongr
          apply intervalIntegral.integral_mono_interval le_rfl r.property.1 hr
            ?_ (hDc.intervalIntegrable _ _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hDn s ⟨hs.1.le, hs.2⟩)
  simpa only [reflectedPicard, mul_assoc] using bound

/-- **The factorial estimate.** For a Lipschitz drift, any start, mask and continuous driver, the
`n`-th reflected Picard iterates of two continuous paths differ at `t` by at most
`(2 L t)ⁿ / n!` times their initial uniform distance. -/
theorem reflectedPicard_iterate_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    {L : ℝ≥0} (hb : LipschitzWith L b) (start : I → ℝ)
    (w x y : C(HorizonTime H, I → ℝ)) (n : ℕ) (t : HorizonTime H) :
    ‖((reflectedPicard hH reflect b hb.continuous start w)^[n] x) t -
      ((reflectedPicard hH reflect b hb.continuous start w)^[n] y) t‖ ≤
        ((2 * (L : ℝ)) * (t : ℝ)) ^ n / n ! * dist x y := by
  induction n generalizing t with
  | zero =>
    simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (f := x) (g := y) t)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply (reflectedPicard_integral_bound hH reflect b hb start w _ _ t
      (fun s ↦ ((2 * (L : ℝ)) * s) ^ n / n ! * dist x y) (by fun_prop)
      (by intro s hs; have hs0 := hs.1; positivity) (fun s _ ↦ ih s)).trans_eq
    simp only [mul_pow]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnfac : (n ! : ℝ) ≠ 0 := by positivity
    field_simp

/-- Some iterate of the reflected Picard map is a strict contraction in the uniform norm, on every
finite horizon: the factorial bound supplies this, not a smallness condition on `H`. -/
theorem reflectedPicard_contracting_iterate {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    {L : ℝ≥0} (hb : LipschitzWith L b) (start : I → ℝ)
    (w : C(HorizonTime H, I → ℝ)) :
    ∃ (n : ℕ) (c : ℝ≥0), ContractingWith c
      (reflectedPicard hH reflect b hb.continuous start w)^[n] := by
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop
    ((2 * (L : ℝ)) * H)).eventually (gt_mem_nhds zero_lt_one) |>.exists
  let c : ℝ≥0 := ⟨((2 * (L : ℝ)) * H) ^ n / n !, by positivity⟩
  refine ⟨n, c, hn, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [dist_eq_norm]
  apply (reflectedPicard_iterate_bound hH reflect b hb start w x y n t).trans
  change ((2 * (L : ℝ)) * (t : ℝ)) ^ n / n ! * dist x y ≤
    ((2 * (L : ℝ)) * H) ^ n / n ! * dist x y
  have ht0 := t.property.1
  gcongr
  exact t.property.2

/-- **The reflected ODE with a continuous driver.** On every finite horizon `H ≥ 0`, for a globally
Lipschitz drift `b` on a finite coordinate set, any start, any coordinate mask and any continuous
additive driver, the reflected integral equation `x = Γ(start + ∫ b(x) + w)` has exactly one
continuous solution. To keep the stated start the driver must start at zero and reflected
coordinates must start nonnegative (`reflectedPicard_initial`). -/
theorem existsUnique_reflectedPicard_fixed {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    {L : ℝ≥0} (hb : LipschitzWith L b) (start : I → ℝ)
    (w : C(HorizonTime H, I → ℝ)) :
    ∃! x : C(HorizonTime H, I → ℝ),
      reflectedPicard hH reflect b hb.continuous start w x = x := by
  obtain ⟨n, c, hc⟩ := reflectedPicard_contracting_iterate hH reflect b hb start w
  let F := reflectedPicard hH reflect b hb.continuous start w
  have hfix := hc.isFixedPt_fixedPoint_iterate
  refine ⟨_, hfix, ?_⟩
  intro y hy
  apply hc.fixedPoint_unique
  exact (show Function.IsFixedPt F y from hy).iterate n

/-- If the driver starts at zero and every reflected coordinate of `start` is nonnegative, any
fixed point of the reflected Picard map starts exactly at `start`. Unreflected coordinates are
signed. -/
theorem reflectedPicard_initial {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (b : (I → ℝ) → (I → ℝ))
    (hb : Continuous b) (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ))
    (hw : w ⟨0, le_rfl, hH⟩ = 0)
    (hs : ∀ i, reflect i = true → 0 ≤ start i)
    (hx : reflectedPicard hH reflect b hb start w x = x) :
    x ⟨0, le_rfl, hH⟩ = start := by
  have hi : reflectedInput hH b hb start w x ⟨0, le_rfl, hH⟩ = start := by
    simp [reflectedInput, hw]
  have he := productReflection_initial hH reflect (reflectedInput hH b hb start w x)
    (by simpa only [hi] using hs)
  change reflectedPicard hH reflect b hb start w x _ = _ at he
  simpa only [hx, hi] using he

/-! ### The scalar equation -/

section Scalar

variable {H : ℝ}

/-- The free input of the scalar reflected equation: the start, the integrated drift `b ∘ x` and a
continuous additive driver `w`. -/
def scalarInput (hH : 0 ≤ H) (b : ℝ → ℝ) (hb : Continuous b) (start : ℝ)
    (w x : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ start + (∫ s in (0 : ℝ)..(t : ℝ), b (x.IccExtend hH s)) + w t,
    continuous_const.add
      ((intervalIntegral.continuous_primitive
        (hb.comp (x.IccExtend hH).continuous).intervalIntegrable 0).comp
          continuous_subtype_val) |>.add w.continuous⟩

/-- One scalar reflected Picard iteration: the Skorokhod reflection of `start + ∫ b(x) + w`. A fixed
point solves `x = Γ(start + ∫ b(x) + w)`: the path `x` follows the drift and the driver, and is
pushed up at the floor `0` by the minimal regulator. -/
def scalarPicard (hH : 0 ≤ H) (b : ℝ → ℝ) (hb : Continuous b) (start : ℝ)
    (w x : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  reflection (scalarInput hH b hb start w x)

/-- A scalar path as a path in the one-coordinate vector space. -/
def toUnit (y : C(HorizonTime H, ℝ)) : C(HorizonTime H, Unit → ℝ) :=
  ⟨fun t _ ↦ y t, by fun_prop⟩

/-- A scalar drift acting on the single coordinate of `Unit → ℝ`. -/
def unitDrift (b : ℝ → ℝ) (z : Unit → ℝ) : Unit → ℝ := fun _ ↦ b (z ())

theorem pathCoordinate_toUnit (y : C(HorizonTime H, ℝ)) : pathCoordinate (toUnit y) () = y :=
  rfl

theorem toUnit_pathCoordinate (x : C(HorizonTime H, Unit → ℝ)) :
    toUnit (pathCoordinate x ()) = x :=
  rfl

theorem unitDrift_lipschitz {b : ℝ → ℝ} {L : ℝ≥0} (hb : LipschitzWith L b) :
    LipschitzWith L (unitDrift b) :=
  LipschitzWith.of_dist_le_mul fun z z' ↦ (dist_pi_le_iff (by positivity)).2 fun _ ↦
    (hb.dist_le_mul (z ()) (z' ())).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist z z' ()) L.coe_nonneg)

/-- The scalar Picard map is the single coordinate of the vector one. -/
theorem pathCoordinate_reflectedPicard_toUnit (hH : 0 ≤ H) {b : ℝ → ℝ} (hb : Continuous b)
    (hb' : Continuous (unitDrift b)) (start : ℝ) (w x : C(HorizonTime H, ℝ)) :
    pathCoordinate (reflectedPicard hH (fun _ : Unit ↦ true) (unitDrift b) hb'
      (fun _ ↦ start) (toUnit w) (toUnit x)) () = scalarPicard hH b hb start w x := by
  have hin : pathCoordinate (reflectedInput hH (unitDrift b) hb' (fun _ ↦ start)
      (toUnit w) (toUnit x)) () = scalarInput hH b hb start w x := by
    ext t
    have hi : IntervalIntegrable (fun s ↦ unitDrift b ((toUnit x).IccExtend hH s)) volume 0
        (t : ℝ) :=
      (hb'.comp ((toUnit x).IccExtend hH).continuous).intervalIntegrable _ _
    have hc := (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hi
    change (fun _ ↦ start) () + (∫ s in (0 : ℝ)..(t : ℝ),
      unitDrift b ((toUnit x).IccExtend hH s)) () + w t = _
    simp only [ContinuousLinearMap.proj_apply] at hc
    rw [← hc]
    rfl
  change reflection (pathCoordinate (reflectedInput hH (unitDrift b) hb' (fun _ ↦ start)
      (toUnit w) (toUnit x)) ()) = _
  rw [hin]
  rfl

/-- **The scalar reflected ODE with a continuous driver.** On every finite horizon, for a globally
Lipschitz drift `b` and a continuous driver `w`, the scalar reflected equation
`x = Γ(start + ∫ b(x) + w)` has exactly one continuous solution: the single-coordinate case of
`existsUnique_reflectedPicard_fixed`. -/
theorem existsUnique_scalarPicard_fixed (hH : 0 ≤ H) {b : ℝ → ℝ} {L : ℝ≥0}
    (hb : LipschitzWith L b) (start : ℝ) (w : C(HorizonTime H, ℝ)) :
    ∃! x : C(HorizonTime H, ℝ), scalarPicard hH b hb.continuous start w x = x := by
  have hb' := (unitDrift_lipschitz hb).continuous
  obtain ⟨x', hx', huniq⟩ := existsUnique_reflectedPicard_fixed hH (fun _ : Unit ↦ true)
    (unitDrift b) (unitDrift_lipschitz hb) (fun _ ↦ start) (toUnit w)
  refine ⟨pathCoordinate x' (), ?_, fun y hy ↦ ?_⟩
  · calc scalarPicard hH b hb.continuous start w (pathCoordinate x' ())
        = pathCoordinate (reflectedPicard hH (fun _ : Unit ↦ true) (unitDrift b) hb'
            (fun _ ↦ start) (toUnit w) (toUnit (pathCoordinate x' ()))) () :=
          (pathCoordinate_reflectedPicard_toUnit hH hb.continuous hb' start w _).symm
      _ = pathCoordinate x' () := by
        rw [toUnit_pathCoordinate]
        exact congrArg (fun q ↦ pathCoordinate q ()) hx'
  · have hy' : toUnit y = x' := huniq _ (by
      calc reflectedPicard hH (fun _ : Unit ↦ true) (unitDrift b) hb' (fun _ ↦ start)
            (toUnit w) (toUnit y)
          = toUnit (pathCoordinate (reflectedPicard hH (fun _ : Unit ↦ true) (unitDrift b) hb'
            (fun _ ↦ start) (toUnit w) (toUnit y)) ()) := rfl
        _ = toUnit (scalarPicard hH b hb.continuous start w y) := by
          rw [pathCoordinate_reflectedPicard_toUnit hH hb.continuous hb' start w y]
        _ = toUnit y := by rw [hy])
    rw [← hy']
    rfl

/-- If the driver starts at zero and `start ≥ 0`, a fixed point of the scalar Picard map starts at
`start`. -/
theorem scalarPicard_initial (hH : 0 ≤ H) {b : ℝ → ℝ} (hb : Continuous b) {start : ℝ}
    (hs : 0 ≤ start) {w x : C(HorizonTime H, ℝ)} (hw : w ⟨0, le_rfl, hH⟩ = 0)
    (hx : scalarPicard hH b hb start w x = x) : x ⟨0, le_rfl, hH⟩ = start := by
  have hi : scalarInput hH b hb start w x ⟨0, le_rfl, hH⟩ = start := by
    simp [scalarInput, hw]
  have he := (reflection_initial hH (scalarInput hH b hb start w x) (by rw [hi]; exact hs)).2
  change scalarPicard hH b hb start w x _ = _ at he
  simpa only [hx, hi] using he

end Scalar

end MathFin.Skorokhod
