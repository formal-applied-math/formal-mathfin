/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.LateMaturity.SharpLower
public import MathFinLib.Models.BlackScholes.American.Stopping.HeatPricing.PricingDirichlet

/-! # An explicit supersolution at the sharp heat scale

For `v > 0` the envelope `C (x - d) exp (envelopePhase v a (x - d) t)` is built from the radius
`√(u² + y²)` with heat time `u = 2 v (1 + t)`. When `k - h - 1 = 2 a` and `v² = k + a²`, the
pricing operator applied to the envelope is nonnegative at every `x ≥ d` and `t ≥ 0`.

## Main definitions

* `heatRadius`: the radius `√(u² + y²)`.
* `heatTime`: the heat time `2 v (1 + t)`.
* `envelopePhase`: the exponent of the envelope.
* `envelope`: the envelope `C (x - d) exp (envelopePhase v a (x - d) t)` on `(x, t)`.

## Main results

* `heatTime_pos`, `heatRadius_sq`, `heatRadius_ge`, `heatRadius_pos`: elementary properties.
* `radial_sign`: for `v, u > 0` and `R ≥ u`, the radial expression
  `v² (1 - u / R)² + 8 / u² + (v / u) ((u / R)³ + 2 (u / R) - 3)` is nonnegative.
* `envelope_pricing`: for `v, C > 0`, `t ≥ 0`, `k - h - 1 = 2 a`, `v² = k + a²` and `d ≤ x`,
  the pricing operator of the envelope at `(x, t)` is nonnegative.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

supersolution, heat equation, pricing operator, comparison, MSC 35K10, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Geometry
open Stopping Boundary Hyper
noncomputable section

/-- The radius `√(u² + y²)`. -/
def heatRadius (u y : ℝ) := Real.sqrt (u^2+y^2)
/-- The heat time `2 v (1 + t)`. -/
def heatTime (v t : ℝ) := 2*v*(1+t)
/-- The exponent `-a y - v² t - (3/2) log (1 + t) - 4 / (v u) - v (√(u² + y²) - u)` of the
envelope, with `u = heatTime v t`. -/
def envelopePhase (v a y t : ℝ) : ℝ :=
  let u := heatTime v t; -a*y - v^2*t - 3/2*Real.log (1+t) - 4/(v*u) - v*(heatRadius u y - u)

/-- The envelope `C (x - d) exp (envelopePhase v a (x - d) t)` at `z = (x, t)`. -/
def envelope (v a d C : ℝ) (z : ℝ × ℝ) : ℝ :=
  C*(z.1-d)*Real.exp (envelopePhase v a (z.1-d) z.2)

variable {u v t x : ℝ}

theorem heatTime_pos (hv : 0 < v) (ht : 0 ≤ t) : 0 < heatTime v t := by
  unfold heatTime; positivity

theorem heatRadius_sq (u y : ℝ) : heatRadius u y ^ 2 = u^2+y^2 :=
  Real.sq_sqrt (by positivity)

theorem heatRadius_ge (u y : ℝ) : u ≤ heatRadius u y :=
  Real.le_sqrt_of_sq_le (by nlinarith)

theorem heatRadius_pos (hu : 0 < u) (y : ℝ) : 0 < heatRadius u y :=
  hu.trans_le (heatRadius_ge u y)

private theorem radius_x (hu : 0 < u) (x d : ℝ) :
    HasDerivAt (fun y => heatRadius u (y-d)) ((x-d)/heatRadius u (x-d)) x := by
  have h := (((hasDerivAt_id' x).sub_const d).pow 2).const_add (u^2)
  convert! h.sqrt (by simp only [Pi.pow_apply]; positivity) using 1
  simp only [heatRadius, Pi.pow_apply]
  ring

private theorem phase_x (hv : 0 < v) (ht : 0 ≤ t) (a d x : ℝ) :
    HasDerivAt (fun y => envelopePhase v a (y-d) t)
      (-a - v*((x-d)/heatRadius (heatTime v t) (x-d))) x := by
  unfold envelopePhase
  simpa using (((((((hasDerivAt_id' x).sub_const d).const_mul (-a)).sub_const (v^2*t)).sub_const
      (3/2*Real.log (1+t))).sub_const (4/(v*heatTime v t))).fun_sub
      (((radius_x (heatTime_pos hv ht) x d).sub_const (heatTime v t)).const_mul v))

private theorem phase_t (hv : 0 < v) (ht : 0 ≤ t) (a y : ℝ) :
    HasDerivAt (fun s => envelopePhase v a y s)
      (-(v^2)-3*v/(heatTime v t)+8/(heatTime v t)^2 -
        v*(2*v*heatTime v t/heatRadius (heatTime v t) y - 2*v)) t := by
  have hp := heatTime_pos hv ht
  have hn := heatRadius_pos hp y
  have ht1 : 0 < 1+t := by positivity
  have ht' := (hasDerivAt_id' t).const_add 1
  have hh : HasDerivAt (heatTime v) (2*v) t := by
    unfold heatTime
    simpa using ht'.const_mul (2*v)
  have hr : HasDerivAt (fun s => heatRadius (heatTime v s) y)
      (2*v*heatTime v t/heatRadius (heatTime v t) y) t := by
    convert! (((hh.pow 2).add_const (y^2)).sqrt (by simp only [Pi.pow_apply]; positivity)) using 1
    simp only [heatRadius, Pi.pow_apply]
    ring
  have hb := (((((hasDerivAt_id' t).const_mul (v^2)).const_sub (-a*y)).fun_sub
    ((ht'.log ht1.ne').const_mul (3/2))).fun_sub
    ((hasDerivAt_const t (4:ℝ)).fun_div (hh.const_mul v) (by positivity))).fun_sub
    ((hr.fun_sub hh).const_mul v)
  convert! hb using 1
  have he : 3*v / heatTime v t = 3/2 / (1+t) := by unfold heatTime; field_simp
  rw [he]
  field_simp
  ring

/-- Algebraic certificate for the radial heat residual. -/
theorem radial_sign (hv : 0 < v) (hu : 0 < u) {R : ℝ} (hR : u ≤ R) :
    0 ≤ v^2*(1-u/R)^2 + 8/u^2 + v/u*((u/R)^3 + 2*(u/R) - 3) := by
  let z := u/R
  have hz : 0 ≤ z := div_nonneg hu.le (hu.le.trans hR)
  have h : 0 ≤ z^3 + 2*z - 3 + 5*(1-z) := by
    nlinarith only [mul_nonneg (sq_nonneg (1-z)) (show 0 ≤ z+2 by linarith)]
  have hq := mul_nonneg (div_pos hv hu).le h
  change 0 ≤ v^2*(1-z)^2 + 8/u^2 + v/u*(z^3+2*z-3)
  have hid : v^2*(1-z)^2 + 8/u^2 + v/u*(z^3+2*z-3) =
      (v*(1-z)-5/(2*u))^2 + 7/(4*u^2) + v/u*(z^3 + 2*z - 3 + 5*(1-z)) := by
    field_simp
    ring
  rw [hid]
  exact add_nonneg (by positivity) hq

theorem envelope_pricing {k h a d C : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hC : 0 < C) (ha : k-h-1=2*a) (he : v^2=k+a^2) (hx : d ≤ x) :
    0 ≤ pricingOperator k h (envelope v a d C) (x,t) := by
  have radial_identity {k h a v R u y : ℝ} (ha : k-h-1 = 2*a)
      (hv : v^2=k+a^2) (hu : 0 < u) (hR : 0 < R) (hs : R^2=u^2+y^2) :
      let p := -a - v*(y/R)
      let q := -(v^2)-3*v/u+8/u^2 - v*(2*v*u/R - 2*v)
      y*q - (2*p+y*(p^2 - v*(u^2/R^3))) - (k-h-1)*(1+y*p)+k*y =
        y*(v^2*(1-u/R)^2 + 8/u^2 + v/u*((u/R)^3 + 2*(u/R) - 3)) := by
    dsimp
    rw [ha,show k = v^2-a^2 by linarith]
    field_simp
    ring_nf
    grind
  let u := heatTime v t
  let R := fun z => heatRadius u (z-d)
  let E := fun z => Real.exp (envelopePhase v a (z-d) t)
  let p := fun z => -a-v*((z-d)/R z)
  let q := -(v^2)-3*v/u+8/u^2-v*(2*v*u/R x-2*v)
  have hu : 0 < u := heatTime_pos hv ht
  have hr : 0 < R x := heatRadius_pos hu _
  have hs : (R x)^2 = u^2 + (x-d)^2 := heatRadius_sq _ _
  have hd (z : ℝ) : HasDerivAt E (E z * p z) z := (phase_x hv ht a d z).exp
  have hp : HasDerivAt p (-v*(u^2/(R x)^3)) x := by
    have h : HasDerivAt R ((x-d)/R x) x := radius_x hu x d
    convert! ((((hasDerivAt_id' x).sub_const d).fun_div h hr.ne').const_mul v).const_sub (-a)
      using 1
    field_simp
    linear_combination hs
  have hx' : deriv (fun z => envelope v a d C (z,t)) = fun z =>
      C*1*E z+C*(z-d)*(E z*p z) :=
    funext fun z => ((((hasDerivAt_id' z).sub_const d).const_mul C).fun_mul (hd z)).deriv
  have hxx := ((hd x).const_mul (C*1)).fun_add
    ((((hasDerivAt_id' x).sub_const d).const_mul C).fun_mul ((hd x).fun_mul hp))
  have htime : HasDerivAt (fun s => envelope v a d C (x,s)) (C*(x-d)*(E x*q)) t :=
    (phase_t hv ht a (x-d)).exp.const_mul (C*(x-d))
  unfold pricingOperator
  dsimp only
  rw [htime.deriv,hx',hxx.deriv]
  have hi := radial_identity (y := x-d) ha he hu hr hs
  have hn : 0 ≤ C * E x * ((x-d)*(v^2*(1-u/R x)^2 + 8/u^2 +
      v/u*((u/R x)^3 + 2*(u/R x) - 3))) :=
    mul_nonneg (mul_pos hC (Real.exp_pos _)).le
      (mul_nonneg (sub_nonneg.mpr hx) (radial_sign hv hu (heatRadius_ge u _)))
  rw [← hi] at hn
  change 0 ≤ C*(x-d)*(E x*q) - (C*1*(E x*p x)+(C*1*(E x*p x)+C*(x-d)*
    (E x*p x*p x+E x*(-v*(u^2/R x^3))))) - (k-h-1)*(C*1*E x+C*(x-d)*(E x*p x)) +
    k*(C*(x-d)*E x)
  dsimp [p,q] at hn ⊢
  linarith only [hn]

end
end MathFinLib.BlackScholes.AmericanPut.Geometry
