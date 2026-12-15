/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.StrictFloor
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Barrier

/-! # A heat dipole below the perpetual deficit on the strike half-line

The dipole `C x exp (v x - v² t - x² / (4 (1 + t)) - (3/2) log (1 + t))` solves the heat equation
with drift `-2 v` in the variables `(x, t)`. A comparison argument on the half-line `x > 0` puts it
below any continuous nonnegative supersolution that lies above it at time zero. Applied to the
conjugated deficit of the canonical put relative to the perpetual put, this gives an explicit
lower bound above the log strike, and a linear lower bound in the distance to the exercise
boundary in moving coordinates.

## Main definitions

* `dipolePhase`: the exponent of the dipole.
* `dipole`: the dipole `C x exp (dipolePhase v x t)`.
* `seed`: the amplitude `(1 - e^d) exp (-(v + 1)²)` used against the deficit.
* `hopfScale`: the amplitude of the exponential barrier placed under the dipole on a strip.

## Main results

* `dipole_heat`: the dipole solves `∂ₜ u = ∂ₓ² u - 2 v ∂ₓ u` for `t ≥ 0`.
* `dipole_comparison`: for `v, C > 0`, a continuous `U`, `C²` and solving the same equation on
  `x, t > 0`, nonnegative for `t ≥ 0` and above the dipole at `t = 0` for `x ≥ 0`, lies above
  the dipole at every `x, T > 0`.
* `seed_pos`: the seed is positive for `d < 0`.
* `deficit_above_strike`: under the perpetual-put relations between `k, h, m, d, v`, the dipole
  with amplitude `seed v d` lies below `deficit k h m d x t` for `x, t > 0`.
* `strip_dipole`: on `1 ≤ x ≤ 1 + L`, `0 < s ≤ t + L`, the exponential barrier with amplitude
  `hopfScale v L C t` and rate `1 + 2 v` lies below the dipole at every `y ≤ L`.
* `moving_dipole`: under the same relations, for `t > 0` and `d` below the canonical log boundary
  `b`, the deficit at `(b + y, t + 1 - b)` with `y = b - d` is at least
  `hopfScale v (1 - d) (seed v d) t * (1 + 2 v) * y`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

heat equation, dipole solution, comparison principle, perpetual put, exercise boundary,
MSC 35K10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Geometry
open Filter Set Stopping Boundary Hyper
open scoped Topology
noncomputable section

/-- The exponent `v x - v² t - x² / (4 (1 + t)) - (3/2) log (1 + t)` of the heat dipole. -/
def dipolePhase (v x t : ℝ) : ℝ :=
  v*x - v^2*t - x^2/(4*(1+t)) - 3/2*Real.log (1+t)

/-- The heat dipole `C x exp (dipolePhase v x t)`. -/
def dipole (v C x t : ℝ) := C*x * Real.exp (dipolePhase v x t)

private theorem phase_x (v x t : ℝ) :
    HasDerivAt (fun y => dipolePhase v y t) (v - 2*x/(4*(1+t))) x := by
  unfold dipolePhase
  convert! ((((hasDerivAt_id' x).const_mul v).sub_const (v^2*t)).fun_sub
    (((hasDerivAt_id' x).pow 2).div_const (4*(1+t)))).sub_const (3/2*Real.log (1+t)) using 1
  simp

private theorem phase_t (v x t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (dipolePhase v x)
      (-(v^2)+ x^2/(4*(1+t)^2) - 3/2/(1+t)) t := by
  have hp : 0 < 1+t := by linarith
  have h := (hasDerivAt_id' t).const_add 1
  unfold dipolePhase
  convert! ((((hasDerivAt_id' t).const_mul (v^2)).const_sub (v*x)).fun_sub
    ((hasDerivAt_const t (x^2)).fun_div (h.const_mul 4) (by positivity))).fun_sub
    ((h.log hp.ne').const_mul (3/2)) using 1
  field_simp
  ring

theorem dipole_heat (v C x t : ℝ) (ht : 0 ≤ t) :
    deriv (dipole v C x) t = deriv (deriv (fun y => dipole v C y t)) x +
      (-2*v) * deriv (fun y => dipole v C y t) x := by
  have hp : 0 < 1+t := by linarith
  have h (y : ℝ) := (phase_x v y t).exp
  have hx (y : ℝ) := ((hasDerivAt_id' y).const_mul C).fun_mul (h y)
  have hxx := ((h x).const_mul (C*1)).fun_add (((hasDerivAt_id' x).const_mul C).fun_mul
    ((h x).fun_mul ((((hasDerivAt_id' x).const_mul 2).div_const (4*(1+t))).const_sub v)))
  have hx' : deriv (fun y => dipole v C y t) = fun y =>
      C*1*Real.exp (dipolePhase v y t) +
        C*y*(Real.exp (dipolePhase v y t)*(v-2*y/(4*(1+t)))) :=
    funext fun y => (hx y).deriv
  rw [hx', hxx.deriv]
  unfold dipole
  rw [((phase_t v x t ht).exp.const_mul (C*x)).deriv]
  field_simp
  ring

/-- Propagate a Gaussian lower comparison in the region above strike.
The right edge is sent to infinity by subtracting a small linear function. -/
theorem dipole_comparison {U : ℝ → ℝ → ℝ} {v C : ℝ}
    (hv : 0 < v) (hC : 0 < C)
    (hc : Continuous (fun z : ℝ × ℝ => U z.1 z.2))
    (hs : ∀ x t, 0 < x → 0 < t →
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ => U z.1 z.2) (x,t))
    (hp : ∀ x t, 0 < x → 0 < t →
      deriv (U x) t = deriv (deriv (fun y => U y t)) x + (-2*v) * deriv (fun y => U y t) x)
    (hn : ∀ x t, 0 ≤ t → 0 ≤ U x t)
    (hi : ∀ x, 0 ≤ x → dipole v C x 0 ≤ U x 0)
    {x T : ℝ} (hx : 0 < x) (hT : 0 < T) : dipole v C x T ≤ U x T := by
  by_contra! hh
  let ε := (dipole v C x T - U x T) / (2*x)
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  let R := max x (max 1 (4*(1+T)*(v+C/ε)))
  have hxR : x ≤ R := le_max_left _ _
  have hR := hx.trans_le hxR
  let w := fun y s => (dipole v C y s - ε*y) - U y s
  have hcont : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2) (movingStrip (fun _ => 0) R 0 T) := by
    refine ContinuousOn.sub ?_ hc.continuousOn
    have ht : ∀ z ∈ movingStrip (fun _ => 0) R 0 T, 1 + z.2 ≠ 0 :=
      fun _ hz => (add_pos_of_pos_of_nonneg one_pos hz.1).ne'
    have ht4 : ∀ z ∈ movingStrip (fun _ => 0) R 0 T, 4*(1 + z.2) ≠ 0 :=
      fun z hz => mul_ne_zero (by norm_num) (ht z hz)
    unfold dipole dipolePhase
    fun_prop (disch := first | exact ht4 | exact ht | solve_by_elim)
  have hut (y s : ℝ) (hy : 0 < y) (ht : 0 < s) : DifferentiableAt ℝ (U y) s :=
    ((hs y s hy ht).differentiableAt (by norm_num)).comp s
      (f := fun r : ℝ => (y,r)) (by fun_prop)
  have hwt (y s : ℝ) (ht : 0 < s) (_ : s ≤ T) (hy : 0 < y) (_ : y < R) :
      DifferentiableAt ℝ (w y) s :=
    ((((phase_t v y s ht.le).exp.const_mul (C*y)).sub_const (ε*y)).differentiableAt).sub
      (hut y s hy ht)
  have hwp (y s : ℝ) (ht : 0 < s) (_ : s ≤ T) (hy : 0 < y) (_ : y < R) :
      deriv (w y) s ≤ deriv (deriv (fun z => w z s)) y + (-2*v) * deriv (fun z => w z s) y := by
    have hd : ContDiffAt ℝ 2 (fun z => dipole v C z s) y := by
      unfold dipole dipolePhase
      fun_prop
    have he' : ContDiffAt ℝ 2 (fun z => ε*z) y := by fun_prop
    have hu : ContDiffAt ℝ 2 (fun z => U z s) y :=
      (hs y s hy ht).comp y (f := fun z : ℝ => (z,s)) (by fun_prop)
    have hxx : deriv (deriv (fun z => w z s)) y =
        deriv (deriv (fun z => dipole v C z s)) y - deriv (deriv (fun z => U z s)) y := by
      have h1 := iteratedDeriv_fun_sub (n := 2) (hd.sub he') hu
      rw [iteratedDeriv_fun_sub (n := 2) hd he'] at h1
      simpa [w, iteratedDeriv_succ, deriv_const_mul_field] using h1
    have hwx : deriv (fun z => w z s) y =
        deriv (fun z => dipole v C z s) y - ε - deriv (fun z => U z s) y := by
      have hd' := (hd.differentiableAt (by norm_num)).hasDerivAt
      simpa [w] using ((hd'.fun_sub ((hasDerivAt_id' y).const_mul ε)).fun_sub
        (hu.differentiableAt (by norm_num)).hasDerivAt).deriv
    have hdt : DifferentiableAt ℝ (dipole v C y) s :=
      ((phase_t v y s ht.le).exp.const_mul (C*y)).differentiableAt
    have hww : deriv (w y) s = deriv (dipole v C y) s - deriv (U y) s :=
      ((hdt.hasDerivAt.sub_const (ε*y)).fun_sub (hut y s hy ht).hasDerivAt).deriv
    rw [hww,hxx,hwx,hp y s hy ht,dipole_heat v C y s ht.le]
    nlinarith [mul_pos hv he]
  have hright (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) : w R t ≤ 0 := by
    have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hR2 : 4*(1+T)*(v+C/ε) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hq : (v+C/ε)*R ≤ R^2/(4*(1+t)) := by
      rw [le_div_iff₀ (by positivity)]
      have hrr : 4*(1+t)*(v+C/ε) ≤ R :=
        (mul_le_mul_of_nonneg_right (by linarith) (show 0 ≤ v+C/ε by positivity)).trans hR2
      nlinarith only [mul_le_mul_of_nonneg_right hrr hR.le]
    have hr : dipolePhase v R t ≤ -(C/ε) := by
      unfold dipolePhase
      nlinarith [Real.log_nonneg (show 1 ≤ 1+t by linarith),
        mul_nonneg (sq_nonneg v) ht, mul_le_mul_of_nonneg_left hR1 (div_pos hC he).le]
    have hb : C*Real.exp (dipolePhase v R t) ≤ ε := by
      rw [← le_div_iff₀' hC]
      refine (Real.exp_le_exp.mpr hr).trans ?_
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
      have ha : C/ε ≤ Real.exp (C/ε) := by linarith [Real.add_one_le_exp (C/ε)]
      have hmul := mul_le_mul_of_nonneg_right ha (div_pos he hC).le
      simpa [hC.ne',he.ne', div_mul_div_comm, mul_comm] using hmul
    unfold w dipole
    nlinarith only [hn R t ht, mul_le_mul_of_nonneg_right hb hR.le]
  have hcomp := parabolic_maximum (u := w) (D := fun _ _ => -2*v) (b := fun _ => 0)
    continuousOn_const (fun _ _ => hR.le) hcont hwt hwp
    (fun y hy _ => by unfold w; linarith [hi y hy,mul_nonneg he.le hy])
    (fun t ht _ => by simpa [w,dipole] using hn 0 t ht) hright (x,T) ⟨hT.le,le_rfl,hx.le,hxR⟩
  change dipole v C x T - ε*x - U x T ≤ 0 at hcomp
  have hh' : ε*(2*x) = dipole v C x T - U x T := div_mul_cancel₀ _ (by positivity)
  linarith

/-- The dipole amplitude `(1 - e^d) exp (-(v + 1)²)` placed below the deficit at time zero. -/
def seed (v d : ℝ) := (1-Real.exp d)*Real.exp (-((v+1)^2))

theorem seed_pos (v : ℝ) {d : ℝ} (hd : d < 0) : 0 < seed v d :=
  mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hd)) (Real.exp_pos _)

theorem deficit_above_strike {k h m v d : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hm : 0 < m)
    (hv : 0 < v) (hd : d < 0) (he : Real.exp d = m/(1+m))
    (hb : k+(k-h-1)*m-m^2=0) (hD : k-h-1-2*m = -2*v)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    dipole v (seed v d) x t ≤ deficit k h m d x t := by
  have hreg (z s : ℝ) (hz : 0 < z) (hs : 0 < s) :
      (z,s) ∈ canonicalContinuationRegion k h := by
    rw [canonicalContinuationRegion_eq hk.le]
    have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
      (Real.toNNReal_pos.mpr hs)
    rw [Real.coe_toNNReal s hs.le] at hlt
    exact ⟨hs,hlt.trans (Real.one_lt_exp_iff.mpr hz)⟩
  refine dipole_comparison hv (seed_pos v hd) (deficit_continuous hk)
    (fun z s hz hs => deficit_smooth hk (hreg z s hz hs))
    (fun z s hz hs => by rw [← hD]; exact deficit_pde hk hb (hreg z s hz hs))
    (fun _ _ hs => deficit_nonneg hk hh hm hb hd he hs) ?_ hx ht
  intro y hy
  rw [deficit_eq, Real.toNNReal_zero, canonicalPrice_initial hk.le, putPayoff,
    max_eq_right (sub_nonpos.mpr (Real.one_le_exp_iff.mpr hy)), mul_zero,sub_zero]
  unfold dipole
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show y ≤ Real.exp y by linarith [Real.add_one_le_exp y])
      (seed_pos v hd).le) (Real.exp_pos _).le).trans
  unfold seed
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_of_le_one_right (sub_pos.mpr (Real.exp_lt_one_iff.mpr hd)).le
  rw [Real.exp_le_one_iff]
  simp only [dipolePhase, mul_zero, sub_zero, add_zero, Real.log_one]
  nlinarith [sq_nonneg (y-2*(v+1))]

/-- The amplitude of the exponential barrier that sits below a dipole of amplitude `C` on the
strip `1 ≤ x ≤ 1 + L` up to time `t + L`. -/
def hopfScale (v L C t : ℝ) : ℝ :=
  C * Real.exp (-(v^2)*(t+L) - (1+L)^2 - 3/2*Real.log (1+t+L) - (1+2*v)*L)

theorem strip_dipole {v L C t : ℝ} (hv : 0 < v) (hC : 0 < C)
    {x s y : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 1+L) (hs : 0 < s) (hs' : s ≤ t+L)
    (hy : y ≤ L) : expBarrier (hopfScale v L C t) (1+2*v) y ≤ dipole v C x s := by
  have hq : x^2/(4*(1+s)) ≤ (1+L)^2 := by
    calc
      _ ≤ x^2 := div_le_self (by positivity) (by linarith)
      _ ≤ _ := pow_le_pow_left₀ (by linarith) hx' _
  have hlog := Real.log_le_log (show 0 < 1+s by positivity) (show 1+s ≤ 1+t+L by linarith)
  unfold expBarrier hopfScale dipole
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity :
    0 ≤ C * Real.exp (-(v^2)*(t+L) - (1+L)^2 - 3/2*Real.log (1+t+L) - (1+2*v)*L))).trans
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul (le_mul_of_one_le_right hC.le hx) _ (Real.exp_pos _).le (by nlinarith)
  rw [Real.exp_le_exp]
  unfold dipolePhase
  nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg v),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 1+2*v by positivity),
    mul_pos hv (show 0 < x by linarith)]

/-- Slide a strip at speed one from the strike side to the current log boundary.
Only antitonicity is required for the boundary during the slide. -/
theorem moving_dipole {k h m v d t : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hm : 0 < m)
    (hv : 0 < v) (hd : d < 0) (he : Real.exp d = m/(1+m))
    (hb : k+(k-h-1)*m-m^2=0) (hD : k-h-1-2*m = -2*v)
    (ht : 0 < t) (hdx : d < canonicalLogBoundary k h t) :
    let b := canonicalLogBoundary k h t
    let y := b-d
    hopfScale v (1-d) (seed v d) t * (1+2*v) * y ≤ deficit k h m d (b+y) (t+1-b) := by
  intro b y
  let L := 1-d
  let T := t+1-b
  let U := deficit k h m d
  let u := movingLineTransform U 1 (t+1)
  have hB : Real.exp b = canonicalStockBoundary k h t :=
    Real.exp_log ((floor_pos hk h).trans (stock_floor_strict hk hh ht))
  have hb0 : b < 0 := by
    have hlt := canonicalStockBoundary_lt_one (k := k) (h := h) hk.le
      (Real.toNNReal_pos.mpr ht)
    rw [Real.coe_toNNReal t ht.le] at hlt
    exact Real.exp_lt_one_iff.mp (hB.trans_lt hlt)
  have hL : 0 < L := by unfold L; linarith
  have htT : t ≤ T := by unfold T; linarith
  have hTL : T ≤ t+L := by unfold T L; change d < b at hdx; linarith
  have hreg (x s : ℝ) (hx : 0 < x) (hs : t < s) (hsT : s ≤ T) :
      (x + (t+1-1*s), s) ∈ canonicalContinuationRegion k h := by
    rw [canonicalContinuationRegion_eq hk.le]
    refine ⟨ht.trans hs, (canonicalStockBoundary_antitone hk.le hs.le).trans_lt ?_⟩
    rw [← hB,Real.exp_lt_exp]
    unfold T at hsT
    linarith
  have hu : Continuous (fun z : ℝ × ℝ => u z.1 z.2) :=
    (deficit_continuous (m := m) (d := d) (h := h) hk).comp
      (show Continuous (fun z : ℝ × ℝ => (z.1 + (t+1-1*z.2),z.2)) by fun_prop)
  have hus (x s : ℝ) (hx : 0 < x) (hs : t < s) (hsT : s ≤ T) :=
    deficit_smooth (m := m) (d := d) hk (hreg x s hx hs hsT)
  have hux : ∀ x s, 0 < x → x < L → t < s → s ≤ T →
      ContDiffAt ℝ 2 (fun z => u z s) x := by
    intro x s hx _ hs hsT
    exact (hus x s hx hs hsT).comp x (f := fun z : ℝ => (z+(t+1-1*s),s)) (by fun_prop)
  have hut : ∀ x s, 0 < x → x < L → t < s → s ≤ T → DifferentiableAt ℝ (u x) s := by
    intro x s hx _ hs hsT
    exact (movingLineTransform_hasDeriv_t (V := U) (c := 1) (d := t+1)
      (y := x) ((hus x s hx hs hsT).differentiableAt (by simp))).differentiableAt
  have heq : ∀ x s, 0 < x → x < L → t < s → s ≤ T →
      deriv (deriv (fun z => u z s)) x + ((k-h-1-2*m)-1)*deriv (fun z => u z s) x ≤
        deriv (u x) s := by
    intro x s hx _ hs hsT
    exact (movingLineTransform_equation (V := U) (D := fun _ _ => k-h-1-2*m)
      (c := 1) (d := t+1) (y := x) ((hus x s hx hs hsT).differentiableAt (by simp))
      (deficit_pde hk hb (hreg x s hx hs hsT))).ge
  have edge (x s : ℝ) (hxs : 1 ≤ x+(t+1-1*s)) (hxe : x ≤ L) (hs : t ≤ s) (hsT : s ≤ T) :
      expBarrier (hopfScale v L (seed v d) t) (1+2*v) x ≤ u x s :=
    (strip_dipole hv (seed_pos v hd) hxs (by linarith) (ht.trans_le hs)
      (hsT.trans hTL) hxe).trans (deficit_above_strike hk hh hm hv hd he hb hD
        (zero_lt_one.trans_le hxs) (ht.trans_le hs))
  have h := terminal_linear_lower_of_barrier (u := u) (D := fun _ _ => k-h-1-2*m-1)
    (η := hopfScale v L (seed v d) t) (lam := 1+2*v) hL htT
    (mul_pos (seed_pos v hd) (Real.exp_pos _)) (by positivity) hu.continuousOn hux hut heq
    (fun _ _ _ _ _ _ => by linarith) (fun x hx hxl => edge x t (by linarith) hxl le_rfl htT)
    (fun s hs _ => deficit_nonneg hk hh hm hb hd he (ht.le.trans hs))
    (fun s hs hsT => edge L s (by unfold L at *; linarith) le_rfl hs hsT)
    y (show y ∈ Icc 0 L by unfold y L; change d < b at hdx; constructor <;> linarith)
  simpa only [u, movingLineTransform, one_mul, show t+1-T = b by unfold T; ring,
    add_comm y b] using h

end
end MathFin.BlackScholes.AmericanPut.Geometry
