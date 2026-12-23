/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.StochVol.SABR.UpperBound

/-!
# A subsolution for absorbed SABR in a moving tube

Let `s` be the ratio, `N` the squared radius and `x = q (s - c(t))` the position in the moving tube
of `FibreRate`. The function

`u = (1 - x²)² (G₀ - G₊ - G₋)`, `G₀ = e^{A₀(t)} N ^ (l / 2)`, `G_± = e^{A_±(t)} N ^ ((l ± 1) / 2)`,

is a subsolution where `|x| ≤ 1` and `G₊ + G₋ ≤ G₀`. The bump keeps the ratio in the tube, where the
rate of the moment is almost maximal, and `G₀ - G₊ - G₋` keeps the radius in a window that moves at
the speed of the slope of the rate. The two rates are compared at the same ratio, so the window does
not widen with the oscillation of the rate over the tube.

The part of the tube where `G₊ + G₋ < G₀` has compact closure in the set where the forward is
positive, on every bounded interval of time. There `u` is positive, and it vanishes on the rest of
the boundary; outside the tube it is not used. Dynkin's formula up to the exit from this set bounds
the tail from below, at every order `l` for which the tube is valid.

## Main definitions

* `Tube`: the model parameters, the order `l`, the inverse width `q` and the final centre `sb`.
* `Tube.Valid`: the relations between the parameters under which `u` is a subsolution.
* `Tube.sub`: the function `u`.
* `Tube.support`: the part of the tube where `G₊ + G₋ < G₀`, for times in `(-1, T + 1)`.

## Main results

* `Tube.Valid.sub_drift_nonneg`: `u` is a subsolution.
* `Tube.Valid.sub_start`: `u = 1 / 2` at the start.
* `Tube.Valid.exists_isCompact`: this set is in a compact set on which the forward is positive.
* `Tube.Valid.half_le`: the lower bound of order `l` for the tail.

## References

* [Z. Cao and S. Huang, *The Right Wing of the SABR Smile with an Absorbing
  Boundary*][CaoHuang2026], Section 8.1

## Tags

SABR model, subsolution, tail asymptotics, MSC 60J60, MSC 35K10
-/

@[expose] public section

noncomputable section
namespace MathFinLib.SABR

open MeasureTheory Filter Topology
open MathFinLib.FilteredIto.CommonIto MathFinLib.FilteredIto.CommonNoise
open scoped NNReal

variable {β ρ ν α l : ℝ} {x : Fin 3 → ℝ}

/-- The exponential in time of a function with derivative `A'`, times a power of the radius: its
rate is `A' + ν² fibreRate`, and its noise is a multiple of the noise of the radius. -/
theorem hasIto_timeRadius (hβ1 : β < 1) (hρ : ρ ^ 2 < 1) (hν : 0 < ν) (hα : 0 < α)
    (hx : 0 < x 0) {A A' : ℝ → ℝ} {A'' : ℝ} (hA : ContDiffAt ℝ 2 A (x 2))
    (h1 : ∀ t, HasDerivAt A (A' t) t) (h2 : HasDerivAt A' A'' (x 2)) (l : ℝ) :
    HasIto (sabrDrift x) (sabrNoise β ρ ν α x)
      (fun y ↦ Real.exp (A (y 2)) * radiusSq β ρ ν α y ^ (l / 2)) x
      ((A' (x 2) + ν ^ 2 * fibreRate (-ρ) (singularDrift β) l (ratio β ν α x))
        * (Real.exp (A (x 2)) * radiusSq β ρ ν α x ^ (l / 2)))
      (fun m ↦ Real.exp (A (x 2)) * (l / 2 * (radiusSq β ρ ν α x ^ (l / 2) / radiusSq β ρ ν α x))
        * ![2 * (1 - ρ ^ 2) * volOf α ν x ^ 2 / ν,
          2 * orthogonalWeight ρ * volOf α ν x * (lamperti β x - ρ * volOf α ν x / ν)] m) := by
  refine ((hasIto_time (β := β) (ρ := ρ) (ν := ν) (α := α) (x := x)
    (ψ := fun t ↦ Real.exp (A t)) (ψ' := fun t ↦ Real.exp (A t) * A' t) hA.exp
    (Eventually.of_forall fun t ↦ (h1 t).exp) ((h1 _).exp.mul h2)).mul
    (hasIto_radius hβ1 hρ hν hα hx l)).congr ?_ fun m ↦ ?_
  · simp only [zero_mul, Finset.sum_const_zero, add_zero]
    ring
  · simp only [mul_zero, add_zero]
    ring

/-- The linear and exponentially saturating exponents in time of the subsolution. -/
def growth (a c d q t : ℝ) : ℝ := a + c * t + d * ((1 - Real.exp (-q * t)) / q)

private lemma hasDerivAt_growth {q : ℝ} (hq : q ≠ 0) (a c d t : ℝ) :
    HasDerivAt (growth a c d q) (c + d * Real.exp (-q * t)) t := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (-q * t)) (Real.exp (-q * t) * -q) t := by
    simpa using ((hasDerivAt_id t).const_mul (-q)).exp
  refine ((((hasDerivAt_id t).const_mul c).const_add a).add
    (((h1.const_sub 1).div_const q).const_mul d)).congr_deriv ?_
  field_simp

private lemma contDiff_growth (a c d q : ℝ) : ContDiff ℝ 2 (growth a c d q) := by
  unfold growth
  fun_prop

/-- The model parameters, the order `l` of the moment, the inverse width `q` of the tube, and its
final centre `sb`. -/
structure Tube where
  /-- The exponent of the forward. -/
  β : ℝ
  /-- The correlation. -/
  ρ : ℝ
  /-- The volatility of volatility. -/
  ν : ℝ
  /-- The initial volatility. -/
  α : ℝ
  /-- The initial forward. -/
  f₀ : ℝ
  /-- The order of the moment of the radius. -/
  l : ℝ
  /-- The inverse of the width of the tube. -/
  q : ℝ
  /-- The final centre of the tube. -/
  sb : ℝ

namespace Tube

variable (D : Tube)

/-- The state `(f₀, 0, 0)` at time `0`. -/
def start : Fin 3 → ℝ := ![D.f₀, 0, 0]

/-- The ratio at time `0`. -/
def s₀ : ℝ := ratio D.β D.ν D.α D.start

/-- The logarithm of the radius at time `0`. -/
def n₀ : ℝ := Real.log (radiusSq D.β D.ρ D.ν D.α D.start) / 2

/-- The term `g₀ = |ρ| (1 - ρ²) l s̄` of order `√l`. -/
def g₀ : ℝ := -D.ρ * (1 - (-D.ρ) ^ 2) * D.l * D.sb

/-- The constant of `InTube.fibreRate_ge`. -/
def K₁ : ℝ := 5 * singularDrift D.β + 1 + D.s₀ + D.s₀ ^ 2

/-- The constant of `InTube.abs_slope_sub_le`. -/
def K₂ : ℝ := InTube.slopeConst (-D.ρ) (singularDrift D.β) D.s₀

/-- The cost `K₃ q²` of the bump. -/
def R : ℝ := InTube.tubeConst (singularDrift D.β) D.s₀ D.ν * D.q ^ 2

/-- The speed of the logarithm of the radius, over `ν²`. -/
def slope : ℝ := (1 - (-D.ρ) ^ 2) * D.l - 3 * D.g₀

/-- The rate of the exponent `A₀`. -/
def c₀ : ℝ := D.R - D.ν ^ 2 * ((1 - (-D.ρ) ^ 2) * D.l ^ 2 / 2 - 2 * (D.l * D.g₀))
  + D.ν ^ 2 * D.K₁ * (D.l + D.l ^ 2 / D.q)

/-- The exponent of the main term. -/
def A₀ : ℝ → ℝ := growth (-(D.l * D.n₀)) D.c₀ (D.ν ^ 2 * D.K₁ * D.l ^ 2) D.q

/-- The exponents of the terms of order `l + m` for `m = ± 1`. -/
def A (m : ℝ) : ℝ → ℝ :=
  growth (-Real.log 4 - (D.l + m) * D.n₀)
    (D.c₀ - m * (D.ν ^ 2 * D.slope) - D.ν ^ 2 * D.K₂ * (1 + D.l / D.q))
    (D.ν ^ 2 * D.K₁ * D.l ^ 2 - D.ν ^ 2 * D.K₂ * D.l) D.q

/-- The centre of the tube. -/
def center (t : ℝ) : ℝ := D.sb + (D.s₀ - D.sb) * Real.exp (-D.q * t)

/-- The position in the tube; the tube is `|pos| < 1`. -/
def pos (x : Fin 3 → ℝ) : ℝ := D.q * (ratio D.β D.ν D.α x - D.center (x 2))

/-- The bump that keeps the ratio in the tube. -/
def bump (x : Fin 3 → ℝ) : ℝ := (1 - D.pos x ^ 2) ^ 2

/-- The main term `G₀`. -/
def G₀ (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (D.A₀ (x 2)) * radiusSq D.β D.ρ D.ν D.α x ^ (D.l / 2)

/-- The terms `G₊` and `G₋`, for `m = 1` and `m = -1`. -/
def G (m : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.exp (D.A m (x 2)) * radiusSq D.β D.ρ D.ν D.α x ^ ((D.l + m) / 2)

/-- The subsolution `u = (1 - x²)² (G₀ - G₊ - G₋)`. -/
def sub (x : Fin 3 → ℝ) : ℝ := D.bump x * (D.G₀ x - D.G 1 x - D.G (-1) x)

/-- The conditions on the parameters. -/
structure Valid (D : Tube) : Prop where
  β_pos : 0 < D.β
  β_lt : D.β < 1
  ρ_gt : -1 < D.ρ
  ρ_nonpos : D.ρ ≤ 0
  ν_pos : 0 < D.ν
  α_pos : 0 < D.α
  f₀_pos : 0 < D.f₀
  param : TubeParam (-D.ρ) (singularDrift D.β) D.s₀ D.l D.q D.sb

namespace Valid

variable {D}

theorem ρ_sq (hD : D.Valid) : D.ρ ^ 2 < 1 := by nlinarith [hD.ρ_gt, hD.ρ_nonpos]

theorem N_pos (hD : D.Valid) (x : Fin 3 → ℝ) : 0 < radiusSq D.β D.ρ D.ν D.α x :=
  radiusSq_pos hD.ρ_sq hD.ν_pos hD.α_pos x

theorem inTube (hD : D.Valid) (ht : 0 ≤ x 2) (hw : |D.pos x| ≤ 1) :
    InTube D.s₀ D.q D.sb (Real.exp (-D.q * x 2)) (ratio D.β D.ν D.α x) where
  nonneg := (Real.exp_pos _).le
  le_one := Real.exp_le_one_iff.2 (by nlinarith [hD.param.q_pos])
  mem := by
    have hq := hD.param.q_pos
    rw [pos, abs_mul, abs_of_pos hq, center] at hw
    rwa [le_div_iff₀' hq]

/-- Drift and noise of the bump. -/
theorem hasIto_bump (hD : D.Valid) (hx : 0 < x 0) :
    HasIto (sabrDrift x) (sabrNoise D.β D.ρ D.ν D.α x) D.bump x
      (-4 * D.pos x * (1 - D.pos x ^ 2) * (D.q * (D.ν ^ 2 * (ratio D.β D.ν D.α x + -D.ρ
          - singularDrift D.β / ratio D.β D.ν D.α x)
          + D.q * ((D.s₀ - D.sb) * Real.exp (-D.q * x 2))))
        + (12 * D.pos x ^ 2 - 4) / 2 * (D.q ^ 2 * (D.ν ^ 2
          * (1 + 2 * -D.ρ * ratio D.β D.ν D.α x + ratio D.β D.ν D.α x ^ 2))))
      (fun m ↦ -4 * D.pos x * (1 - D.pos x ^ 2) * D.q
        * ![D.ν * (D.ρ - ratio D.β D.ν D.α x), D.ν * orthogonalWeight D.ρ] m) := by
  have hr : orthogonalWeight D.ρ ^ 2 = 1 - D.ρ ^ 2 := Real.sq_sqrt (by linarith [hD.ρ_sq])
  have hc (t : ℝ) : HasDerivAt (fun t ↦ -D.center t)
      (D.q * (D.s₀ - D.sb) * Real.exp (-D.q * t)) t := by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-D.q * t)) (Real.exp (-D.q * t) * -D.q) t := by
      simpa using ((hasDerivAt_id t).const_mul (-D.q)).exp
    exact ((h1.const_mul (D.s₀ - D.sb)).const_add D.sb).neg.congr_deriv (by ring)
  have hc2 : HasDerivAt (fun t ↦ D.q * (D.s₀ - D.sb) * Real.exp (-D.q * t))
      (D.q * (D.s₀ - D.sb) * (Real.exp (-D.q * x 2) * -D.q)) (x 2) := by
    refine HasDerivAt.const_mul _ ?_
    simpa using ((hasDerivAt_id (x 2)).const_mul (-D.q)).exp
  have hcC : ContDiffAt ℝ 2 (fun t ↦ -D.center t) (x 2) := by unfold center; fun_prop
  have hw := ((hasIto_ratio hD.β_lt hD.ρ_sq.le hD.ν_pos hD.α_pos hx).add
    (hasIto_time (β := D.β) (ρ := D.ρ) (ν := D.ν) (α := D.α) (x := x) hcC
      (Eventually.of_forall hc) hc2)).const_mul D.q
  have hψ1 (w : ℝ) : HasDerivAt (fun w : ℝ ↦ (1 - w ^ 2) ^ 2) (-4 * w * (1 - w ^ 2)) w := by
    refine (((hasDerivAt_pow 2 w).const_sub 1).pow 2).congr_deriv ?_
    norm_num
    ring
  have hψ2 (w : ℝ) : HasDerivAt (fun w : ℝ ↦ -4 * w * (1 - w ^ 2)) (12 * w ^ 2 - 4) w := by
    refine (((hasDerivAt_id w).const_mul (-4)).mul
      ((hasDerivAt_pow 2 w).const_sub 1)).congr_deriv ?_
    norm_num
    ring
  have hφ := hw.comp (ψ := fun w ↦ (1 - w ^ 2) ^ 2) (ψ' := fun w ↦ -4 * w * (1 - w ^ 2))
    (by fun_prop) (Eventually.of_forall hψ1) (hψ2 _)
  refine hφ.congr ?_ fun m ↦ ?_
  · simp only [← sub_eq_add_neg, add_zero, Fin.sum_univ_two, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_pow, hr, pos]
    ring
  · simp only [← sub_eq_add_neg, add_zero, pos]
    ring

theorem hasIto_G₀ (hD : D.Valid) (hx : 0 < x 0) : ∃ c, HasIto (sabrDrift x)
    (sabrNoise D.β D.ρ D.ν D.α x) D.G₀ x
    ((D.c₀ + D.ν ^ 2 * D.K₁ * D.l ^ 2 * Real.exp (-D.q * x 2) + D.ν ^ 2
      * fibreRate (-D.ρ) (singularDrift D.β) D.l (ratio D.β D.ν D.α x)) * D.G₀ x)
    (fun m ↦ c * ![2 * (1 - D.ρ ^ 2) * volOf D.α D.ν x ^ 2 / D.ν, 2 * orthogonalWeight D.ρ
      * volOf D.α D.ν x * (lamperti D.β x - D.ρ * volOf D.α D.ν x / D.ν)] m) :=
  ⟨_, hasIto_timeRadius hD.β_lt hD.ρ_sq hD.ν_pos hD.α_pos hx (contDiff_growth _ _ _ _).contDiffAt
    (hasDerivAt_growth hD.param.q_pos.ne' _ _ _)
    (((hasDerivAt_const_mul (-D.q)).exp.const_mul _).const_add _) D.l⟩

theorem hasIto_G (hD : D.Valid) (hx : 0 < x 0) (m : ℝ) : ∃ c, HasIto (sabrDrift x)
    (sabrNoise D.β D.ρ D.ν D.α x) (D.G m) x
    ((D.c₀ - m * (D.ν ^ 2 * D.slope) - D.ν ^ 2 * D.K₂ * (1 + D.l / D.q)
      + (D.ν ^ 2 * D.K₁ * D.l ^ 2 - D.ν ^ 2 * D.K₂ * D.l) * Real.exp (-D.q * x 2) + D.ν ^ 2
      * fibreRate (-D.ρ) (singularDrift D.β) (D.l + m) (ratio D.β D.ν D.α x)) * D.G m x)
    (fun j ↦ c * ![2 * (1 - D.ρ ^ 2) * volOf D.α D.ν x ^ 2 / D.ν, 2 * orthogonalWeight D.ρ
      * volOf D.α D.ν x * (lamperti D.β x - D.ρ * volOf D.α D.ν x / D.ν)] j) :=
  ⟨_, hasIto_timeRadius hD.β_lt hD.ρ_sq hD.ν_pos hD.α_pos hx (contDiff_growth _ _ _ _).contDiffAt
    (hasDerivAt_growth hD.param.q_pos.ne' _ _ _)
    (((hasDerivAt_const_mul (-D.q)).exp.const_mul _).const_add _) (D.l + m)⟩

/-- The rate of the main term is at least the cost of the bump. -/
theorem R_le (hD : D.Valid) (ht : 0 ≤ x 2) (hw : |D.pos x| ≤ 1) :
    D.R ≤ D.c₀ + D.ν ^ 2 * D.K₁ * D.l ^ 2 * Real.exp (-D.q * x 2) + D.ν ^ 2
      * fibreRate (-D.ρ) (singularDrift D.β) D.l (ratio D.β D.ν D.α x) := by
  have h1 := mul_le_mul_of_nonneg_left ((hD.inTube ht hw).fibreRate_ge hD.param) (sq_nonneg D.ν)
  have e : -D.ρ * (1 - (-D.ρ) ^ 2) * D.l * D.sb = D.g₀ := rfl
  have e' : 5 * singularDrift D.β + 1 + D.s₀ + D.s₀ ^ 2 = D.K₁ := rfl
  rw [e, e'] at h1
  rw [c₀]
  linarith

/-- The rates of the terms of order `l ± 1` are at most the rate of the main term. -/
theorem rate_le (hD : D.Valid) (ht : 0 ≤ x 2) (hw : |D.pos x| ≤ 1) {m : ℝ} (hm : |m| = 1) :
    D.c₀ - m * (D.ν ^ 2 * D.slope) - D.ν ^ 2 * D.K₂ * (1 + D.l / D.q)
      + (D.ν ^ 2 * D.K₁ * D.l ^ 2 - D.ν ^ 2 * D.K₂ * D.l) * Real.exp (-D.q * x 2) + D.ν ^ 2
      * fibreRate (-D.ρ) (singularDrift D.β) (D.l + m) (ratio D.β D.ν D.α x)
    ≤ D.c₀ + D.ν ^ 2 * D.K₁ * D.l ^ 2 * Real.exp (-D.q * x 2) + D.ν ^ 2
      * fibreRate (-D.ρ) (singularDrift D.β) D.l (ratio D.β D.ν D.α x) := by
  have hI := hD.inTube ht hw
  set s := ratio D.β D.ν D.α x
  set p := -D.ρ
  set b := singularDrift D.β
  have hb : 0 < b := hD.param.hb
  have hs : 0 < s := hI.pos hD.param
  have hQ : 0 < 1 + 2 * p * s + s ^ 2 := by have := hD.param.hp; positivity
  have hκ : |m * (1 - p ^ 2) / 2 - b| ≤ 1 + b := by
    have hr := hD.param.r_pos
    have hr1 : 1 - p ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
    have h1 : |m * (1 - p ^ 2) / 2| ≤ 1 := by
      rw [abs_div, abs_mul, hm, abs_of_pos hr, abs_two]
      linarith
    have h2 := abs_le.1 h1
    rw [abs_le]
    constructor <;> linarith
  have h1 := hI.abs_slope_sub_le hD.param hκ
  -- the difference of the two rates at the same ratio
  have h2 : fibreRate p b (D.l + m) s - fibreRate p b D.l s
      = m * (((1 - p ^ 2) * D.l + (m * (1 - p ^ 2) / 2 - b) - b * p / s)
        / (1 + 2 * p * s + s ^ 2)) := by
    rw [fibreRate, fibreRate, ← sub_div, mul_div_assoc']
    congr 1
    field_simp
    ring
  set q' := ((1 - p ^ 2) * D.l + (m * (1 - p ^ 2) / 2 - b) - b * p / s) / (1 + 2 * p * s + s ^ 2)
  have h3 : m * (q' - D.slope) ≤ D.K₂ * (1 + D.l / D.q + D.l * Real.exp (-D.q * x 2)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hm, one_mul]
    exact h1
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg D.ν)
  have h5 : fibreRate p b (D.l + m) s = fibreRate p b D.l s + m * q' := by linarith
  rw [h5]
  linarith

theorem G₀_pos (hD : D.Valid) (x : Fin 3 → ℝ) : 0 < D.G₀ x :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hD.N_pos x) _)

theorem G_pos (hD : D.Valid) (m : ℝ) (x : Fin 3 → ℝ) : 0 < D.G m x :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hD.N_pos x) _)

/-- **The function `u` is a subsolution** in the tube, where `G₊ + G₋ ≤ G₀`. -/
theorem sub_drift_nonneg (hD : D.Valid) (hx : 0 < x 0) (ht : 0 ≤ x 2) (hw : |D.pos x| ≤ 1)
    (hG : 0 ≤ D.G₀ x - D.G 1 x - D.G (-1) x) :
    0 ≤ generator (sabrDrift x) (fun i k ↦ ∑ m, sabrNoise D.β D.ρ D.ν D.α x i m
      * sabrNoise D.β D.ρ D.ν D.α x k m) D.sub x := by
  obtain ⟨a, h0⟩ := hD.hasIto_G₀ hx
  obtain ⟨a₁, h1⟩ := hD.hasIto_G hx 1
  obtain ⟨a₂, h2⟩ := hD.hasIto_G hx (-1)
  have hφ := hD.hasIto_bump hx
  have hu := hφ.mul ((h0.add (h1.const_mul (-1))).add (h2.const_mul (-1)))
  have e : D.sub = fun y ↦ D.bump y * (D.G₀ y + -1 * D.G 1 y + -1 * D.G (-1) y) := by
    funext y
    rw [sub]
    ring
  rw [e, hu.drift]
  have horth : ∑ m, (-4 * D.pos x * (1 - D.pos x ^ 2) * D.q
        * ![D.ν * (D.ρ - ratio D.β D.ν D.α x), D.ν * orthogonalWeight D.ρ] m)
      * (a * ![2 * (1 - D.ρ ^ 2) * volOf D.α D.ν x ^ 2 / D.ν, 2 * orthogonalWeight D.ρ
          * volOf D.α D.ν x * (lamperti D.β x - D.ρ * volOf D.α D.ν x / D.ν)] m
        + -1 * (a₁ * ![2 * (1 - D.ρ ^ 2) * volOf D.α D.ν x ^ 2 / D.ν, 2 * orthogonalWeight D.ρ
          * volOf D.α D.ν x * (lamperti D.β x - D.ρ * volOf D.α D.ν x / D.ν)] m)
        + -1 * (a₂ * ![2 * (1 - D.ρ ^ 2) * volOf D.α D.ν x ^ 2 / D.ν, 2 * orthogonalWeight D.ρ
          * volOf D.α D.ν x * (lamperti D.β x - D.ρ * volOf D.α D.ν x / D.ν)] m)) = 0 := by
    rw [← noise_orthogonal (β := D.β) (x := x) hD.ρ_sq.le hD.ν_pos hD.α_pos
      (-4 * D.pos x * (1 - D.pos x ^ 2) * D.q * (a - a₁ - a₂))]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [horth, add_zero]
  have hb := (hD.inTube ht hw).bump_drift_nonneg hD.param hD.ν_pos
    (x := D.pos x) ((sq_le_one_iff_abs_le_one _).2 hw)
  have hR := hD.R_le ht hw
  have hr1 := hD.rate_le ht hw (m := 1) abs_one
  have hr2 := hD.rate_le ht hw (m := -1) (by simp)
  have hφ0 : 0 ≤ D.bump x := sq_nonneg _
  have hφe : (1 - D.pos x ^ 2) ^ 2 = D.bump x := rfl
  have hRe : InTube.tubeConst (singularDrift D.β) D.s₀ D.ν * D.q ^ 2 = D.R := rfl
  rw [hφe, hRe] at hb
  have g1 := (hD.G_pos 1 x).le
  have g2 := (hD.G_pos (-1) x).le
  revert hb hR hr1 hr2
  generalize D.c₀ + D.ν ^ 2 * D.K₁ * D.l ^ 2 * Real.exp (-D.q * x 2) + D.ν ^ 2
      * fibreRate (-D.ρ) (singularDrift D.β) D.l (ratio D.β D.ν D.α x) = r₀
  generalize D.c₀ - 1 * (D.ν ^ 2 * D.slope) - D.ν ^ 2 * D.K₂ * (1 + D.l / D.q)
      + (D.ν ^ 2 * D.K₁ * D.l ^ 2 - D.ν ^ 2 * D.K₂ * D.l) * Real.exp (-D.q * x 2) + D.ν ^ 2
      * fibreRate (-D.ρ) (singularDrift D.β) (D.l + 1) (ratio D.β D.ν D.α x) = r₁
  generalize D.c₀ - -1 * (D.ν ^ 2 * D.slope) - D.ν ^ 2 * D.K₂ * (1 + D.l / D.q)
      + (D.ν ^ 2 * D.K₁ * D.l ^ 2 - D.ν ^ 2 * D.K₂ * D.l) * Real.exp (-D.q * x 2) + D.ν ^ 2
      * fibreRate (-D.ρ) (singularDrift D.β) (D.l + -1) (ratio D.β D.ν D.α x) = r₂
  generalize -4 * D.pos x * (1 - D.pos x ^ 2) * (D.q * (D.ν ^ 2 * (ratio D.β D.ν D.α x + -D.ρ
          - singularDrift D.β / ratio D.β D.ν D.α x)
          + D.q * ((D.s₀ - D.sb) * Real.exp (-D.q * x 2))))
        + (12 * D.pos x ^ 2 - 4) / 2 * (D.q ^ 2 * (D.ν ^ 2
          * (1 + 2 * -D.ρ * ratio D.β D.ν D.α x + ratio D.β D.ν D.α x ^ 2))) = d
  intro hb hR hr1 hr2
  have t1 := mul_nonneg hG hb
  have t2 := mul_nonneg (mul_nonneg hφ0 hG) (sub_nonneg.2 hR)
  have t3 := mul_nonneg (mul_nonneg hφ0 g1) (sub_nonneg.2 hr1)
  have t4 := mul_nonneg (mul_nonneg hφ0 g2) (sub_nonneg.2 hr2)
  linarith only [t1, t2, t3, t4]

theorem contDiffAt_sub (hD : D.Valid) (hx : 0 < x 0) : ContDiffAt ℝ 2 D.sub x := by
  obtain ⟨a, h0⟩ := hD.hasIto_G₀ hx
  obtain ⟨a₁, h1⟩ := hD.hasIto_G hx 1
  obtain ⟨a₂, h2⟩ := hD.hasIto_G hx (-1)
  exact (hD.hasIto_bump hx).contDiffAt.mul
    ((h0.contDiffAt.sub h1.contDiffAt).sub h2.contDiffAt)

/-- At the start the ratio is at the centre of the tube. -/
theorem pos_start : D.pos D.start = 0 := by
  have h2 : D.start 2 = 0 := rfl
  rw [pos, center, h2, mul_zero, Real.exp_zero, s₀]
  ring

theorem G₀_start (hD : D.Valid) : D.G₀ D.start = 1 := by
  have h2 : D.start 2 = 0 := rfl
  rw [G₀, h2, A₀, growth, mul_zero, mul_zero, Real.exp_zero, sub_self, zero_div, mul_zero,
    Real.rpow_def_of_pos (hD.N_pos _), ← Real.exp_add, n₀]
  convert Real.exp_zero using 2
  ring

theorem G_start (hD : D.Valid) (m : ℝ) : D.G m D.start = 1 / 4 := by
  have h2 : D.start 2 = 0 := rfl
  rw [G, h2, A, growth, mul_zero, mul_zero, Real.exp_zero, sub_self, zero_div, mul_zero,
    Real.rpow_def_of_pos (hD.N_pos _), ← Real.exp_add, n₀]
  have e : (1 : ℝ) / 4 = Real.exp (-Real.log 4) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [e]
  congr 1
  ring

theorem sub_start (hD : D.Valid) : D.sub D.start = 1 / 2 := by
  rw [sub, bump, pos_start, hD.G₀_start, hD.G_start, hD.G_start]
  norm_num

end Valid

/-! ### The support and the bound for a given order -/

variable {D}

/-- The part of the tube where `G₊ + G₋ < G₀`, for times in `(-1, T + 1)`. The subsolution `u` is
positive there. -/
def support (D : Tube) (T : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ |D.pos x| < 1 ∧ D.G 1 x + D.G (-1) x < D.G₀ x ∧ -1 < x 2 ∧ x 2 < T + 1}

/-- The state as a function of the ratio, of the logarithm of the radius and of time. -/
def chart (D : Tube) (y : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  ![((1 - D.β) * (y.1 * (Real.exp y.2.1 / √(1 - 2 * D.ρ * y.1 + y.1 ^ 2)))) ^ (1 / (1 - D.β)),
    (Real.log (D.ν * (Real.exp y.2.1 / √(1 - 2 * D.ρ * y.1 + y.1 ^ 2)) / D.α)
      + D.ν ^ 2 * y.2.2 / 2) / D.ν, y.2.2]

namespace Valid

theorem continuous_lamperti (hD : D.Valid) : Continuous (lamperti D.β) := by
  unfold lamperti stateOfFwd
  exact ((continuous_apply 0).rpow_const fun _ ↦ Or.inr (by linarith [hD.β_lt])).div_const _

theorem continuous_ratio (hD : D.Valid) : Continuous (ratio D.β D.ν D.α) := by
  unfold ratio
  exact (continuous_const.mul hD.continuous_lamperti).mul
    ((continuous_volOf _ _).inv₀ fun y ↦ (volOf_pos hD.α_pos _ y).ne')

theorem continuous_radiusSq (hD : D.Valid) : Continuous (radiusSq D.β D.ρ D.ν D.α) := by
  have h1 := hD.continuous_lamperti
  have h2 := continuous_volOf D.α D.ν
  unfold radiusSq
  fun_prop

theorem continuous_pos (hD : D.Valid) : Continuous D.pos := by
  have h1 := hD.continuous_ratio
  unfold pos center
  fun_prop

theorem continuous_G₀ (hD : D.Valid) : Continuous D.G₀ :=
  (((contDiff_growth _ _ _ _).continuous.comp (continuous_apply 2)).rexp).mul
    (hD.continuous_radiusSq.rpow_const fun y ↦ Or.inl (hD.N_pos y).ne')

theorem continuous_G (hD : D.Valid) (m : ℝ) : Continuous (D.G m) :=
  (((contDiff_growth _ _ _ _).continuous.comp (continuous_apply 2)).rexp).mul
    (hD.continuous_radiusSq.rpow_const fun y ↦ Or.inl (hD.N_pos y).ne')

theorem isOpen_support (hD : D.Valid) (T : ℝ) : IsOpen (D.support T) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt hD.continuous_pos.abs continuous_const).inter <|
    (isOpen_lt ((hD.continuous_G 1).add (hD.continuous_G (-1))) hD.continuous_G₀).inter <|
    (isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) continuous_const)

/-- The radius is the exponential of `log N / 2`; the powers in terms of its logarithm. -/
theorem G₀_eq (hD : D.Valid) (x : Fin 3 → ℝ) :
    D.G₀ x = Real.exp (D.A₀ (x 2) + D.l * (Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2)) := by
  rw [G₀, Real.rpow_def_of_pos (hD.N_pos x), ← Real.exp_add]
  congr 1
  ring

theorem G_eq (hD : D.Valid) (m : ℝ) (x : Fin 3 → ℝ) : D.G m x
    = Real.exp (D.A m (x 2) + (D.l + m) * (Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2)) := by
  rw [G, Real.rpow_def_of_pos (hD.N_pos x), ← Real.exp_add]
  congr 1
  ring

/-- Where `G₊ + G₋ ≤ G₀`, the logarithm of the radius is in the window from `A₋ - A₀` to
`A₀ - A₊`. -/
theorem window (hD : D.Valid) (hG : D.G 1 x + D.G (-1) x ≤ D.G₀ x) :
    D.A (-1) (x 2) - D.A₀ (x 2) < Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2 ∧
      Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2 < D.A₀ (x 2) - D.A 1 (x 2) := by
  have h1 : D.G 1 x < D.G₀ x := by linarith [hD.G_pos (-1) x]
  have h2 : D.G (-1) x < D.G₀ x := by linarith [hD.G_pos 1 x]
  rw [hD.G_eq, hD.G₀_eq, Real.exp_lt_exp] at h1 h2
  constructor <;> linarith

/-- In the tube the centre is at least `s̄`, so the ratio is at least `s̄ / 2`. -/
theorem half_le_ratio (hD : D.Valid) (hw : |D.pos x| ≤ 1) : D.sb / 2 ≤ ratio D.β D.ν D.α x := by
  have P := hD.param
  have h1 := (abs_le.1 hw).1
  have h2 : 0 ≤ (D.s₀ - D.sb) * Real.exp (-D.q * x 2) :=
    mul_nonneg (sub_nonneg.2 P.le_start) (Real.exp_pos _).le
  rw [pos, center] at h1
  have h3 := P.two_le
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_lt_mul_of_pos_left hlt P.q_pos, mul_nonneg P.q_pos.le h2]

theorem continuous_chart (hD : D.Valid) : Continuous D.chart := by
  have h1 : Continuous fun y : ℝ × ℝ × ℝ ↦
      Real.exp y.2.1 / √(1 - 2 * D.ρ * y.1 + y.1 ^ 2) :=
    (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ ↦ Real.exp y.2.1).div (by fun_prop)
      fun y ↦ (Real.sqrt_pos.2 (quadratic_pos hD.ρ_sq _)).ne'
  have h2 (y : ℝ × ℝ × ℝ) : 0 < Real.exp y.2.1 / √(1 - 2 * D.ρ * y.1 + y.1 ^ 2) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (quadratic_pos hD.ρ_sq _))
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (continuous_const.mul (continuous_fst.mul h1)).rpow_const fun _ ↦
      Or.inr (one_div_nonneg.2 (by linarith [hD.β_lt]))
  · exact ((((continuous_const.mul h1).div_const _).log fun y ↦
      (div_pos (mul_pos hD.ν_pos (h2 y)) hD.α_pos).ne').add (by fun_prop)).div_const _
  · exact continuous_snd.comp continuous_snd

theorem exp_div_sqrt (hD : D.Valid) (x : Fin 3 → ℝ) :
    Real.exp (Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2)
      / √(1 - 2 * D.ρ * ratio D.β D.ν D.α x + ratio D.β D.ν D.α x ^ 2) = volOf D.α D.ν x / D.ν := by
  have hv := volOf_pos hD.α_pos D.ν x
  have hQ := quadratic_pos hD.ρ_sq (ratio D.β D.ν D.α x)
  rw [← Real.log_sqrt (hD.N_pos x).le, Real.exp_log (Real.sqrt_pos.2 (hD.N_pos x)),
    ← Real.sqrt_div (hD.N_pos x).le, radiusSq_eq hD.ν_pos hD.α_pos, mul_div_cancel_right₀ _ hQ.ne',
    Real.sqrt_sq (div_pos hv hD.ν_pos).le]

/-- The chart inverts the coordinates on `{F > 0}`. -/
theorem chart_eq (hD : D.Valid) (hx : 0 < x 0) :
    D.chart (ratio D.β D.ν D.α x, Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2, x 2) = x := by
  have hv := volOf_pos hD.α_pos D.ν x
  have hν := hD.ν_pos
  have hα := hD.α_pos
  have hb : (1 : ℝ) - D.β ≠ 0 := by linarith [hD.β_lt]
  have h0 := ratio_mul_volOf_div (β := D.β) hD.ν_pos.ne' hD.α_pos x
  funext i
  fin_cases i
  · change ((1 - D.β) * (ratio D.β D.ν D.α x * _)) ^ (1 / (1 - D.β)) = x 0
    rw [hD.exp_div_sqrt, h0, lamperti, stateOfFwd, mul_div_cancel₀ _ hb, one_div,
      Real.rpow_rpow_inv hx.le hb]
  · change (Real.log (D.ν * _ / D.α) + D.ν ^ 2 * x 2 / 2) / D.ν = x 1
    rw [hD.exp_div_sqrt, mul_div_cancel₀ _ hν.ne', volOf_eq, mul_div_cancel_left₀ _ hα.ne',
      Real.log_exp]
    field_simp
    ring
  · rfl

/-- **The support lies in a compact subset of `{F > 0}`** on which the ratio is in the closed tube
and the radius in its closed window. -/
theorem exists_isCompact (hD : D.Valid) (T : ℝ) : ∃ K, IsCompact K ∧ D.support T ⊆ K ∧
    ∀ x ∈ K, 0 < x 0 ∧ |D.pos x| ≤ 1 ∧ D.G 1 x + D.G (-1) x ≤ D.G₀ x := by
  have P := hD.param
  have hA (m : ℝ) : Continuous fun t ↦ D.A₀ t - D.A m t :=
    (contDiff_growth _ _ _ _).continuous.sub (contDiff_growth _ _ _ _).continuous
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn
    (hA 1).continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn
    (hA (-1)).continuousOn
  set S := D.sb + (D.s₀ - D.sb) * Real.exp D.q + 1 / D.q
  set B : Set (ℝ × ℝ × ℝ) := Set.Icc (D.sb / 2) S ×ˢ Set.Icc (-C₂) C₁ ×ˢ Set.Icc (-1) (T + 1)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcl : IsClosed {x : Fin 3 → ℝ | |D.pos x| ≤ 1 ∧ D.G 1 x + D.G (-1) x ≤ D.G₀ x} :=
    (isClosed_le hD.continuous_pos.abs continuous_const).inter
      (isClosed_le ((hD.continuous_G 1).add (hD.continuous_G (-1))) hD.continuous_G₀)
  refine ⟨D.chart '' B ∩ {x | |D.pos x| ≤ 1 ∧ D.G 1 x + D.G (-1) x ≤ D.G₀ x},
    (hB.image hD.continuous_chart).inter_right hcl, ?_, ?_⟩
  · rintro x ⟨hx, hw, hG, ht1, ht2⟩
    refine ⟨⟨_, ⟨⟨hD.half_le_ratio hw.le, ?_⟩, ⟨?_, ?_⟩, ht1.le, ht2.le⟩, hD.chart_eq hx⟩,
      hw.le, hG.le⟩
    · have h1 := (abs_lt.1 hw).2
      have h2 : Real.exp (-D.q * x 2) ≤ Real.exp D.q :=
        Real.exp_le_exp.2 (by nlinarith [P.q_pos])
      have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 P.le_start)
      rw [pos, ← lt_div_iff₀' P.q_pos, center] at h1
      change ratio D.β D.ν D.α x ≤ S
      linarith
    · have h1 := (hD.window hG.le).1
      have h2 := (abs_le.1 (hC₂ (x 2) ⟨ht1.le, ht2.le⟩)).2
      change -C₂ ≤ Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2
      linarith
    · have h1 := (hD.window hG.le).2
      have h2 := (abs_le.1 (hC₁ (x 2) ⟨ht1.le, ht2.le⟩)).2
      change Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2 ≤ C₁
      linarith
  · rintro x ⟨⟨y, ⟨hy, -⟩, rfl⟩, hw, hG⟩
    refine ⟨?_, hw, hG⟩
    have hy1 : 0 < y.1 := (half_pos P.hsb).trans_le hy.1
    have hQ := Real.sqrt_pos.2 (quadratic_pos hD.ρ_sq y.1)
    have hb : 0 < 1 - D.β := by linarith [hD.β_lt]
    change 0 < ((1 - D.β) * (y.1 * (Real.exp y.2.1 / √(1 - 2 * D.ρ * y.1 + y.1 ^ 2))))
      ^ (1 / (1 - D.β))
    positivity

/-- In the support the Lamperti coordinate is at least the radius times `s̄ / (2 + s̄)`. -/
theorem lamperti_ge (hD : D.Valid) (hw : |D.pos x| ≤ 1) :
    Real.exp (Real.log (radiusSq D.β D.ρ D.ν D.α x) / 2) * (D.sb / (2 + D.sb))
      ≤ lamperti D.β x := by
  have hsb := hD.param.hsb
  have hs := hD.half_le_ratio hw
  have hs0 : 0 < ratio D.β D.ν D.α x := (half_pos hsb).trans_le hs
  have hν := hD.ν_pos
  have hv := volOf_pos hD.α_pos D.ν x
  have hQ := Real.sqrt_pos.2 (quadratic_pos hD.ρ_sq (ratio D.β D.ν D.α x))
  have h1 : √(1 - 2 * D.ρ * ratio D.β D.ν D.α x + ratio D.β D.ν D.α x ^ 2)
      ≤ 1 + ratio D.β D.ν D.α x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [hD.ρ_gt]
  have h2 : D.sb / (2 + D.sb) ≤ ratio D.β D.ν D.α x / (1 + ratio D.β D.ν D.α x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h3 := (div_eq_iff hQ.ne').1 (hD.exp_div_sqrt x)
  have h0 := ratio_mul_volOf_div (β := D.β) hD.ν_pos.ne' hD.α_pos x
  rw [h3, ← h0]
  calc volOf D.α D.ν x / D.ν * √(1 - 2 * D.ρ * ratio D.β D.ν D.α x + ratio D.β D.ν D.α x ^ 2)
        * (D.sb / (2 + D.sb))
      ≤ volOf D.α D.ν x / D.ν * (1 + ratio D.β D.ν D.α x)
        * (ratio D.β D.ν D.α x / (1 + ratio D.β D.ν D.α x)) := by gcongr
    _ = _ := by field_simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {Z Z' F : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {h : IsBrownianFamily ![Z, Z'] ℱ μ} {hZc : ∀ ω, Continuous fun t ↦ Z t ω}
  {hβ : 0 ≤ D.β} {hρ : |D.ρ| ≤ 1}

/-- **The lower bound of order `l`.** If the lower edge of the window at `T` reaches `k`, then
`P(F_T > f₀ eᵏ) ≥ exp (-(A₀(T) + l (A₀(T) - A₊(T)))) / 2`. -/
theorem half_le (hD : D.Valid) (hF : IsAbsorbedSABR h hZc hβ hρ D.ν D.α D.f₀ T F)
    (hZc' : ∀ ω, Continuous fun t ↦ Z' t ω) {k : ℝ}
    (hk : Real.log (lamperti D.β D.start) + (1 - D.β) * k
      ≤ D.A (-1) T - D.A₀ T + Real.log (D.sb / (2 + D.sb))) :
    1 / 2 ≤ Real.exp (D.A₀ T + D.l * (D.A₀ T - D.A 1 T))
      * μ.real {ω | D.f₀ * Real.exp k < F T ω} := by
  obtain ⟨K, hK, hVK, hKp⟩ := hD.exists_isCompact T
  have hU : IsOpen {x : Fin 3 → ℝ | 0 < x 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hV := hD.isOpen_support T
  have hstart : D.start ∈ D.support T := by
    refine ⟨hD.f₀_pos, by simp [pos_start], ?_, ?_, ?_⟩
    · rw [hD.G₀_start, hD.G_start, hD.G_start]
      norm_num
    · change (-1 : ℝ) < 0
      norm_num
    · change (0 : ℝ) < T + 1
      positivity
  have hbump (x : Fin 3 → ℝ) (hw : |D.pos x| ≤ 1) : D.bump x ≤ 1 := by
    have h1 := (sq_le_one_iff_abs_le_one _).2 hw
    have h2 := sq_nonneg (D.pos x)
    rw [bump]
    nlinarith
  have key := (hF.isSolutionIn hZc').le_mul_measureReal
    (IsBrownianFamily.continuous_pair hZc hZc') hU hV hK hVK (fun x hx ↦ (hKp x hx).1)
    (hVK hstart) (D := {x | 0 ≤ x 2 ∧ x 2 ≤ T})
    (fun ω t ht ↦ ⟨t.2, NNReal.coe_le_coe.2 ht⟩) (g := D.sub)
    (fun x hx ↦ hD.contDiffAt_sub hx)
    (fun x hx ht ↦ hD.sub_drift_nonneg (hKp x hx).1 ht.1 (hKp x hx).2.1
      (by linarith [(hKp x hx).2.2]))
    (fun x hx ht hxV ↦ ?_) (C := Real.exp (D.A₀ T + D.l * (D.A₀ T - D.A 1 T)))
    fun ω hω ↦ ?_
  · refine (hD.sub_start.symm.le.trans key).trans (mul_le_mul_of_nonneg_left
      (measureReal_mono fun ω hω ↦ ?_) (Real.exp_pos _).le)
    -- on the event the forward is large
    obtain ⟨hx, hw, hG, -⟩ := hω T le_rfl
    set y := sabrState F Z T ω with hy
    have hyT : y 2 = T := rfl
    have h1 := (hD.window hG.le).1
    rw [hyT] at h1
    have hsb := hD.param.hsb
    have hsb' : 0 < D.sb / (2 + D.sb) := by positivity
    have hX₀ : 0 < lamperti D.β D.start := lamperti_pos hD.β_lt hD.f₀_pos
    have h2 : lamperti D.β D.start * Real.exp ((1 - D.β) * k) < lamperti D.β y := by
      refine lt_of_lt_of_le ?_ (hD.lamperti_ge hw.le)
      rw [← Real.exp_log hX₀, ← Real.exp_log hsb', ← Real.exp_add, ← Real.exp_add,
        Real.exp_lt_exp]
      linarith
    refine (stateOfFwd_lt_iff hD.β_lt (mul_pos hD.f₀_pos (Real.exp_pos _)).le
      (hF.nonneg T ω)).1 ?_
    rw [stateOfFwd_mul_exp hD.f₀_pos.le]
    exact h2
  · -- on the compact the subsolution vanishes outside the support
    obtain ⟨hx0, hw, hG⟩ := hKp x hx
    have h0 : D.pos x ^ 2 = 1 ∨ D.G₀ x - D.G 1 x - D.G (-1) x = 0 := by
      by_contra hne
      rw [not_or] at hne
      refine hxV ⟨hx0, lt_of_le_of_ne hw fun h1 ↦ hne.1 ?_, lt_of_le_of_ne hG fun h1 ↦ hne.2 ?_,
        by linarith [ht.1], by linarith [ht.2]⟩
      · rw [← sq_abs, h1, one_pow]
      · linarith
    rw [sub, bump]
    rcases h0 with h1 | h1 <;> simp [h1]
  · obtain ⟨hx, hw, hG, -⟩ := hω
    set y := sabrState F Z T ω with hy
    have hyT : y 2 = T := rfl
    have h1 := (hD.window hG.le).2
    rw [hyT] at h1
    have h2 : D.sub y ≤ D.G₀ y := by
      have h3 := hbump y hw.le
      have h4 : 0 ≤ D.G₀ y - D.G 1 y - D.G (-1) y := by linarith
      have h5 := hD.G_pos 1 y
      have h6 := hD.G_pos (-1) y
      rw [sub]
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    refine h2.trans ?_
    rw [hD.G₀_eq, hyT, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h1.le hD.param.l_pos.le]

end Valid
end Tube
end MathFinLib.SABR
