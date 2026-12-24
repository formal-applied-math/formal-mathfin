/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Layer data for the exercise wall

The abstract data in which the wall argument is phrased. A positive, strictly decreasing gap `F`
on `(0, ∞)` lies below a cap `L` and tends to `0`. The function `τ` is its inverse hitting time:
for a level `y > 0` and a time `t > 0`, `t < τ y` exactly when `y < F t`. Levels that the gap
never crosses get time zero. Each level `y` carries the weight `q y * exp (ρ τ y)`. The weight is
positive at levels the gap crosses and can have either sign elsewhere.

The predicates `Lap`, `Exterior`, `Holder` and `Lip` state the conditions used later: a Laplace
identity for the layers, the exterior heat identity, and square-root or Lipschitz moduli for the
gap on compact subintervals of `(0, ∞)`.

## Main definitions

* `ray d u`: the time density `d / (2 √π u^{3/2}) exp (-d² / (4u))` of the one-sided heat
  kernel for `u > 0`, and `0` for `u ≤ 0`.
* `Data`: the gap `F`, its inverse `τ`, the cost `q`, and constants `ρ`, `L`, `M`, with the
  hypotheses listed above and integrability of `exp (ρ τ)` on `(0, L)`.
* `Data.mass`: the layer weight `q y * exp (ρ τ y)`.
* `Data.Lap`, `Data.Exterior`, `Data.Holder`, `Data.Lip`: the Laplace identity, the exterior
  heat identity, and the square-root and Lipschitz moduli of the gap.
* `Data.regular`: the layer integrand with the singular part `ray e` subtracted.
* `Data.J`: the exterior heat identity evaluated at the wall, `M ray (L - F t) t` minus the layer
  integral.

## Main results

* `Data.time`: `τ (F t) = t` for `t > 0`.
* `Data.west`, `Data.east`: `τ y ≤ t ↔ F t ≤ y` and `τ y < t ↔ F t < y` for `y, t > 0`.
* `Data.mass_pos`: the layer weight is positive at a level with positive hitting time.
* `Data.int`: the layer weight is integrable on `(0, L)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

exercise boundary, free boundary, heat kernel, hitting time, layer representation, MSC 35R35,
MSC 35K10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Time density of the one-sided heat kernel. -/
def ray (d u : ℝ) : ℝ :=
  if 0 < u then d / (2 * Real.sqrt Real.pi * (u * Real.sqrt u)) *
    Real.exp (-(d ^ 2) / (4 * u)) else 0

theorem ray_zero {u : ℝ} (h : u ≤ 0) (d : ℝ) : ray d u = 0 := ite_eq_right (not_lt.mpr h)

theorem ray_eq {u : ℝ} (h : 0 < u) (d : ℝ) :
    ray d u = d / (2 * Real.sqrt Real.pi * (u * Real.sqrt u)) *
      Real.exp (-(d ^ 2) / (4 * u)) := ite_eq_left h

theorem ray_nonneg {d : ℝ} (hd : 0 ≤ d) (u : ℝ) : 0 ≤ ray d u := by
  rcases le_or_gt u 0 with hu|hu
  · rw [ray_zero hu]
  rw [ray_eq hu]
  positivity

@[fun_prop]
theorem ray_measurable : Measurable (fun x : ℝ × ℝ => ray x.1 x.2) := by
  unfold ray
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const

/-- A positive, strictly decreasing, continuous gap `F` on `(0, ∞)` below the cap `L` and tending
to `0`, a continuous cost `q` with `q 0 = 1` and `q (F t) > 0`, and a measurable inverse hitting
time `τ ≥ 0` with `t < τ y ↔ y < F t` for `y, t > 0`, `F (τ y) = y` when `τ y > 0`, and
`exp (ρ τ)` integrable on `(0, L)`. -/
structure Data where
  /-- The exponential rate in the layer weight. -/
  ρ : ℝ
  /-- The cap: the gap stays below `L`. -/
  L : ℝ
  /-- The coefficient of the source term at the cap. -/
  M : ℝ
  /-- The gap, a function of time. -/
  F : ℝ → ℝ
  /-- The cost factor in the layer weight, a function of the level. -/
  q : ℝ → ℝ
  /-- The inverse hitting time, a function of the level. -/
  τ : ℝ → ℝ
  ρpos : 0 < ρ
  Lpos : 0 < L
  Mpos : 0 < M
  pos : ∀ {t : ℝ}, 0 < t → 0 < F t
  lt : ∀ {t : ℝ}, 0 < t → F t < L
  anti : StrictAntiOn F (Ioi 0)
  cont : ∀ {t : ℝ}, 0 < t → ContinuousAt F t
  vanish : Tendsto F atTop (𝓝 0)
  qc : Continuous q
  q0 : q 0 = 1
  qp : ∀ {t : ℝ}, 0 < t → 0 < q (F t)
  meas : Measurable τ
  nonneg : ∀ y, 0 ≤ τ y
  before : ∀ {y t : ℝ}, 0 < y → 0 < t → (t < τ y ↔ y < F t)
  hit : ∀ {y : ℝ}, 0 < y → 0 < τ y → F (τ y) = y
  moment : IntegrableOn (fun y => Real.exp (ρ * τ y)) (Ioo 0 L)

namespace Data

/-- The layer weight `q y * exp (ρ τ y)` at level `y`. -/
def mass (D : Data) (y : ℝ) := D.q y * Real.exp (D.ρ * D.τ y)

/-- The Laplace identity: for all sufficiently large real `z`,
`M exp (-z L) = ∫ y in (0, L), exp (-z y - z² τ y) * mass y`. -/
def Lap (D : Data) : Prop :=
  ∀ᶠ z : ℝ in atTop, D.M * Real.exp (-z * D.L) =
    ∫ y in Ioo 0 D.L, Real.exp (-z * y - z ^ 2 * D.τ y) * D.mass y

/-- The exterior heat identity: for `t > 0` and `x < F t`,
`M ray (L - x) t = ∫ y in (0, L), ray (y - x) (t - τ y) * mass y`. -/
def Exterior (D : Data) : Prop :=
  ∀ {t x : ℝ}, 0 < t → x < D.F t →
    D.M * ray (D.L - x) t = ∫ y in Ioo 0 D.L, ray (y - x) (t - D.τ y) * D.mass y

/-- On each interval `[a, b]` with `0 < a < b` there is `C > 0` with
`(F s - F t)² ≤ C (t - s)` for `a ≤ s ≤ t ≤ b`. -/
def Holder (D : Data) : Prop :=
  ∀ {a b : ℝ}, 0 < a → a < b → ∃ C : ℝ, 0 < C ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → (D.F s - D.F t)^2 ≤ C * (t-s)

/-- On each interval `[a, b]` with `0 < a < b` there is `C > 0` with `F s - F t ≤ C (t - s)` for
`a ≤ s ≤ t ≤ b`. -/
def Lip (D : Data) : Prop :=
  ∀ {a b : ℝ}, 0 < a → a < b → ∃ C : ℝ, 0 < C ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → D.F s - D.F t ≤ C * (t-s)

/-- The layer integrand at displacement `e` beyond the wall at time `t`, with the term
`ray e (t - τ y)` subtracted: `(ray (y - F t + e) (t - τ y) - ray e (t - τ y)) * mass y`. -/
def regular (D : Data) (e t y : ℝ) : ℝ :=
  (ray (y - D.F t + e) (t - D.τ y) - ray e (t - D.τ y)) * D.mass y

/-- The two sides of the exterior heat identity evaluated at the wall `x = F t`:
`M ray (L - F t) t - ∫ y in (0, L), ray (y - F t) (t - τ y) * mass y`. -/
def J (D : Data) (t : ℝ) : ℝ :=
  D.M * ray (D.L - D.F t) t -
    ∫ y in Ioo 0 D.L, ray (y - D.F t) (t - D.τ y) * D.mass y

variable (D : Data) {t y : ℝ}

theorem time (ht : 0 < t) : D.τ (D.F t) = t := by
  have ht' : 0 < t/2 := half_pos ht
  have hp := ht'.trans ((D.before (D.pos ht) ht').mpr
    (D.anti ht' ht (by linarith : t/2 < t)))
  exact D.anti.injOn hp ht (D.hit (D.pos ht) hp)

theorem west (hy : 0 < y) (ht : 0 < t) : D.τ y ≤ t ↔ D.F t ≤ y :=
  le_iff_le_iff_lt_iff_lt.mpr (D.before hy ht)

theorem east (hy : 0 < y) (ht : 0 < t) : D.τ y < t ↔ D.F t < y := by
  refine ⟨fun h => lt_of_le_of_ne ((D.west hy ht).mp h.le) ?_,fun h =>
    lt_of_le_of_ne ((D.west hy ht).mpr h.le) ?_⟩
  · rintro rfl
    exact h.ne (D.time ht)
  · intro he
    exact h.ne (by rw [← he, D.hit hy (he.symm ▸ ht)])

theorem mass_pos (hy : 0 < y) (ht : 0 < D.τ y) : 0 < D.mass y := by
  exact mul_pos (by simpa only [D.hit hy ht] using D.qp ht) (Real.exp_pos _)

theorem mass_meas : Measurable D.mass :=
  D.qc.measurable.mul ((measurable_const.mul D.meas).exp)

theorem int : IntegrableOn D.mass (Ioo 0 D.L) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=D.L)).bddAbove_image
    (f:=fun y => ‖D.q y‖) D.qc.norm.continuousOn
  exact D.moment.bdd_mul D.qc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun y hy =>
      show ‖D.q y‖ ≤ C from hC ⟨y,Ioo_subset_Icc_self hy,rfl⟩)

end Data
end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Wall
