/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrable vertical traces on a half-plane

Let `G` be holomorphic on the half-plane `Re z > T` and bounded on each vertical line
`Re z = u > T` by `exp (-ρ u) g (Im z)`, with `g` integrable and tending to `0` at infinity.
Then each vertical trace of `G` is continuous and integrable, and the same holds for the tilted
functions `exp (x z) G z`, which also decay uniformly in `|Im z|` on vertical strips.

## Main definitions

* `lineTrace G u y`: the value `G (u + i y)` on the vertical line `Re z = u`.
* `HalfPlaneBound G g T ρ`: holomorphy on `Re z > T` and the bound above.
* `tilt G x z`: `exp (x z) G z`.

## Main results

* `HalfPlaneBound.trace_cont`, `HalfPlaneBound.trace_int`: continuity and integrability of
  vertical traces.
* `HalfPlaneBound.tilt_bound`, `HalfPlaneBound.tilt_hol`, `HalfPlaneBound.tilt_int`: the bound
  `exp ((x - ρ) u) g y`, holomorphy and integrability for the tilted function.
* `HalfPlaneBound.tilt_strip`: the tilted traces tend to `0` as `|y| → ∞`, uniformly for
  `Re z` in a compact interval `[u, v]` with `u > T`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

complex analysis, half-plane, vertical line integral, inverse Laplace transform, American put,
MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The trace `y ↦ G (u + i y)` of `G` on the vertical line `Re z = u`. -/
def lineTrace (G : ℂ → ℂ) (u y : ℝ) := G (↑u + ↑y * Complex.I)

/-- `G` is holomorphic on `Re z > T`, `g` is integrable and tends to `0` at infinity, and
`‖G (u + i y)‖ ≤ exp (-ρ u) g y` for every `u > T`. -/
structure HalfPlaneBound (G : ℂ → ℂ) (g : ℝ → ℝ) (T ρ : ℝ) : Prop where
  hol : ∀ z : ℂ, T < z.re → DifferentiableAt ℂ G z
  int : Integrable g
  decay : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : ℝ, R ≤ |y| → g y ≤ ε
  bound : ∀ u : ℝ, T < u → ∀ y, ‖lineTrace G u y‖ ≤ Real.exp (-ρ*u) * g y

namespace HalfPlaneBound
variable {G : ℂ → ℂ} {g : ℝ → ℝ} {T ρ u v : ℝ}

theorem trace_cont (d : HalfPlaneBound G g T ρ) (hu : T < u) :
    Continuous (lineTrace G u) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have h : ContinuousAt (fun r : ℝ => (u:ℂ) + (r:ℂ) * Complex.I) y := by fun_prop
  exact (d.hol _ (by simp [hu] : T < ((u:ℂ) + (y:ℂ) * Complex.I).re)).continuousAt.comp
    (f := fun r : ℝ => (u:ℂ) + (r:ℂ) * Complex.I) (x := y) h

theorem trace_int (d : HalfPlaneBound G g T ρ) (hu : T < u) :
    Integrable (lineTrace G u) :=
  (d.int.const_mul _).mono' (d.trace_cont hu).aestronglyMeasurable
    (Eventually.of_forall (d.bound u hu))

/-- The tilted function `z ↦ exp (x z) G z`. -/
def tilt (G : ℂ → ℂ) (x : ℝ) (z : ℂ) := Complex.exp (x*z) * G z

theorem tilt_bound (d : HalfPlaneBound G g T ρ) (hu : T < u) (x y : ℝ) :
    ‖lineTrace (tilt G x) u y‖ ≤ Real.exp ((x-ρ)*u) * g y := by
  unfold lineTrace tilt
  rw [norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.I_re,
    Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  apply (mul_le_mul_of_nonneg_left (d.bound u hu y) (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc,← Real.exp_add,sub_mul,neg_mul,sub_eq_add_neg]

theorem tilt_hol (d : HalfPlaneBound G g T ρ) {z : ℂ} (hz : T < z.re) (x : ℝ) :
    DifferentiableAt ℂ (tilt G x) z := by
  have h := d.hol z hz
  unfold tilt
  fun_prop

theorem tilt_int (d : HalfPlaneBound G g T ρ) (hu : T < u) (x : ℝ) :
    Integrable (lineTrace (tilt G x) u) := by
  have hc : Continuous (lineTrace (tilt G x) u) := by
    change Continuous (fun y : ℝ => Complex.exp (x*((u:ℂ)+y*Complex.I)) * lineTrace G u y)
    exact Continuous.mul (by fun_prop) (d.trace_cont hu)
  exact (d.int.const_mul _).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (d.tilt_bound hu x))

theorem tilt_strip (d : HalfPlaneBound G g T ρ) (hu : T < u) (v x : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ a ∈ Icc u v, ∀ y : ℝ, R ≤ |y| →
        ‖lineTrace (tilt G x) a y‖ ≤ ε := by
  intro ε hε
  let M := Real.exp (max ((x-ρ)*u) ((x-ρ)*v))
  have hp : 0 < M := Real.exp_pos _
  obtain ⟨R,hR⟩ := d.decay _ (div_pos hε hp)
  refine ⟨R,fun a ha y hy => (d.tilt_bound (hu.trans_le ha.1) x y).trans ?_⟩
  have he : Real.exp ((x-ρ)*a) ≤ M := by
    apply Real.exp_le_exp.mpr
    rcases le_total 0 (x-ρ) with h|h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left ha.2 h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left ha.1 h)
  exact (mul_le_mul_of_nonneg_left (hR y hy) (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right he (div_pos hε hp).le).trans_eq (mul_div_cancel₀ _ hp.ne'))

end HalfPlaneBound
end
end MathFinLib.BlackScholes.AmericanPut.Hyper
