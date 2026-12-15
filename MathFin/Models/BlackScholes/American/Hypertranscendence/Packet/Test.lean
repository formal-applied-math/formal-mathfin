/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.TestLift
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.SpectrumLap
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Vertical

/-! # Fourier packets on time germs

For a smooth compactly supported test `χ` with support in `(0, ∞)`, a vertical line
`Re z = T + 1` and a frequency `y`, this module builds a family of linear functionals `J j` on
functions `ℝ → ℂ`. They vanish on functions that vanish on a time tail, evaluate a Laplace
representation `Rep T ρ f w` to the Fourier pairing `windowFourier w (iteratedDeriv j χ) y`, kill
  the
constant `1`, and satisfy an integration-by-parts rule for multiplication by time.

## Main definitions

* `Vertical.Input`: a function with an analytic continuation to `T < Re z`, bounded on the line
  `Re z = T + 1`.
* `Vertical.unitInput`, `Vertical.lapInput`: the constant `1` and a Laplace representation as
  inputs.
* `Vertical.line`: the parametrization of the vertical line `Re z = T + 1`.
* `Vertical.raw`: the integrand of a test applied to `t ^ l` times an input.

## Main results

* `Vertical.raw_succ`: the recurrence in `l` of the integrals of `Vertical.raw`.
* `Vertical.tests`: linear functionals on time germs whose values on `t ^ l` times an input are
  the integrals of `Vertical.raw`.
* `packet_tests`: for a test supported in `(0, ∞)`, a family `J` with
  `PacketTests T ρ χ y J` exists.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Fourier test, Laplace transform, analytic continuation, time germ, MSC 44A10, MSC 12H05
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet

open Filter Set MeasureTheory CauchyWindow
open scoped Topology

noncomputable section

namespace Vertical

variable {T ρ : ℝ} {χ : ℝ → ℂ} {y : ℝ}

/-- A function with an analytic continuation `G` to `T < Re z` that agrees with it on a time
tail and is bounded on the line `Re z = T + 1`. Polynomial growth is added separately by
multiplying by `z ^ l`. -/
structure Input (T : ℝ) where
  /-- The function of time. -/
  f : ℝ → ℂ
  /-- Its analytic continuation to `T < Re z`. -/
  G : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ G {z | T < z.re}
  tail : ∀ᶠ t : ℝ in atTop, f t = G t
  bound : ∃ M : ℝ, ∀ z : ℂ, z.re = T + 1 → ‖G z‖ ≤ M

/-- The constant function `1` as an input. -/
def unitInput (T : ℝ) : Input T where
  f := 1
  G := fun _ => 1
  analytic := analyticOnNhd_const
  tail := Eventually.of_forall fun _ => rfl
  bound := ⟨1, fun _ _ => le_of_eq norm_one⟩

/-- A Laplace representation `Rep T ρ f w` as an input, continued by `twoSidedLaplace w`. -/
def lapInput {f w : ℝ → ℂ} (h : Rep T ρ f w) : Input T where
  f := f
  G := twoSidedLaplace w
  analytic := fun _ hz => h.toSpectrum.analytic hz
  tail := h.tail
  bound := ⟨_, fun _ hz => norm_lap_le w hz⟩

/-- The vertical line `Re z = T + 1`, parametrized as `T + 1 - K (y + u)` with `K = 2πi`. -/
def line (T y u : ℝ) : ℂ := ((T+1 : ℝ) : ℂ) - K * ((y+u : ℝ) : ℂ)

theorem line_re (T y u : ℝ) : (line T y u).re = T + 1 := by
  simp [line, K, Complex.mul_re, Complex.mul_im]

private theorem line_bound (T y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖line T y u‖ ≤ C * (1 + |u|) := by
  let a := line T y 0
  refine ⟨‖a‖ + ‖K‖, by positivity, fun u => ?_⟩
  have hi : line T y u = a - K * u := by
    simp only [a, line, add_zero, Complex.ofReal_add]; ring
  rw [hi]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith only [norm_nonneg K, mul_nonneg (norm_nonneg a) (abs_nonneg u)]

/-- The integrand `window (T + 1) χ j u * (z ^ l * G z)` at the point `z = line T y u`. -/
def raw (χ : ℝ → ℂ) (y : ℝ) (q : Input T) (l j : ℕ) (u : ℝ) : ℂ :=
  window (T+1) χ j u * (line T y u ^ l * q.G (line T y u))

theorem raw_integrable (hχ : Test (Ioi 0) χ) (y : ℝ) (q : Input T) (l j : ℕ) :
    Integrable (raw χ y q l j) := by
  have hL : Continuous (line T y) := by unfold line; fun_prop
  have hG : Continuous (fun u => q.G (line T y u)) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have ha : T < (line T y u).re := by rw [line_re]; exact lt_add_one _
    exact (q.analytic _ ha).continuousAt.comp hL.continuousAt
  have hr : Continuous (raw χ y q l j) :=
    (window_cont hχ _ _).mul ((hL.pow l).mul hG)
  obtain ⟨C, hC, hline⟩ := line_bound T y
  obtain ⟨M, hM⟩ := q.bound
  apply ((window_rapid hχ (T+1) j l).mul_const (C^l * M)).mono' hr.aestronglyMeasurable
  refine Eventually.of_forall fun u => ?_
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (hline u) l
  rw [mul_pow] at hpow
  rw [raw, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ ‖window (T+1) χ j u‖ * (C^l * (1 + |u|)^l * M) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hpow (hM _ (line_re T y u)) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    _ = _ := by ring

theorem raw_succ (hχ : Test (Ioi 0) χ) (y : ℝ) (q : Input T) (l j : ℕ) :
    (∫ u, raw χ y q (l+1) j u) =
      -(K*y) * (∫ u, raw χ y q l j u) - ∫ u, raw χ y q l (j+1) u := by
  rw [← integral_const_mul, ← integral_sub ((raw_integrable hχ y q l j).const_mul _)
    (raw_integrable hχ y q l (j+1))]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [raw, window_deriv hχ, pow_succ, line, Complex.ofReal_add]
  ring

theorem tests (T : ℝ) (hχ : Test (Ioi 0) χ) (y : ℝ) :
    ∃ J : ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ),
      (∀ f : ℝ → ℂ, (∀ᶠ t in atTop, f t = 0) → ∀ j, J j f = 0) ∧
      ∀ (q : Input T) (l j : ℕ),
        J j (fun t => (t : ℂ)^l * q.f t) = ∫ u, raw χ y q l j u := by
  let f : (Input T × ℕ) → ℝ → ℂ := fun i t => (t : ℂ)^i.2 * i.1.f t
  let G : (Input T × ℕ) → ℂ → ℂ := fun i z => z^i.2 * i.1.G z
  have ha (i : Input T × ℕ) : AnalyticOnNhd ℂ (G i) {z | T < z.re} := by
    intro z hz
    exact (analyticAt_id.pow i.2).mul (i.1.analytic z hz)
  have ht (i : Input T × ℕ) : ∀ᶠ t : ℝ in atTop, f i t = G i t :=
    i.1.tail.mono fun t he => congrArg ((t:ℂ)^i.2 * ·) he
  have hL (u : ℝ) : T < (line T y u).re := by rw [line_re]; exact lt_add_one _
  obtain ⟨J, hz, hJ⟩ := lift f G ha ht (line T y) hL (window (T+1) χ)
    (fun i j => raw_integrable hχ y i.1 i.2 j)
  exact ⟨J, hz, fun q l j => hJ (q,l) j⟩

end Vertical

open Vertical

/-- For a test `χ` supported in `(0, ∞)`, some family of linear functionals `J`
satisfies `PacketTests T ρ χ y J`: it vanishes on tail-null functions, pairs each Laplace
representation with `χ` and its derivatives, kills `1`, and obeys the integration-by-parts rule
for multiplication by time. -/
theorem packet_tests (T ρ : ℝ) {χ : ℝ → ℂ}
    (hχ : Test (Ioi 0) χ) (y : ℝ) : ∃ J, PacketTests T ρ χ y J := by
  obtain ⟨J, hz, hJ⟩ := tests T hχ y
  refine ⟨J, hz, ?_, ?_, ?_⟩
  · intro f w h j
    have h₀ := hJ (lapInput h) 0 j
    simp only [lapInput, raw, pow_zero, one_mul, line] at h₀
    exact h₀.trans (window_lap hχ _ _ _ (h.toSpectrum.int (T + 1) (lt_add_one T)))
  · intro j
    have h₀ := hJ (unitInput T) 0 j
    simp only [unitInput, raw, pow_zero, one_mul, mul_one] at h₀
    exact h₀.trans (window_zero hχ _ _)
  · intro f hf l j
    have hq : ∃ q : Input T, f = q.f := by
      rcases hf with rfl | ⟨w, hr⟩
      · exact ⟨unitInput T, rfl⟩
      · exact ⟨lapInput hr, rfl⟩
    obtain ⟨q, rfl⟩ := hq
    simp_rw [← mul_assoc, ← pow_succ']
    rw [hJ q (l+1) j, hJ q l j, hJ q l (j+1)]
    exact raw_succ hχ y q l j

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
