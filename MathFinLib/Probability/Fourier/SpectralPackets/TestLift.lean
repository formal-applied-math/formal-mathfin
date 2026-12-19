/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.SpectralPackets.Data
public import MathFinLib.Probability.Analysis.AlgebraicSeries.FiniteTransferGerms
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

/-! # Linear tests on holomorphic continuations of time tails

A finite linear relation between functions that holds on a real time tail continues, by the
identity theorem, to the half-plane `T < Re z` where the functions have analytic continuations.
Hence integrating the continuations against windows along a curve in that half-plane defines
linear functionals on functions `ℝ → ℂ` that vanish on tail-null functions.

## Main definitions

* `PacketTests`: the properties required of a family of Fourier tests on time germs.

## Main results

* `Vertical.lift`: given analytic continuations `G i` of `f i` on `T < Re z`, a curve `L` in that
  half-plane and integrable windows `W j`, there are linear functionals `J j` vanishing on
  tail-null functions with `J j (f i) = ∫ u, W j u * G i (L u)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

linear functional, time germ, analytic continuation, identity theorem, MSC 44A10, MSC 12H05
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Packet

open Filter MeasureTheory Set CauchyWindow
open scoped Topology

noncomputable section

/-- A family `J j` of linear functionals on functions `ℝ → ℂ` that vanishes on tail-null
functions, sends a Laplace representation `Rep T ρ f w` to `windowFourier w (iteratedDeriv j χ)
  y`, kills
the constant `1`, and satisfies the rule
`J j (t * t ^ l * f) = -(K y) J j (t ^ l * f) - J (j + 1) (t ^ l * f)` for `f = 1` or represented
`f`. -/
structure PacketTests (T ρ : ℝ) (χ : ℝ → ℂ) (y : ℝ)
    (J : ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ)) : Prop where
  zero : ∀ f : ℝ → ℂ, (∀ᶠ t in atTop, f t = 0) → ∀ j, J j f = 0
  rep : ∀ {f w : ℝ → ℂ}, Rep T ρ f w → ∀ j, J j f = windowFourier w (iteratedDeriv j χ) y
  one : ∀ j, J j 1 = 0
  parts : ∀ {f : ℝ → ℂ}, (f = 1 ∨ ∃ w, Rep T ρ f w) → ∀ (l j : ℕ),
    J j (fun t => (t:ℂ) * ((t:ℂ)^l * f t)) =
      -(K * y) * J j (fun t => (t:ℂ)^l * f t) - J (j+1) (fun t => (t:ℂ)^l * f t)

namespace Vertical

variable {T : ℝ}

/-- A holomorphic function on a right half-plane that vanishes on a real tail vanishes there. -/
theorem eq_zero_of_eventually_zero_on_real_ray {G : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ G {z | T < z.re})
    (hz : ∀ᶠ t : ℝ in atTop, G t = 0) :
    ∀ z : ℂ, T < z.re → G z = 0 := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp hz
  let a := max r (T + 1)
  have hT : T < a := (lt_add_one T).trans_le (le_max_right _ _)
  have hc : IsPreconnected {z : ℂ | T < z.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear T).isPreconnected
  have he : EqOn G (fun _ => 0) {z : ℂ | T < z.re} := by
    apply ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hc
      (show (a : ℂ) ∈ {z : ℂ | T < z.re} from hT)
    have hl : Tendsto Complex.ofReal (𝓝[>] a) (𝓝[≠] (a : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto a).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun hn => (ne_of_gt hx) (Complex.ofReal_injective hn)
    apply hl.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hr _ ((le_max_left _ _).trans (le_of_lt hx))
  exact fun _ h => he h

/-- Given analytic continuations `G i` of `f i` to `T < Re z`, a curve `L` in this half-plane and
windows `W j` with `W j u * G i (L u)` integrable, there are linear functionals `J j` that vanish
on functions vanishing on a time tail and satisfy `J j (f i) = ∫ u, W j u * G i (L u)`. -/
theorem lift {ι : Type*} (f : ι → ℝ → ℂ) (G : ι → ℂ → ℂ)
    (ha : ∀ i, AnalyticOnNhd ℂ (G i) {z | T < z.re})
    (ht : ∀ i, ∀ᶠ t : ℝ in atTop, f i t = G i t)
    (L : ℝ → ℂ) (hL : ∀ u, T < (L u).re) (W : ℕ → ℝ → ℂ)
    (hi : ∀ i j, Integrable (fun u => W j u * G i (L u))) :
    ∃ J : ℕ → ((ℝ → ℂ) →ₗ[ℂ] ℂ),
      (∀ q : ℝ → ℂ, (∀ᶠ t in atTop, q t = 0) → ∀ j, J j q = 0) ∧
      ∀ i j, J j (f i) = ∫ u, W j u * G i (L u) := by
  apply FiniteTransfer.lift_tests f (fun i j => ∫ u, W j u * G i (L u))
  intro c hc j
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hc ⊢
  have hall : ∀ᶠ t : ℝ in atTop, ∀ i ∈ c.support, f i t = G i t :=
    (eventually_all_finset _).mpr fun i _ => ht i
  have hzero : ∀ z : ℂ, T < z.re → (∑ i ∈ c.support, c i * G i z) = 0 := by
    apply eq_zero_of_eventually_zero_on_real_ray (T := T)
      (G := fun z => ∑ i ∈ c.support, c i * G i z)
    · apply Finset.analyticOnNhd_fun_sum (f := fun i z => c i * G i z)
      exact fun i _ z hz => analyticAt_const.mul (ha i z hz)
    · filter_upwards [hall, hc] with t ht' hc'
      exact (Finset.sum_congr rfl fun i hi' => congrArg (c i * ·) (ht' i hi').symm).trans hc'
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i j).const_mul (c i))]
  have hsum (u : ℝ) : (∑ i ∈ c.support, c i * (W j u * G i (L u))) = 0 := by
    simp_rw [mul_left_comm (c _) (W j u), ← Finset.mul_sum, hzero _ (hL u), mul_zero]
  simp only [hsum, integral_zero]

end Vertical

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
