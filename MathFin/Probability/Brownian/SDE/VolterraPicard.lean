/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Probability.Brownian.Ito.ItoIntegralProcessGeneral
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Picard iteration for Volterra-type maps

The Picard map of a stochastic differential equation is not a contraction on a long horizon, but
its band energies satisfy a Volterra inequality
`band s (Φ x - Φ y) ≤ K ∫₀ˢ band u (x - y) du`, where `band s z` is the `L²` mass of `z` on the time
band `(0, s]`. Such a map has a contracting iterate, hence a unique fixed point. This file isolates
that argument from the particular map, so that the Lipschitz SDE and its reflected version share it.

## Main results

* `MathFin.SDEExistence.setIntegral_pow_Ioc_timeMeasure`: `∫₀ˢ uⁿ du = sⁿ⁺¹ / (n + 1)`.
* `MathFin.SDEExistence.volterra_iterate_le`: the band energy of the `n`-th iterate difference is at
  most `(K s)ⁿ / n!` times the squared norm of the starting difference.
* `MathFin.SDEExistence.existsUnique_fixedPoint_of_volterra`: a self-map of a complete normed group
  whose band energies satisfy the Volterra inequality has exactly one fixed point.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Thm 8.2.5

## Tags

Picard iteration, Volterra inequality, Banach fixed point, stochastic differential equation,
MSC 60H10
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MathFin.SDEExistence

open MathFin.ItoIntegralL2 (timeMeasure)
open MathFin.ItoIntegralProcessGeneral (timeMeasure_Ioc_eq_interval)

/-- `∫₀ˢ uⁿ du = sⁿ⁺¹/(n+1)` against `timeMeasure` (the Lebesgue measure on `ℝ≥0`). -/
theorem setIntegral_pow_Ioc_timeMeasure (n : ℕ) (s : ℝ≥0) :
    ∫ u in Set.Ioc (0 : ℝ≥0) s, (u : ℝ) ^ n ∂timeMeasure = (s : ℝ) ^ (n + 1) / (n + 1) := by
  have hcongr : ∫ x in (0 : ℝ)..(s : ℝ), ((Real.toNNReal x : ℝ≥0) : ℝ) ^ n
      = ∫ x in (0 : ℝ)..(s : ℝ), x ^ n :=
    intervalIntegral.integral_congr fun x hx ↦ by
      have hx0 : 0 ≤ x := by
        rcases Set.mem_uIcc.1 hx with h | h
        · exact h.1
        · linarith [h.1, h.2, s.coe_nonneg]
      simp only [Real.coe_toNNReal _ hx0]
  rw [timeMeasure_Ioc_eq_interval (g := fun u : ℝ≥0 ↦ (u : ℝ) ^ n), hcongr, integral_pow]
  simp

section Volterra

variable {E : Type*} [NormedAddCommGroup E] (Φ : E → E) (band : ℝ≥0 → E → ℝ) (T : ℝ≥0) (K : ℝ)

/-- **Volterra iterates decay factorially, band by band.** If the band energies of a map `Φ` satisfy
`band s (Φ x - Φ y) ≤ K ∫₀ˢ band u (x - y) du` for `s ≤ T`, and `band s z ≤ ‖z‖²` with `band s`
integrable in `s`, then for `s ≤ T`
`band s (Φⁿ x - Φⁿ y) ≤ (K s)ⁿ / n! · ‖x - y‖²`. -/
theorem volterra_iterate_le (hK : 0 ≤ K)
    (hband_le : ∀ s z, s ≤ T → band s z ≤ ‖z‖ ^ 2)
    (hint : ∀ z (s : ℝ≥0), IntegrableOn (fun u ↦ band u z) (Set.Ioc 0 s) timeMeasure)
    (hΦ : ∀ x y s, s ≤ T →
      band s (Φ x - Φ y) ≤ K * ∫ u in Set.Ioc (0 : ℝ≥0) s, band u (x - y) ∂timeMeasure)
    (x y : E) (n : ℕ) :
    ∀ s : ℝ≥0, s ≤ T →
      band s (Φ^[n] x - Φ^[n] y) ≤ (K * (s : ℝ)) ^ n / (n.factorial : ℝ) * ‖x - y‖ ^ 2 := by
  induction n with
  | zero =>
    intro s hsT
    simpa using hband_le s (x - y) hsT
  | succ n ih =>
    intro s hsT
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (hΦ _ _ s hsT).trans ?_
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hmono : ∫ u in Set.Ioc (0 : ℝ≥0) s, band u (Φ^[n] x - Φ^[n] y) ∂timeMeasure
        ≤ ∫ u in Set.Ioc (0 : ℝ≥0) s,
            (K ^ n / (n.factorial : ℝ) * ‖x - y‖ ^ 2) * (u : ℝ) ^ n ∂timeMeasure := by
      refine setIntegral_mono_on (hint _ s) ?_ measurableSet_Ioc fun u hu ↦ ?_
      · exact ((continuous_const.mul (NNReal.continuous_coe.pow n)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      · calc _ ≤ (K * (u : ℝ)) ^ n / (n.factorial : ℝ) * ‖x - y‖ ^ 2 := ih u (hu.2.trans hsT)
          _ = _ := by rw [mul_pow]; ring
    rw [integral_const_mul, setIntegral_pow_Ioc_timeMeasure] at hmono
    refine (mul_le_mul_of_nonneg_left hmono hK).trans_eq ?_
    rw [Nat.factorial_succ]
    push_cast
    first | (field_simp; done) | (field_simp; ring)

/-- **A Volterra map has a unique fixed point.** Under the hypotheses of `volterra_iterate_le`, with
`‖z‖² ≤ band T z` and a complete space, `Φ` has exactly one fixed point: some iterate is a
contraction because `(K T)ⁿ / n! → 0`. -/
theorem existsUnique_fixedPoint_of_volterra [CompleteSpace E] (hK : 0 ≤ K)
    (hband_le : ∀ s z, s ≤ T → band s z ≤ ‖z‖ ^ 2) (hband_T : ∀ z, ‖z‖ ^ 2 ≤ band T z)
    (hint : ∀ z (s : ℝ≥0), IntegrableOn (fun u ↦ band u z) (Set.Ioc 0 s) timeMeasure)
    (hΦ : ∀ x y s, s ≤ T →
      band s (Φ x - Φ y) ≤ K * ∫ u in Set.Ioc (0 : ℝ≥0) s, band u (x - y) ∂timeMeasure) :
    ∃! x, Φ x = x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (K * (T : ℝ)) ^ n / (n.factorial : ℝ) < 1 / 4 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * (T : ℝ))).eventually
      (gt_mem_nhds (by norm_num))).exists
  let c : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hcv : (c : ℝ) = 1 / 2 := rfl
  have hc : ContractingWith c Φ^[n] := by
    refine ⟨by rw [← NNReal.coe_lt_coe, hcv]; norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, hcv]
    have h2 : ‖Φ^[n] x - Φ^[n] y‖ ^ 2 ≤ (1 / 2 * ‖x - y‖) ^ 2 :=
      (hband_T _).trans ((volterra_iterate_le Φ band T K hK hband_le hint hΦ x y n T le_rfl).trans
        (calc _ ≤ 1 / 4 * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)
          _ = _ := by ring))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  exact ⟨hc.fixedPoint _, hc.isFixedPt_fixedPoint_iterate,
    fun y hy ↦ hc.fixedPoint_unique (Function.IsFixedPt.iterate hy n)⟩

end Volterra

end MathFin.SDEExistence
