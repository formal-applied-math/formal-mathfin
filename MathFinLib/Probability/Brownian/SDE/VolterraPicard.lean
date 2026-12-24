/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessGeneral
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

* `MathFinLib.Volterra.setIntegral_pow_Ioc_timeMeasure`: `∫₀ˢ uⁿ du = sⁿ⁺¹ / (n + 1)`.
* `MathFinLib.Volterra.iterate_integral_le`: functions that are bounded one by the integral of the
  other, `uₙ₊₁(t) ≤ K ∫₀ᵗ uₙ`, decay like `(K t)ⁿ / n!`.
* `MathFinLib.Volterra.gronwall_timeMeasure`: Gronwall's inequality. If `u(t) ≤ A + C ∫₀ᵗ u` on
  `[0, T]` and `u` is integrable and bounded above there, then `u(t) ≤ A e^{C t}`.
* `MathFinLib.Volterra.le_mul_exp_of_le_add_lintegral`: the same for functions with values in
  `ℝ≥0∞`.
* `MathFinLib.Volterra.volterra_iterate_le`: the band energy of the `n`-th iterate difference is at
  most `(K s)ⁿ / n!` times the squared norm of the starting difference.
* `MathFinLib.Volterra.existsUnique_fixedPoint_of_volterra`: a self-map of a complete normed group
  whose band energies satisfy the Volterra inequality has exactly one fixed point.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Thm 8.2.5

## Tags

Picard iteration, Volterra inequality, Gronwall's inequality, Banach fixed point, stochastic
differential equation, MSC 60H10
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace MathFinLib.Volterra

open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoIntegralProcessGeneral (timeMeasure_Ioc_eq_interval)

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

/-- **Iterated integration gains a factorial.** If `u₀ ≤ M` and `uₙ₊₁(t) ≤ K ∫₀ᵗ uₙ(s) ds` on
`[0, T]`, then `uₙ(t) ≤ M (K t)ⁿ / n!` there. -/
theorem iterate_integral_le {u : ℕ → ℝ≥0 → ℝ} {T : ℝ≥0} {K M : ℝ} (hK : 0 ≤ K)
    (hint : ∀ n, ∀ t ≤ T, IntegrableOn (u n) (Set.Ioc 0 t) timeMeasure)
    (h0 : ∀ t ≤ T, u 0 t ≤ M)
    (h : ∀ n, ∀ t ≤ T, u (n + 1) t ≤ K * ∫ s in Set.Ioc 0 t, u n s ∂timeMeasure) (n : ℕ) :
    ∀ t ≤ T, u n t ≤ M * ((K * t) ^ n / n.factorial) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro t ht
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hmono : ∫ s in Set.Ioc (0 : ℝ≥0) t, u n s ∂timeMeasure
        ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, (M * K ^ n / n.factorial) * (s : ℝ) ^ n ∂timeMeasure := by
      refine setIntegral_mono_on (hint n t ht) ?_ measurableSet_Ioc fun s hs ↦ ?_
      · exact ((continuous_const.mul (NNReal.continuous_coe.pow n)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      · calc _ ≤ M * ((K * s) ^ n / n.factorial) := ih s (hs.2.trans ht)
          _ = _ := by rw [mul_pow]; ring
    rw [integral_const_mul, setIntegral_pow_Ioc_timeMeasure] at hmono
    refine ((h n t ht).trans (mul_le_mul_of_nonneg_left hmono hK)).trans_eq ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **Gronwall's inequality** for integrals over `(0, t]`. The function `A e^{C t}` solves the
equality, so the difference `v = u - A e^{C t}` satisfies `v(t) ≤ C ∫₀ᵗ v`, and iterating this gives
`v ≤ 0`. -/
theorem gronwall_timeMeasure {u : ℝ≥0 → ℝ} {A C M : ℝ} {T : ℝ≥0} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hu_int : IntegrableOn u (Set.Ioc 0 T) timeMeasure)
    (huM : ∀ t ≤ T, u t ≤ M)
    (h : ∀ t ≤ T, u t ≤ A + C * ∫ s in Set.Ioc 0 t, u s ∂timeMeasure) :
    ∀ t ≤ T, u t ≤ A * Real.exp (C * t) := by
  have hc (t : ℝ≥0) : IntegrableOn (fun s : ℝ≥0 ↦ A * Real.exp (C * s)) (Set.Ioc 0 t) timeMeasure :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hexp (t : ℝ≥0) : C * ∫ s in Set.Ioc 0 t, A * Real.exp (C * s) ∂timeMeasure
      = A * Real.exp (C * t) - A := by
    have hcongr : ∫ x in (0 : ℝ)..t, A * Real.exp (C * (Real.toNNReal x : ℝ))
        = ∫ x in (0 : ℝ)..t, A * Real.exp (C * x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le t.coe_nonneg] at hx
        simp only [Real.coe_toNNReal _ hx.1]
    rw [timeMeasure_Ioc_eq_interval (g := fun s : ℝ≥0 ↦ A * Real.exp (C * s)), hcongr,
      ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ A * Real.exp (C * x))
        (fun x _ ↦ ((hasDerivAt_const_mul C).exp.const_mul A).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, Real.exp_zero, mul_one]
  have hu (t : ℝ≥0) (ht : t ≤ T) : IntegrableOn u (Set.Ioc 0 t) timeMeasure :=
    hu_int.mono_set (Set.Ioc_subset_Ioc_right ht)
  intro t ht
  have hv := iterate_integral_le (u := fun _ s ↦ u s - A * Real.exp (C * s)) (T := T) (M := M) hC
    (fun _ t ht ↦ (hu t ht).sub (hc t))
    (fun t ht ↦ (sub_le_self _ (mul_nonneg hA (Real.exp_pos _).le)).trans (huM t ht))
    fun _ t ht ↦ by
      rw [integral_sub (hu t ht) (hc t), mul_sub, hexp]
      linarith [h t ht]
  have hlim : Tendsto (fun n : ℕ ↦ M * ((C * t) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (C * (t : ℝ))).const_mul M
  exact sub_nonpos.1 (ge_of_tendsto' hlim fun n ↦ hv n t ht)

/-- **Gronwall's inequality** for a bounded function with values in `ℝ≥0∞`, from the real one
(`gronwall_timeMeasure`). -/
theorem le_mul_exp_of_le_add_lintegral {u : ℝ≥0 → ℝ≥0∞} (hu : Measurable u) {a M : ℝ≥0∞}
    (hM : M ≠ ∞) {c T : ℝ≥0} (huM : ∀ t ≤ T, u t ≤ M)
    (h : ∀ t ≤ T, u t ≤ a + c * ∫⁻ r in Set.Ioc 0 t, u r ∂timeMeasure)
    {t : ℝ≥0} (ht : t ≤ T) : u t ≤ a * ENNReal.ofReal (Real.exp (c * t)) := by
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [ENNReal.top_mul (by simp [Real.exp_pos])]
    exact le_top
  have hfin (t : ℝ≥0) (ht : t ≤ T) : u t ≠ ∞ := ne_top_of_le_ne_top hM (huM t ht)
  have hint (t : ℝ≥0) (ht : t ≤ T) : ∫⁻ r in Set.Ioc 0 t, u r ∂timeMeasure ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := M * ENNReal.ofReal t) (by finiteness) ?_
    refine (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ huM r (hr.2.trans ht)).trans_eq ?_
    rw [setLIntegral_const, timeMeasure_Ioc, NNReal.coe_zero, sub_zero]
  have h1 := gronwall_timeMeasure (u := fun t ↦ (u t).toReal) (A := a.toReal) (C := c)
    (T := T) (M := M.toReal) ENNReal.toReal_nonneg c.coe_nonneg
    (integrable_toReal_of_lintegral_ne_top hu.aemeasurable (hint T le_rfl))
    (fun t ht ↦ ENNReal.toReal_mono hM (huM t ht)) (fun t ht ↦ by
      rw [integral_toReal hu.aemeasurable (ae_restrict_of_forall_mem measurableSet_Ioc
        fun r hr ↦ (hfin r (hr.2.trans ht)).lt_top)]
      refine (ENNReal.toReal_mono (by finiteness [hint t ht]) (h t ht)).trans_eq ?_
      rw [ENNReal.toReal_add ha (by finiteness [hint t ht]), ENNReal.toReal_mul,
        ENNReal.coe_toReal])
    t ht
  rw [← ENNReal.ofReal_toReal (hfin t ht)]
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

section Picard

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
  intro s hsT
  rw [mul_comm]
  refine iterate_integral_le (T := T) (u := fun n s ↦ band s (Φ^[n] x - Φ^[n] y)) hK
    (fun n t _ ↦ hint _ t) (fun t ht ↦ hband_le t _ ht) (fun n t ht ↦ ?_) n s hsT
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact hΦ _ _ t ht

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

end Picard

end MathFinLib.Volterra
