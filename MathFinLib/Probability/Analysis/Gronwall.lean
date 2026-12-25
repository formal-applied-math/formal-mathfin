/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, Granville Gu, axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.TimeMeasureIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Gronwall's inequality on the nonnegative time axis

A function that is bounded by its own integral, `u(t) ≤ A + C ∫₀ᵗ u`, grows at most like
`A e^{C t}`. The proof iterates the inequality: `n` integrations gain the factor `(C t)ⁿ / n!`. The
integrals are over `(0, t]` for the time measure of the stochastic integrals, and `u` need not be
continuous.

## Main results

* `MathFinLib.Volterra.setIntegral_pow_Ioc_timeMeasure`: `∫₀ˢ uⁿ du = sⁿ⁺¹ / (n + 1)`.
* `MathFinLib.Volterra.iterate_integral_le`: functions that are bounded one by the integral of the
  other, `uₙ₊₁(t) ≤ K ∫₀ᵗ uₙ`, decay like `(K t)ⁿ / n!`.
* `MathFinLib.Volterra.existsUnique_fixedPoint_of_volterra`: a map of a complete normed group whose
  energies satisfy a Volterra inequality has exactly one fixed point.
* `MathFinLib.Volterra.gronwall_timeMeasure`: Gronwall's inequality. Let `A, C ≥ 0`. If
  `u(t) ≤ A + C ∫₀ᵗ u` on `[0, T]` and `u` is integrable and bounded above there, then
  `u(t) ≤ A e^{C t}`.
* `MathFinLib.Volterra.le_mul_exp_of_le_add_lintegral`: the same for functions with values in
  `ℝ≥0∞`.
* `MathFinLib.Volterra.le_mul_exp_of_le_add_lintegral_Ioc`: Gronwall's inequality backwards in time,
  from `e(t) ≤ A + L ∫_t^T e`, for functions with values in `ℝ≥0∞` and without a measurability
  condition. It uses the reversal of time on `[0, T]`, `setLIntegral_timeMeasure_sub_left`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Problem 5.2.7

## Tags

Gronwall's inequality, Volterra inequality, Picard iteration, MSC 60H10
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace MathFinLib.Volterra

open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc timeMeasure_Ioc_eq_interval)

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

/-- **A Volterra map has a unique fixed point.** Let `E_s` be energies on a complete normed group,
with `E_s(z) ≤ ‖z‖²` for `s ≤ T` and `‖z‖² ≤ E_T(z)`, and let
`E_s(Φ x - Φ y) ≤ K ∫₀ˢ E_u(x - y) du` for `s ≤ T`. The map `Φ` need not be a contraction, but its
`n`-th iterate has the squared Lipschitz constant `(K T)ⁿ / n!`, which tends to zero. -/
theorem existsUnique_fixedPoint_of_volterra {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {Φ : X → X} {E : ℝ≥0 → X → ℝ} {T : ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ s ≤ T, ∀ z, E s z ≤ ‖z‖ ^ 2) (hET : ∀ z, ‖z‖ ^ 2 ≤ E T z)
    (hint : ∀ z, IntegrableOn (fun u ↦ E u z) (Set.Ioc 0 T) timeMeasure)
    (hΦ : ∀ x y, ∀ s ≤ T, E s (Φ x - Φ y) ≤ K * ∫ u in Set.Ioc 0 s, E u (x - y) ∂timeMeasure) :
    ∃! x, Φ x = x := by
  have hiter (x y : X) (n : ℕ) :
      ‖Φ^[n] x - Φ^[n] y‖ ^ 2 ≤ ‖x - y‖ ^ 2 * ((K * T) ^ n / n.factorial) :=
    (hET _).trans (iterate_integral_le (u := fun n s ↦ E s (Φ^[n] x - Φ^[n] y)) hK
      (fun _ _ ht ↦ (hint _).mono_set (Set.Ioc_subset_Ioc_right ht)) (fun s hs ↦ hE s hs _)
      (fun n s hs ↦ by
        simp only [Function.iterate_succ_apply']
        exact hΦ _ _ s hs) n T le_rfl)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (K * T) ^ n / n.factorial < (1 / 2 : ℝ) ^ 2 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (K * T : ℝ)).eventually_lt_const
      (by positivity)).exists
  have hc : ContractingWith (1 / 2) Φ^[n] := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow _ ‖x - y‖, mul_comm]
    exact (hiter x y n).trans
      (mul_le_mul_of_nonneg_left (by simpa using hn.le) (sq_nonneg _))
  exact ⟨hc.fixedPoint _, hc.isFixedPt_fixedPoint_iterate,
    fun y hy ↦ hc.fixedPoint_unique (Function.IsFixedPt.iterate hy n)⟩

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

/-! ### Backwards in time -/

open Set in
/-- Reversal of time on `[0, T]`. -/
theorem setLIntegral_timeMeasure_sub_left (F : ℝ≥0 → ℝ≥0∞) {t T : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ s in Ioc (T - t) T, F (T - s) ∂timeMeasure = ∫⁻ r in Ioc 0 t, F r ∂timeMeasure := by
  have hreal (G : ℝ≥0 → ℝ≥0∞) (a b : ℝ≥0) :
      ∫⁻ s in Ioc a b, G s ∂timeMeasure = ∫⁻ x in Ioc (a : ℝ) b, G x.toNNReal := by
    have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
      NNReal.isClosedEmbedding_coe.measurableEmbedding
    have hp : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) b = Ioc a b := by
      ext x
      simp
    have hsub : Ioc (a : ℝ) b ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦
      ⟨⟨x, a.coe_nonneg.trans hx.1.le⟩, rfl⟩
    rw [← Measure.restrict_restrict_of_subset hsub, ← he.map_comap, he.restrict_map,
      he.lintegral_map, hp]
    simp only [Real.toNNReal_coe, timeMeasure]
  have hpre : (fun x : ℝ ↦ (T : ℝ) - x) ⁻¹' Ico (0 : ℝ) t = Ioc ((T - t : ℝ≥0) : ℝ) T := by
    rw [preimage_const_sub_Ico, NNReal.coe_sub ht, sub_zero]
  have h1 : ∫⁻ x in Ioc (0 : ℝ) t, F x.toNNReal = ∫⁻ x in Ico (0 : ℝ) t, F x.toNNReal :=
    setLIntegral_congr Ico_ae_eq_Ioc.symm
  have h2 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (T : ℝ))
    |>.setLIntegral_comp_preimage_emb (Homeomorph.subLeft (T : ℝ)).measurableEmbedding
      (fun x ↦ F x.toNNReal) (Ico 0 t)
  rw [hreal, hreal, NNReal.coe_zero, ← hpre, h1, ← h2]
  refine setLIntegral_congr_fun (measurableSet_Ico.preimage (by fun_prop)) fun x hx ↦ ?_
  rw [hpre] at hx
  have hx0 : 0 ≤ x := (NNReal.coe_nonneg _).trans hx.1.le
  congr 1
  rw [NNReal.sub_def, Real.coe_toNNReal x hx0]

open Set in
/-- **Backward Gronwall inequality.** If `e t ≤ A + L ∫_t^T e` for `t ≤ T`, and the integral of `e`
over `[0, T]` is finite, then `e t ≤ A exp (L T)` for `t ≤ T`. The function `e` need not be
measurable. -/
theorem le_mul_exp_of_le_add_lintegral_Ioc {e : ℝ≥0 → ℝ≥0∞} {A : ℝ≥0∞} {L T : ℝ≥0}
    (hfin : ∫⁻ s in Ioc 0 T, e s ∂timeMeasure ≠ ∞)
    (h : ∀ t ≤ T, e t ≤ A + L * ∫⁻ s in Ioc t T, e s ∂timeMeasure) {t : ℝ≥0} (ht : t ≤ T) :
    e t ≤ A * ENNReal.ofReal (Real.exp (L * T)) := by
  rcases eq_or_ne A ∞ with rfl | hA
  · rw [ENNReal.top_mul (by simp [Real.exp_pos])]
    exact le_top
  let u (r : ℝ≥0) : ℝ≥0∞ := A + L * ∫⁻ s in Ioc (T - r) T, e s ∂timeMeasure
  have hu : Monotone u := fun r r' hr ↦ by
    dsimp only [u]
    gcongr
  have hle (r : ℝ≥0) : ∫⁻ s in Ioc (T - r) T, e s ∂timeMeasure
      ≤ ∫⁻ s in Ioc 0 T, e s ∂timeMeasure := lintegral_mono_set (Ioc_subset_Ioc_left zero_le)
  have h1 := le_mul_exp_of_le_add_lintegral hu.measurable (T := T) (a := A) (M := u T)
    (c := L)
    (ENNReal.add_ne_top.2 ⟨hA, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top hfin (hle T))⟩) (fun r hr ↦ hu hr) (fun r hr ↦ by
        dsimp only [u]
        gcongr A + L * ?_
        rw [← setLIntegral_timeMeasure_sub_left _ hr]
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        rw [tsub_tsub_cancel_of_le hs.2]
        exact h s hs.2) (tsub_le_self : T - t ≤ T)
  refine ((h t ht).trans_eq ?_).trans (h1.trans ?_)
  · dsimp only [u]
    rw [tsub_tsub_cancel_of_le ht]
  · gcongr
    exact tsub_le_self

end MathFinLib.Volterra
