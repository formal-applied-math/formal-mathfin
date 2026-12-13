/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Stopping.Regularity.PositiveExerciseBoundary

/-!
# Uniform perpetual floor for arbitrary nonnegative dividends

In the canonical normalization, with rate `k > 0` and dividend yield `h ≥ 0`, let `m > 0` solve
`k + (k - h - 1) m - m ^ 2 = 0` and let `d = log (m / (1 + m))`. The stationary cap
`stationaryPutCap m d` bounds the canonical put price at every maturity, and the exercise
threshold `canonicalStockBoundary k h t` is at least `m / (1 + m)` for every `t > 0`. No
condition `h ≤ k` is needed: only the intrinsic branch of the cap uses a sign condition, and
there `h exp x ≤ h exp d = k - m`.

## Main results

* `perpetual_forcing`: `k - h exp d = m` under the root equation and `exp d = m / (1 + m)`.
* `perpetual_cap`: `canonicalPrice k h x t ≤ stationaryPutCap m d x` for `t ≥ 0`.
* `perpetual_floor`: `m / (1 + m) ≤ canonicalStockBoundary k h t` for `t > 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, perpetual put, exercise boundary, lower bound, comparison principle,
MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper

open Set Filter Boundary Stopping
open scoped Topology ContDiff

/-- If `m > 0` solves `k + (k - h - 1) m - m ^ 2 = 0` and `exp d = m / (1 + m)`, then
`k - h exp d = m`. -/
theorem perpetual_forcing {k h m d : ℝ} (hm : 0 < m)
    (he : k + (k-h-1)*m - m^2 = 0) (hd : Real.exp d = m/(1+m)) :
    k - h * Real.exp d = m := by
  rw [hd, sub_eq_iff_eq_add, ← mul_div_assoc]
  have hp : 0 < 1 + m := by positivity
  field_simp
  nlinarith

private theorem perpetual_upper_support {k h m d : ℝ} (hk : 0 < k)
    (hh : 0 ≤ h) (hm : 0 < m) (he : k + (k-h-1)*m - m^2 = 0)
    (hd : Real.exp d = m/(1+m)) {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ × ℝ) :
    ∃ F : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 F z ∧ F z = stationaryPutCap m d z.1 + ε ∧
      (∀ᶠ w in 𝓝 z, stationaryPutCap m d w.1 + ε ≤ F w) ∧
        0 ≤ pricingOperator k h F z := by
  by_cases hx : z.1 < d
  · refine ⟨fun w => (1 - Real.exp w.1) + ε, by fun_prop, ?_, ?_, ?_⟩
    · simp only [stationaryPutCap, if_pos hx.le]
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx] with w hw
      simp only [stationaryPutCap, if_pos (show w.1 ≤ d from hw.le), le_refl]
    · rw [pricingOperator_add_constant, intrinsic_pricingOperator]
      apply add_nonneg _ (mul_nonneg hk.le hε)
      have hx' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.le) hh
      linarith [perpetual_forcing hm he hd]
  · refine ⟨fun w => stationaryPutTail m d w.1 + ε, ?_, ?_, ?_, ?_⟩
    · unfold stationaryPutTail
      fun_prop
    · rcases (le_of_not_gt hx).eq_or_lt with hjoin | hright
      · simp only [stationaryPutCap, hjoin, le_refl, ite_true, stationaryPutTail_at_join]
      · simp only [stationaryPutCap, if_neg (not_le.mpr hright)]
    · exact Eventually.of_forall fun w =>
        add_le_add_left (stationaryPutCap_le_tail hm hd w.1) ε
    · rw [pricingOperator_add_constant, stationaryPutTail_pricingOperator, he, zero_mul,
        zero_add]
      exact mul_nonneg hk.le hε

/-- Comparison with the perpetual value: for `k > 0`, `h ≥ 0`, the positive root `m`, `d < 0` with
`exp d = m / (1 + m)`, and `t ≥ 0`, the canonical price is at most `stationaryPutCap m d`. No
restriction `h ≤ k` is assumed. -/
theorem perpetual_cap {k h m d t : ℝ} (hk : 0 < k) (hh : 0 ≤ h)
    (hm : 0 < m) (he : k + (k-h-1)*m - m^2 = 0) (hd0 : d < 0)
    (hd : Real.exp d = m/(1+m)) (ht : 0 ≤ t) (x : ℝ) :
    canonicalPrice k h x t ≤ stationaryPutCap m d x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (canonicalPrice_decay_uniform (h := h) hk.le t hε)
  let R := max x R₀
  let L := min x (min d (Real.log ε))
  have hLx : L ≤ x := min_le_left _ _
  have hLd : L ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hLε : Real.exp L ≤ ε := by
    calc
      Real.exp L ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr
        ((min_le_right _ _).trans (min_le_right _ _))
      _ = ε := Real.exp_log hε
  have hcap := stationaryPutCap_ge_payoff hm hd0 hd
  have hbound := canonicalPrice_le_of_upper_supports hk
    (U := fun z => stationaryPutCap m d z.1 + ε) (L := L) (R := R) (T := t)
    (((stationaryPutCap_continuous m d).comp continuous_fst).add continuous_const).continuousOn
    (fun z _ => (hcap z.1).trans (le_add_of_nonneg_right hε.le))
    (fun z _ => perpetual_upper_support hk hh hm he hd hε.le z)
    (fun y _ => by
      rw [canonicalPrice_initial hk.le]
      exact (hcap y).trans (le_add_of_nonneg_right hε.le))
    (fun s _ => by
      dsimp only
      rw [stationaryPutCap, if_pos hLd]
      linarith [(canonicalPrice_bounds (h := h) hk.le L s).2])
    (fun s hs => by
      have hv := (hR₀ R (le_max_right _ _) s hs.2).2
      dsimp only
      linarith [stationaryPutCap_nonneg hm hd0 hd R])
  exact hbound (x,t) ⟨⟨hLx, le_max_left _ _⟩, ht, le_rfl⟩

/-- For `k > 0`, `h ≥ 0` and the positive root `m`, the perpetual threshold `m / (1 + m)` is a
lower bound for the exercise threshold at every maturity `t > 0`. -/
theorem perpetual_floor {k h m t : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hm : 0 < m)
    (he : k + (k-h-1)*m - m^2 = 0) (ht : 0 < t) :
    m/(1+m) ≤ Stopping.canonicalStockBoundary k h t := by
  let d := Real.log (m/(1+m))
  have hp : 0 < m/(1+m) := by positivity
  have hd0 : d < 0 := Real.log_neg hp ((div_lt_one (by linarith)).mpr (by linarith))
  have hd : Real.exp d = m/(1+m) := Real.exp_log hp
  rw [← hd, ← canonicalPrice_contact_iff hk.le d ht]
  apply le_antisymm _ (canonicalPrice_bounds hk.le d t).1
  simpa only [stationaryPutCap, if_pos le_rfl, putPayoff,
    max_eq_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hd0.le))] using
      perpetual_cap hk hh hm he hd0 hd ht.le d

end MathFin.BlackScholes.AmericanPut.Hyper
