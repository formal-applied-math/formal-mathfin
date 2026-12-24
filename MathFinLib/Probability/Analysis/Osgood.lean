/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Osgood's lemma

Let `f ≥ 0` satisfy `f t ≤ ∫₀ᵗ κ (f s) ds` on `[0, T]`, where `κ` is nondecreasing on `[0, r]` and
positive on `(0, r]`, and `1 / κ` is not integrable at `0`. Then `f = 0` on `[0, T]`. For
`κ x = L x` with `L > 0` this is Grönwall's lemma with the initial value zero, and
`gronwall_zero_of_le_const_mul_integral` is deduced from it. The condition also admits moduli that
are larger than linear at zero, such as `x (a - b log x)` with `b > 0`. It is the step that turns an
estimate with a non-Lipschitz modulus into uniqueness, for ordinary and for stochastic differential
equations.

Neither `κ` nor `f` has to be continuous. The integrand `κ ∘ f` has to be integrable on `(0, T]`.

The proof compares times. Let `Φ t = ∫₀ᵗ κ (f s) ds` and let `tₖ` be the first time at which `Φ`
reaches `c / 2 ^ k`. Before `tₖ` the speed of `Φ` is at most `κ (c / 2 ^ k)`, which bounds the
integral of `1 / κ` over the dyadic interval above `c / 2 ^ k` by twice `tₖ - tₖ₊₁`. The sum is at
most `2 T`, so `1 / κ` would be integrable at `0`.

## Main results

* `MathFinLib.eq_zero_of_le_integral_of_not_integrableOn_inv`: Osgood's lemma.
* `MathFinLib.not_integrableOn_inv_mul_sub_log`: `1 / (x (a - b log x))` is not integrable at `0`,
  for `b > 0`.
* `MathFinLib.eq_zero_of_le_integral_mul_sub_log`: Osgood's lemma for the modulus `x (a - b log x)`,
  without a bound on `f`.

## References

* [W. F. Osgood, *Beweis der Existenz einer Lösung der Differentialgleichung dy/dx = f(x, y) ohne
  Hinzunahme der Cauchy-Lipschitz'schen Bedingung*][Osgood1898]
* [I. Bihari, *A generalization of a lemma of Bellman and its application to uniqueness problems of
  differential equations*][Bihari1956]
* [T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential
  equations*][YamadaWatanabe1971]

## Tags

Osgood condition, Bihari inequality, Grönwall inequality, modulus of continuity, uniqueness,
MSC 26D07, MSC 60H10
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace MathFinLib

/-- **Osgood's lemma.** Let `κ` be nondecreasing on `[0, r]` and positive on `(0, r]`, and let
`1 / κ` not be integrable on `(0, r]`. If `f ≥ 0` on `[0, T]`, `κ ∘ f` is integrable on `(0, T]` and
`f t ≤ ∫₀ᵗ κ (f s) ds` for all `t` in `[0, T]`, then `f = 0` on `[0, T]`. -/
theorem eq_zero_of_le_integral_of_not_integrableOn_inv {κ f : ℝ → ℝ} {r T : ℝ} (hr : 0 < r)
    (hκ : MonotoneOn κ (Icc 0 r)) (hpos : ∀ x ∈ Ioc 0 r, 0 < κ x)
    (hdiv : ¬IntegrableOn (fun x ↦ (κ x)⁻¹) (Ioc 0 r)) (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hint : IntegrableOn (fun s ↦ κ (f s)) (Ioc 0 T))
    (h : ∀ t ∈ Icc 0 T, f t ≤ ∫ s in (0)..t, κ (f s)) : ∀ t ∈ Icc 0 T, f t = 0 := by
  by_contra! hne
  obtain ⟨b, hb, hfb⟩ := hne
  have hint' : IntegrableOn (fun s ↦ κ (f s)) (Icc 0 b) :=
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).2 hint).mono_set
      (Icc_subset_Icc_right hb.2)
  set Φ : ℝ → ℝ := fun t ↦ ∫ s in (0)..t, κ (f s) with hΦ
  have hΦc : ContinuousOn Φ (Icc 0 b) :=
    intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hb.1]) |>.mono
      (by rw [uIcc_of_le hb.1])
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  have hfΦ (t : ℝ) (ht : t ∈ Icc 0 b) : f t ≤ Φ t := h t ⟨ht.1, ht.2.trans hb.2⟩
  have hΦb : 0 < Φ b := ((hf0 b hb).lt_of_ne' hfb).trans_le (hfΦ b ⟨hb.1, le_rfl⟩)
  -- the first time at which `Φ` reaches a level
  have key (c : ℝ) (hc : 0 < c) (hcb : c ≤ Φ b) :
      ∃ t ∈ Icc 0 b, Φ t = c ∧ ∀ s ∈ Ico 0 t, Φ s < c := by
    set A := Icc 0 b ∩ Φ ⁻¹' Ici c with hA
    have hAc : IsCompact A := (hΦc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      |> isCompact_Icc.of_isClosed_subset <| inter_subset_left
    have hAn : A.Nonempty := ⟨b, ⟨hb.1, le_rfl⟩, hcb⟩
    obtain ⟨ht, hle⟩ := hAc.isLeast_sInf hAn
    set t := sInf A
    have hlt (s : ℝ) (hs : s ∈ Ico 0 t) : Φ s < c := by
      by_contra! hs'
      exact hs.2.not_ge (hle ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hs'⟩)
    refine ⟨t, ht.1, le_antisymm ?_ ht.2, hlt⟩
    obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc ht.1.1
      (hΦc.mono (Icc_subset_Icc_right ht.1.2))
      (show c ∈ Icc (Φ 0) (Φ t) from ⟨by rw [hΦ0]; exact hc.le, ht.2⟩)
    rcases hs.2.eq_or_lt with h1 | h1
    · exact (h1 ▸ hsc).le
    · exact absurd hsc (hlt s ⟨hs.1, h1⟩).ne
  set c := min r (Φ b)
  have hc : 0 < c := lt_min hr hΦb
  have hcr : c ≤ r := min_le_left _ _
  have hck (k : ℕ) : 0 < c / 2 ^ k := by positivity
  have hck' (k : ℕ) : c / 2 ^ k ≤ c := div_le_self hc.le (one_le_pow₀ one_le_two)
  have hhalf (k : ℕ) : c / 2 ^ (k + 1) = c / 2 ^ k / 2 := by rw [pow_succ, div_div]
  choose t ht hΦt hlt using fun k : ℕ ↦ key (c / 2 ^ k) (hck k) ((hck' k).trans (min_le_right _ _))
  have hanti (k : ℕ) : t (k + 1) ≤ t k := by
    by_contra! h1
    have := hlt (k + 1) (t k) ⟨(ht k).1, h1⟩
    rw [hΦt k, hhalf] at this
    linarith [hck k]
  -- the time between two levels
  have hstep (k : ℕ) : c / 2 ^ (k + 1) ≤ κ (c / 2 ^ k) * (t k - t (k + 1)) := by
    have h1 (s : ℝ) (hs : s ∈ Icc 0 b) : IntervalIntegrable (fun s ↦ κ (f s)) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).2 (hint'.mono_set
        (Icc_subset_Icc_right hs.2))
    have h2 : Φ (t k) - Φ (t (k + 1)) = ∫ s in t (k + 1)..t k, κ (f s) :=
      intervalIntegral.integral_interval_sub_left (h1 _ (ht k)) (h1 _ (ht (k + 1)))
    rw [hΦt, hΦt, hhalf, sub_half, ← hhalf] at h2
    rw [h2]
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (hanti k)
      ((h1 _ (ht (k + 1))).symm.trans (h1 _ (ht k))) intervalIntegrable_const
      (g := fun _ ↦ κ (c / 2 ^ k)) fun s hs ↦ ?_).trans_eq ?_
    · have hs0 : s ∈ Icc 0 b := ⟨(ht (k + 1)).1.trans hs.1.le, hs.2.le.trans (ht k).2⟩
      have h3 : f s ≤ c / 2 ^ k := (hfΦ s hs0).trans (hlt k s ⟨hs0.1, hs.2⟩).le
      have h4 := hf0 s ⟨hs0.1, hs0.2.trans hb.2⟩
      exact hκ ⟨h4, h3.trans ((hck' k).trans hcr)⟩ ⟨(hck k).le, (hck' k).trans hcr⟩ h3
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hmeas : AEStronglyMeasurable (fun x ↦ (κ x)⁻¹) (volume.restrict (Ioc 0 r)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
      (hκ.mono Ioc_subset_Icc_self)).inv.aestronglyMeasurable
  -- the integral of `1 / κ` up to `c` is at most twice the time
  have hfin : ∫⁻ x in Ioc 0 c, ENNReal.ofReal (κ x)⁻¹ ≤ ENNReal.ofReal (2 * b) := by
    have hcov : Ioc 0 c ⊆ ⋃ k : ℕ, Ioc (c / 2 ^ (k + 1)) (c / 2 ^ k) := by
      intro x hx
      obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (one_le_div hx.1 |>.2 hx.2) one_lt_two
      refine mem_iUnion.2 ⟨k, ?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]; rwa [div_lt_iff₀ hx.1, mul_comm] at hk2
      · rw [le_div_iff₀ (by positivity)]; rwa [le_div_iff₀ hx.1, mul_comm] at hk1
    refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
    have hterm (k : ℕ) : ∫⁻ x in Ioc (c / 2 ^ (k + 1)) (c / 2 ^ k), ENNReal.ofReal (κ x)⁻¹
        ≤ ENNReal.ofReal (2 * (t (k + 1) - t (k + 2))) := by
      have hκ0 := hpos _ ⟨hck (k + 1), (hck' (k + 1)).trans hcr⟩
      calc ∫⁻ x in Ioc (c / 2 ^ (k + 1)) (c / 2 ^ k), ENNReal.ofReal (κ x)⁻¹
          ≤ ∫⁻ x in Ioc (c / 2 ^ (k + 1)) (c / 2 ^ k), ENNReal.ofReal (κ (c / 2 ^ (k + 1)))⁻¹ := by
            refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            exact inv_anti₀ hκ0 (hκ ⟨(hck _).le, (hck' _).trans hcr⟩
              ⟨((hck _).trans hx.1).le, hx.2.trans ((hck' k).trans hcr)⟩ hx.1.le)
        _ = ENNReal.ofReal ((κ (c / 2 ^ (k + 1)))⁻¹ * (c / 2 ^ (k + 1))) := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [hhalf]; ring
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_le_iff₀ hκ0]
            have := hstep (k + 1)
            rw [hhalf (k + 1)] at this
            linarith
    refine ENNReal.tsum_le_of_sum_range_le fun n ↦ (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by linarith [hanti (k + 1)], ← Finset.mul_sum,
      Finset.sum_range_sub' fun k ↦ t (k + 1)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(ht 1).2, (ht (n + 1)).1])
  refine hdiv ?_
  rw [← Ioc_union_Ioc_eq_Ioc hc.le hcr]
  refine IntegrableOn.union ⟨hmeas.mono_set (Ioc_subset_Ioc_right hcr), ?_⟩ ?_
  · refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_)
      (hfin.trans_lt ENNReal.ofReal_lt_top)
    exact Real.eNorm_of_nonneg (inv_nonneg.2 (hpos x ⟨hx.1, hx.2.trans hcr⟩).le)
  · have hκ0 := hpos c ⟨hc, hcr⟩
    refine Integrable.of_bound (hmeas.mono_set (Ioc_subset_Ioc_left hc.le)) (κ c)⁻¹
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ ?_))
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hpos x ⟨hc.trans hx.1, hx.2⟩).le)]
    exact inv_anti₀ hκ0 (hκ ⟨hc.le, hcr⟩ ⟨(hc.trans hx.1).le, hx.2⟩ hx.1.le)

/-- For `b > 0` the function `1 / (x (a - b log x))` is not integrable at `0`: it is the derivative
of `-log (a - b log x) / b`, which is unbounded there. -/
theorem not_integrableOn_inv_mul_sub_log {a b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ¬IntegrableOn (fun x ↦ (x * (a - b * Real.log x))⁻¹) (Ioc 0 r) := by
  have hlim : Tendsto (fun x ↦ a - b * Real.log x) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ a (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hb
      |> tendsto_neg_atBot_atTop.comp)
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ 0 < a - b * Real.log x :=
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (hlim.eventually_gt_atTop 0)
  have hd : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt (fun x ↦ Real.log (a - b * Real.log x))
      (-b * (x * (a - b * Real.log x))⁻¹) x := by
    filter_upwards [hev] with x hx
    refine ((((Real.hasDerivAt_log hx.1.ne').const_mul b).const_sub a).log hx.2.ne').congr_deriv ?_
    rw [mul_inv]; ring
  refine not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter (𝓝[>] (0 : ℝ))
    (Ioc_mem_nhdsGT hr) (hd.mono fun x hx ↦ hx.differentiableAt)
    (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp hlim)) ?_
  refine Asymptotics.IsBigO.congr' (Asymptotics.isBigO_const_mul_self (-b) _ _)
    (hd.mono fun x hx ↦ hx.deriv.symm) EventuallyEq.rfl

/-- Osgood's lemma for the modulus `x (a - b log x)` with `b > 0`. The modulus is nondecreasing only
near `0`, which is enough, so `f` needs no bound. -/
theorem eq_zero_of_le_integral_mul_sub_log {f : ℝ → ℝ} {a b T : ℝ} (hb : 0 < b)
    (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hint : IntegrableOn (fun s ↦ f s * (a - b * Real.log (f s))) (Ioc 0 T))
    (h : ∀ t ∈ Icc 0 T, f t ≤ ∫ s in (0)..t, f s * (a - b * Real.log (f s))) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  have hr := Real.exp_pos ((a - b) / b)
  have hlog {x : ℝ} (hx : x ∈ Ioc 0 (Real.exp ((a - b) / b))) : b ≤ a - b * Real.log x := by
    have := (Real.log_le_iff_le_exp hx.1).2 hx.2
    rw [le_div_iff₀ hb] at this
    linarith
  refine eq_zero_of_le_integral_of_not_integrableOn_inv (κ := fun x ↦ x * (a - b * Real.log x)) hr
    (fun x hx y hy hxy ↦ ?_) (fun x hx ↦ mul_pos hx.1 (hb.trans_le (hlog hx)))
    (not_integrableOn_inv_mul_sub_log hb hr) hf0 hint h
  dsimp only
  rcases hy.1.eq_or_lt with h0 | hy0
  · rw [show x = y by linarith [hx.1]]
  have hby := hlog ⟨hy0, hy.2⟩
  rcases hx.1.eq_or_lt with h0 | hx0
  · rw [← h0, zero_mul]; exact mul_nonneg hy0.le (hb.le.trans hby)
  -- `y log y - x log x ≤ (y - x) (1 + log y)`
  have h1 : x * (Real.log y - Real.log x) ≤ y - x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    calc x * Real.log (y / x) ≤ x * (y / x - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hx0.le
      _ = y - x := by field_simp
  have h2 := mul_le_mul_of_nonneg_left h1 hb.le
  have h3 := mul_le_mul_of_nonneg_left hby (sub_nonneg.2 hxy)
  linarith

end MathFinLib
