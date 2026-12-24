/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.TranslationContinuity
public import MathFinLib.Probability.Laws.ChoquetDeny
public import MathFinLib.Probability.Laws.RenewalEquation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The key renewal theorem for a law with a density

Let `ν` be a probability law on `[0, ∞)` with a density and a finite mean, let `z` be bounded and
integrable with `z → 0` at infinity, and let `Z` be a measurable solution of
`Z t = z t + ∫_{[0,t]} Z (t − y) ν(dy)` that is bounded on bounded intervals. Then
`Z t → (∫₀^∞ z) / (∫ y ν(dy))`. A directly Riemann integrable `z` is bounded, integrable and
tends to zero, so every Borel measurable one is covered. The solution is unique
(`hasSum_integral_convPow_of_renewal`).

The proof has four steps. The tail identity `∫₀ᵗ (W − W ∗ ν) = ∫₀ᵗ W (t − y) ν(y, ∞) dy` bounds
the integral of `|Z|` over windows of fixed width. Splitting the density into a bounded part and a
part of mass below `1/2` then bounds `Z`. The function `Z − z = Z ∗ ν` is uniformly continuous by
continuity of translation in `L¹`, so its translates along a sequence have limits, which are
harmonic for `ν` and therefore constant by Choquet–Deny. The tail identity finds the constant.

## Main results

* `MathFinLib.tendsto_of_renewal`: the key renewal theorem.

## References

* [W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II][Feller1971],
  Ch. XI
* [S. Asmussen and H. Albrecher, *Ruin Probabilities*][AsmussenAlbrecher2010]

## Tags

key renewal theorem, renewal equation, Choquet–Deny theorem, MSC 60G50
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- **The key renewal theorem for a law with a density.** Let `ν` be a probability law on `[0, ∞)`
that is absolutely continuous and has a finite mean, let `z` be measurable, bounded, integrable
on `(0, ∞)` and tend to `0` at infinity, and let `Z`, measurable and bounded on every `[0, T]`,
solve
`Z t = z t + ∫_{[0,t]} Z (t − y) ν(dy)` for `t ≥ 0`. Then
`Z t → (∫₀^∞ z x dx) / (∫ y ν(dy))`. -/
theorem tendsto_of_renewal {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hac : ν ≪ volume) (hmean : Integrable id ν) {z Z : ℝ → ℝ} (hz : Measurable z)
    (hzb : ∃ C, ∀ t, 0 ≤ t → |z t| ≤ C) (hzi : IntegrableOn z (Ioi 0))
    (hz0 : Tendsto z atTop (𝓝 0)) (hZ : Measurable Z)
    (hZb : ∀ T, ∃ B, ∀ t ∈ Icc 0 T, |Z t| ≤ B)
    (heq : ∀ t, 0 ≤ t → Z t = z t + ∫ y in Icc 0 t, Z (t - y) ∂ν) :
    Tendsto Z atTop (𝓝 ((∫ x in Ioi 0, z x) / ∫ y, y ∂ν)) := by
  have : NullSingletonClass ν := ⟨fun x ↦ hac (measure_singleton x)⟩
  have h0 : ∀ᵐ y ∂ν, 0 ≤ y := by rw [ae_iff]; simpa only [not_le, Iio_def] using hν
  -- extend by zero to the negatives
  set z' : ℝ → ℝ := (Ici 0).indicator z with hz'def
  set Z' : ℝ → ℝ := (Ici 0).indicator Z with hZ'def
  have hz' : Measurable z' := hz.indicator measurableSet_Ici
  have hZ' : Measurable Z' := hZ.indicator measurableSet_Ici
  have hZ'0 (s : ℝ) (hs : s < 0) : Z' s = 0 := indicator_of_notMem (notMem_Ici.2 hs) _
  have hZ'b (T : ℝ) : ∃ B, ∀ s ≤ T, |Z' s| ≤ B := by
    obtain ⟨B, hB⟩ := hZb T
    refine ⟨max B 0, fun s hs ↦ ?_⟩
    by_cases h : 0 ≤ s
    · rw [hZ'def, indicator_of_mem (mem_Ici.2 h)]; exact (hB s ⟨h, hs⟩).trans (le_max_left _ _)
    · rw [hZ'0 s (not_le.1 h), abs_zero]; exact le_max_right _ _
  have heq' (s : ℝ) : Z' s = z' s + ∫ y, Z' (s - y) ∂ν := by
    rcases lt_or_ge s 0 with hs | hs
    · rw [hZ'0 s hs, hz'def, indicator_of_notMem (notMem_Ici.2 hs), integral_eq_zero_of_ae,
        add_zero]
      exact h0.mono fun y hy ↦ hZ'0 _ (by linarith)
    · rw [hz'def, hZ'def, ← setIntegral_Icc_comp_const_sub hν, indicator_of_mem (mem_Ici.2 hs),
        indicator_of_mem (mem_Ici.2 hs)]
      exact heq s hs
  obtain ⟨C, hC⟩ := hzb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
  have hz'C (s : ℝ) : |z' s| ≤ C := by
    by_cases h : 0 ≤ s
    · rw [hz'def, indicator_of_mem (mem_Ici.2 h)]; exact hC s h
    · rw [hz'def, indicator_of_notMem (mt mem_Ici.1 h), abs_zero]; exact hC0
  have hz'i : Integrable z' := by
    rw [hz'def, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact hzi
  have hz'0 : Tendsto z' atTop (𝓝 0) := hz0.congr' <| (eventually_ge_atTop 0).mono fun s hs ↦
    (indicator_of_mem (mem_Ici.2 hs) z).symm
  have hint (W : ℝ → ℝ) (hW : Measurable W) (hWb : ∀ T, ∃ B, ∀ s ≤ T, |W s| ≤ B) (a b : ℝ) :
      IntervalIntegrable W volume a b := by
    obtain ⟨B, hB⟩ := hWb (max a b)
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ B) intervalIntegrable_const
      hW.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs ↦ hB s hs.2)
  -- the tail of `ν`
  set G : ℝ → ℝ := fun r ↦ ν.real (Ioi r) with hG
  have hGanti : Antitone G := fun a b hab ↦ measureReal_mono (Ioi_subset_Ioi hab)
  have hGm : Measurable G := hGanti.measurable
  have hGi : IntegrableOn G (Ioi 0) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    have h := lintegral_eq_lintegral_meas_lt ν h0 aemeasurable_id
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    have hG' : (fun r ↦ ENNReal.ofReal (G r)) = fun r ↦ ν {y | r < id y} :=
      funext fun r ↦ ofReal_measureReal
    rw [hG']
    refine h.symm.trans_lt ?_
    exact (hasFiniteIntegral_iff_ofReal h0).1 hmean.hasFiniteIntegral
  have hGint : ∫ r in Ioi 0, G r = ∫ y, y ∂ν :=
    (Integrable.integral_eq_integral_meas_lt hmean h0).symm
  obtain ⟨δ, hδ, hGδ⟩ : ∃ δ > 0, 0 < G δ := by
    have h1 : ν (Ioi 0) = 1 := by
      have h2 : (Ioi (0 : ℝ)) =ᵐ[ν] univ := by
        refine eventuallyEqSet_univ.2 ?_
        filter_upwards [h0, compl_mem_ae_iff.2 (measure_singleton (μ := ν) (0 : ℝ))] with y hy h
        exact lt_of_le_of_ne hy (Ne.symm h)
      rw [measure_congr h2, measure_univ]
    have h3 : ⋃ n : ℕ, Ioi (1 / (n + 1 : ℝ)) = Ioi 0 := by
      ext y
      simp only [mem_iUnion, mem_Ioi]
      exact ⟨fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn, fun h ↦ exists_nat_one_div_lt h⟩
    have h4 : ¬∀ n : ℕ, ν (Ioi (1 / (n + 1 : ℝ))) = 0 := fun h ↦ by
      rw [← measure_iUnion_null_iff, h3, h1] at h
      exact one_ne_zero h
    obtain ⟨n, hn⟩ := not_forall.1 h4
    exact ⟨_, by positivity, ENNReal.toReal_pos hn (measure_ne_top _ _)⟩
  -- integrals of `|Z|` over windows are bounded
  set W : ℝ → ℝ := fun s ↦ |Z' s| with hWdef
  have hWm : Measurable W := continuous_abs.measurable.comp hZ'
  have hWb (T : ℝ) : ∃ B, ∀ s ≤ T, |W s| ≤ B := by
    simpa only [hWdef, abs_abs] using hZ'b T
  have hW0 (s : ℝ) (hs : s < 0) : W s = 0 := by simp only [hWdef, hZ'0 s hs, abs_zero]
  have hWnn (s : ℝ) : 0 ≤ W s := abs_nonneg _
  set M := ∫ s, |z' s| with hM
  have htail (t : ℝ) (ht : 0 ≤ t) : ∫ r in (0)..t, W (t - r) * G r ≤ M := by
    rw [← integral_sub_integral_comp_sub hν hWm hW0 hWb ht]
    have hle (s : ℝ) : W s - ∫ y, W (s - y) ∂ν ≤ |z' s| := by
      have h1 := integrable_comp_const_sub hν hZ' hZ'b s
      have h2 : W s ≤ |z' s| + ∫ y, W (s - y) ∂ν := by
        simp only [hWdef]
        rw [heq' s]
        exact (abs_add_le _ _).trans (add_le_add le_rfl abs_integral_le_integral_abs)
      linarith
    have hWc : IntervalIntegrable (fun s ↦ ∫ y, W (s - y) ∂ν) volume 0 t := by
      obtain ⟨B, hB⟩ := hWb t
      have hsm : StronglyMeasurable fun s ↦ ∫ y, W (s - y) ∂ν :=
        (hWm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
      refine IntervalIntegrable.mono_fun' (g := fun _ ↦ B) intervalIntegrable_const
        hsm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs ↦ ?_)
      rw [uIoc_of_le ht] at hs
      refine (norm_integral_le_of_norm_le_const (C := B) (h0.mono fun y hy ↦ ?_)).trans_eq
        (by rw [probReal_univ, mul_one])
      rw [Real.norm_of_nonneg (hWnn _)]
      exact (le_abs_self _).trans (hB (s - y) (by linarith [hs.2]))
    calc ∫ s in (0)..t, (W s - ∫ y, W (s - y) ∂ν) ≤ ∫ s in (0)..t, |z' s| :=
          intervalIntegral.integral_mono_on ht ((hint W hWm hWb 0 t).sub hWc)
            hz'i.abs.intervalIntegrable fun s _ ↦ hle s
      _ ≤ M := by
          rw [intervalIntegral.integral_of_le ht]
          exact setIntegral_le_integral hz'i.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hwin (t : ℝ) (ht : 0 ≤ t) : ∫ s in (t - δ)..t, W s ≤ M / G δ := by
    rw [le_div_iff₀ hGδ]
    have hWt (a b : ℝ) : IntervalIntegrable (fun r ↦ W (t - r)) volume a b := by
      simpa using (hint W hWm hWb (t - a) (t - b)).comp_sub_left t
    have hGt (a b : ℝ) : IntervalIntegrable (fun r ↦ W (t - r) * G r) volume a b := by
      refine IntervalIntegrable.mono_fun' (g := fun r ↦ W (t - r)) (hWt a b)
        ((hWm.comp (measurable_const_sub t)).mul hGm).aestronglyMeasurable
        (ae_of_all _ fun r ↦ ?_)
      change ‖W (t - r) * G r‖ ≤ W (t - r)
      rw [Real.norm_of_nonneg (mul_nonneg (hWnn _) measureReal_nonneg)]
      exact mul_le_of_le_one_right (hWnn _) measureReal_le_one
    have h1 : ∫ s in (t - δ)..t, W s = ∫ r in (0)..δ, W (t - r) := by
      rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    have h2 : (∫ r in (0)..δ, W (t - r)) * G δ ≤ ∫ r in (0)..δ, W (t - r) * G r := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on hδ.le ((hWt _ _).mul_const _) (hGt _ _)
        fun r hr ↦ mul_le_mul_of_nonneg_left (hGanti hr.2) (hWnn _)
    have h3 : ∫ r in (0)..δ, W (t - r) * G r ≤ M := by
      have hnn (r : ℝ) : 0 ≤ W (t - r) * G r := mul_nonneg (hWnn _) measureReal_nonneg
      rcases le_total δ t with hδt | htδ
      · refine le_trans ?_ (htail t ht)
        exact intervalIntegral.integral_mono_interval le_rfl hδ.le hδt
          (ae_of_all _ hnn) (hGt _ _)
      · have h4 : ∫ r in t..δ, W (t - r) * G r = 0 := by
          refine intervalIntegral.integral_zero_ae (ae_of_all _ fun r hr ↦ ?_)
          rw [uIoc_of_le htδ] at hr
          rw [hW0 _ (by linarith [hr.1]), zero_mul]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hGt 0 t) (hGt t δ), h4, add_zero]
        exact htail t ht
    rw [h1]
    exact h2.trans h3
  set K := M / G δ with hK
  have hK0 : 0 ≤ K := div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hGδ.le
  have hwins (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : ∫ s in (t - n * δ)..t, W s ≤ n * K := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      have h1 : ∫ s in (t - (n + 1 : ℕ) * δ)..t, W s
          = (∫ s in (t - δ - n * δ)..(t - δ), W s) + ∫ s in (t - δ)..t, W s := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hint W hWm hWb _ _)
          (hint W hWm hWb _ _)]
        congr 1
        push_cast; ring
      have h2 : ∫ s in (t - δ - n * δ)..(t - δ), W s ≤ n * K := by
        rcases le_total 0 (t - δ) with h | h
        · exact ih _ h
        · have : ∫ s in (t - δ - n * δ)..(t - δ), W s = 0 := by
            refine intervalIntegral.integral_zero_ae ?_
            filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))]
              with s hs hs'
            have : (n : ℝ) * δ ≥ 0 := by positivity
            rw [uIoc_of_le (by linarith)] at hs'
            exact hW0 s (lt_of_le_of_ne (hs'.2.trans h) hs)
          rw [this]; positivity
      rw [h1]
      push_cast
      rw [add_mul, one_mul]
      exact add_le_add h2 (hwin t ht)
  -- the density, split into a bounded part and a small part
  set f : ℝ → ℝ := fun x ↦ (ν.rnDeriv volume x).toReal with hf
  have hfm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfnn (x : ℝ) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hfi : Integrable f := Measure.integrable_toReal_rnDeriv
  have hfν (g : ℝ → ℝ) : ∫ y, g y ∂ν = ∫ y, f y * g y := by
    rw [← integral_rnDeriv_smul hac]; rfl
  have hfneg : ∀ᵐ x, x < 0 → f x = 0 := by
    have h : ∫⁻ x in Iio 0, ν.rnDeriv volume x = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac, hν]
    refine (ae_restrict_iff' measurableSet_Iio).1 ?_
    filter_upwards [(lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _)).1 h] with x hx
    simp only [hf, hx, Pi.zero_apply, ENNReal.toReal_zero]
  set f₁ : ℕ → ℝ → ℝ := fun n ↦ (Iic (n : ℝ)).indicator fun x ↦ min (f x) n with hf₁
  have hf₁m (n : ℕ) : Measurable (f₁ n) := (hfm.min measurable_const).indicator measurableSet_Iic
  have hf₁le (n : ℕ) (x : ℝ) : 0 ≤ f₁ n x ∧ f₁ n x ≤ f x ∧ f₁ n x ≤ n := by
    by_cases h : x ∈ Iic (n : ℝ)
    · simp only [hf₁, indicator_of_mem h]
      exact ⟨le_min (hfnn x) n.cast_nonneg, min_le_left _ _, min_le_right _ _⟩
    · simp only [hf₁, indicator_of_notMem h]
      exact ⟨le_rfl, hfnn x, n.cast_nonneg⟩
  have hf₁i (n : ℕ) : Integrable (f₁ n) :=
    hfi.mono' (hf₁m n).aestronglyMeasurable <| ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hf₁le n x).1]; exact (hf₁le n x).2.1
  have hsmall : ∃ n : ℕ, ∫ x, (f x - f₁ n x) < 1 / 2 := by
    have h : Tendsto (fun n : ℕ ↦ ∫ x, (f x - f₁ n x)) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence f
        (fun n ↦ (hfm.sub (hf₁m n)).aestronglyMeasurable) hfi (fun n ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
      · rw [Real.norm_of_nonneg (sub_nonneg.2 (hf₁le n x).2.1)]
        linarith [(hf₁le n x).1]
      · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max x (f x))] with n hn
        simp only [hf₁, indicator_of_mem (mem_Iic.2 ((le_max_left _ _).trans hn)),
          min_eq_left ((le_max_right _ _).trans hn), sub_self]
    rw [integral_zero] at h
    exact (h.eventually_lt_const (by norm_num)).exists
  obtain ⟨n, hn⟩ := hsmall
  -- `Z` is bounded
  obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) / δ)
  have hnm : (n : ℝ) ≤ m * δ := (div_le_iff₀ hδ).1 hm
  set A := C + n * (m * K) with hA
  have hbound (t : ℝ) : |Z' t| ≤ 2 * A := by
    rcases lt_or_ge t 0 with ht | ht
    · rw [hZ'0 t ht, abs_zero]; positivity
    obtain ⟨B, hB⟩ := hZ'b t
    set S := sSup ((fun s ↦ |Z' s|) '' Iic t) with hS
    have hbdd : BddAbove ((fun s ↦ |Z' s|) '' Iic t) :=
      ⟨B, by rintro _ ⟨s, hs, rfl⟩; exact hB s hs⟩
    have hle (s : ℝ) (hs : s ≤ t) : |Z' s| ≤ S := le_csSup hbdd ⟨s, hs, rfl⟩
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hle t le_rfl)
    have hstep (s : ℝ) (hs : s ≤ t) : |Z' s| ≤ A + S / 2 := by
      rcases lt_or_ge s 0 with hs0 | hs0
      · rw [hZ'0 s hs0, abs_zero]; positivity
      have hi := integrable_comp_const_sub hν hZ' hZ'b s
      have hi' : Integrable fun y ↦ f y * Z' (s - y) := by
        have := (integrable_rnDeriv_smul_iff (μ := ν) (ν := volume)
          (f := fun y ↦ Z' (s - y)) hac).2 hi
        simpa only [smul_eq_mul, hf] using this
      -- the part of the density that is bounded
      have h1i : Integrable fun y ↦ f₁ n y * W (s - y) := by
        refine hi'.norm.mono' ((hf₁m n).mul (hWm.comp (measurable_const_sub s))
          ).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hf₁le n y).1 (hWnn _)), norm_mul,
          Real.norm_of_nonneg (hfnn y), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hf₁le n y).2.1 (abs_nonneg _)
      have h1 : ∫ y, f₁ n y * W (s - y) ≤ n * (m * K) := by
        have hsupp : ∫ y, f₁ n y * W (s - y)
            ≤ ∫ y, (Ioc (s - m * δ) s).indicator (fun r ↦ (n : ℝ) * W r) (s - y) := by
          have hir : Integrable ((Ioc (s - m * δ) s).indicator fun r ↦ (n : ℝ) * W r) := by
            rw [integrable_indicator_iff measurableSet_Ioc]
            exact ((hint W hWm hWb (s - m * δ) s).1).const_mul _
          refine integral_mono_ae h1i (hir.comp_sub_left s) ?_
          filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (m * δ : ℝ)),
            hfneg] with y hy hfy
          by_cases hy1 : 0 ≤ y ∧ y < m * δ
          · rw [indicator_of_mem (show s - y ∈ Ioc (s - m * δ) s from
              ⟨by linarith [hy1.2], by linarith [hy1.1]⟩)]
            exact mul_le_mul_of_nonneg_right (hf₁le n y).2.2 (hWnn _)
          · have hzero : f₁ n y * W (s - y) = 0 := by
              rcases lt_or_ge y 0 with hy0 | hy0
              · rw [show f₁ n y = 0 from le_antisymm ((hf₁le n y).2.1.trans_eq (hfy hy0))
                  (hf₁le n y).1, zero_mul]
              · have : (n : ℝ) < y := lt_of_le_of_lt hnm
                  (lt_of_le_of_ne (not_lt.1 fun h ↦ hy1 ⟨hy0, h⟩) (Ne.symm hy))
                simp only [hf₁, indicator_of_notMem (notMem_Iic.2 this), zero_mul]
            rw [hzero]
            exact indicator_nonneg (fun r _ ↦ mul_nonneg n.cast_nonneg (hWnn r)) _
        refine hsupp.trans ?_
        rw [integral_sub_left_eq_self ((Ioc (s - m * δ) s).indicator fun r ↦ (n : ℝ) * W r) volume,
          integral_indicator measurableSet_Ioc, integral_const_mul,
          ← intervalIntegral.integral_of_le
            (sub_le_self s (mul_nonneg m.cast_nonneg hδ.le))]
        exact mul_le_mul_of_nonneg_left (hwins m s hs0) n.cast_nonneg
      -- the small part
      have h2 : ∫ y, (f y - f₁ n y) * W (s - y) ≤ S / 2 := by
        have h2i : Integrable fun y ↦ (f y - f₁ n y) * S := (hfi.sub (hf₁i n)).mul_const _
        refine (integral_mono_of_nonneg (ae_of_all _ fun y ↦
          mul_nonneg (sub_nonneg.2 (hf₁le n y).2.1) (hWnn _)) h2i ?_).trans ?_
        · filter_upwards [hfneg] with y hfy
          rcases lt_or_ge y 0 with hy0 | hy0
          · rw [show f₁ n y = 0 from le_antisymm ((hf₁le n y).2.1.trans_eq (hfy hy0))
              (hf₁le n y).1, hfy hy0, sub_zero, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hle _ (by linarith)) (sub_nonneg.2 (hf₁le n y).2.1)
        · rw [integral_mul_const]
          nlinarith [mul_le_mul_of_nonneg_right hn.le hS0]
      have hsplit : ∫ y, W (s - y) ∂ν
          = (∫ y, f₁ n y * W (s - y)) + ∫ y, (f y - f₁ n y) * W (s - y) := by
        have h2i : Integrable fun y ↦ (f y - f₁ n y) * W (s - y) := by
          refine (hi'.norm.sub h1i).congr (ae_of_all _ fun y ↦ ?_)
          simp only [Pi.sub_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hfnn y), hWdef,
            sub_mul]
        rw [hfν, ← integral_add h1i h2i]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have h3 : |Z' s| ≤ |z' s| + ∫ y, W (s - y) ∂ν := by
        rw [heq' s]
        exact (abs_add_le _ _).trans (add_le_add le_rfl abs_integral_le_integral_abs)
      rw [hsplit] at h3
      linarith [hz'C s]
    have : S ≤ A + S / 2 := csSup_le ⟨_, ⟨t, mem_Iic.2 le_rfl, rfl⟩⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact hstep s hs)
    exact (hle t le_rfl).trans (by linarith)
  -- `Z − z` is the convolution of `Z` with the density, hence uniformly continuous
  set h : ℝ → ℝ := fun t ↦ ∫ y, Z' (t - y) ∂ν with hhdef
  have hZh (t : ℝ) : Z' t = z' t + h t := heq' t
  have hhb (t : ℝ) : |h t| ≤ 2 * A := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 2 * A) (ae_of_all _ fun y ↦ ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    exact hbound _
  have hhconv (t : ℝ) : h t = ∫ s, f (t - s) * Z' s := by
    simp only [hhdef, hfν]
    rw [← integral_sub_left_eq_self (fun s ↦ f (t - s) * Z' s) volume t]
    simp only [sub_sub_cancel]
  have hmul (t : ℝ) : Integrable fun s ↦ f (t - s) * Z' s :=
    (hfi.comp_sub_left t).mul_bdd (c := 2 * A) hZ'.aestronglyMeasurable
      (ae_of_all _ fun s ↦ hbound s)
  have hdiff (t d : ℝ) : |h (t + d) - h t| ≤ 2 * A * ∫ x, |f (x + d) - f x| := by
    have hi : Integrable fun x ↦ |f (x + d) - f x| := ((hfi.comp_add_right d).sub hfi).abs
    rw [hhconv, hhconv, ← integral_sub (hmul _) (hmul _), ← Real.norm_eq_abs,
      ← integral_sub_left_eq_self (fun x ↦ |f (x + d) - f x|) volume t, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi.comp_sub_left t).const_mul _) (ae_of_all _ fun s ↦ ?_)
    rw [← sub_mul, norm_mul, mul_comm, sub_add_eq_add_sub]
    exact mul_le_mul_of_nonneg_right (hbound s) (abs_nonneg _)
  have hhuc : UniformContinuous h := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    have hlim : Tendsto (fun d ↦ 2 * A * ∫ x, |f (x + d) - f x|) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_integral_abs_comp_add_sub hfi).const_mul (2 * A)
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually_lt_const hε)
    refine ⟨η, hη, fun {a b} hab ↦ ?_⟩
    have := (hdiff b (a - b)).trans_lt (hη' (y := a - b) (by simpa [Real.dist_eq] using hab))
    simpa only [add_sub_cancel, Real.dist_eq] using this
  -- along every sequence a subsequence of translates converges, to a constant
  have hGpos : 0 < ∫ y, y ∂ν := by
    rw [← hGint]
    refine lt_of_lt_of_le (mul_pos hδ hGδ) ?_
    calc δ * G δ = ∫ _ in Ioc 0 δ, G δ := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hδ.le, sub_zero, smul_eq_mul]
      _ ≤ ∫ r in Ioc 0 δ, G r :=
          setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
            (hGi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr ↦ hGanti hr.2
      _ ≤ ∫ r in Ioi 0, G r := setIntegral_mono_set hGi
          (ae_of_all _ fun _ ↦ measureReal_nonneg) (ae_of_all _ fun _ h ↦ Ioc_subset_Ioi_self h)
  refine tendsto_of_subseq_tendsto fun u hu ↦ ?_
  let v : ℕ → ℚ → Icc (-(2 * A)) (2 * A) := fun n q ↦ ⟨h (u n + q), abs_le.1 (hhb _)⟩
  obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_univ.tendsto_subseq (x := v) fun _ ↦ mem_univ _
  set T : ℕ → ℝ := fun n ↦ u (φ n) with hTdef
  have hT : Tendsto T atTop atTop := hu.comp hφ.tendsto_atTop
  have hcauchy (x : ℝ) : CauchySeq fun n ↦ h (T n + x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1 hhuc (ε / 3) (by positivity)
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Rat.denseRange_cast x η hη
    have hq' : CauchySeq fun n ↦ h (T n + q) :=
      ((continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.1 ha q)).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hq' (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hx (k : ℕ) : dist (h (T k + x)) (h (T k + q)) < ε / 3 :=
      hη' (by rwa [dist_add_left])
    have := dist_triangle4 (h (T m + x)) (h (T m + q)) (h (T n + q)) (h (T n + x))
    rw [dist_comm (h (T n + q))] at this
    linarith [hx m, hx n, hN m hm n hn]
  choose H hH using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hHuc : UniformContinuous H := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1 hhuc (ε / 2) (by positivity)
    refine ⟨η, hη, fun {x y} hxy ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    exact le_of_tendsto' ((hH x).dist (hH y)) fun n ↦ (hη' (by rwa [dist_add_left])).le
  have hHb (x : ℝ) : |H x| ≤ 2 * A := le_of_tendsto' (hH x).abs fun n ↦ hhb _
  have hz'T (x : ℝ) : Tendsto (fun n ↦ z' (T n + x)) atTop (𝓝 0) :=
    hz'0.comp (tendsto_atTop_add_const_right _ x hT)
  have hHharm (x : ℝ) : H x = ∫ y, H (x - y) ∂ν := by
    refine tendsto_nhds_unique (hH x) ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * A)
      (fun n ↦ (hZ'.comp (measurable_const_sub _)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun y ↦ hbound _) (ae_of_all _ fun y ↦ ?_)
    have := (hz'T (x - y)).add (hH (x - y))
    rw [zero_add] at this
    refine this.congr fun n ↦ ?_
    rw [hZh, add_sub_assoc]
  have hconst (x : ℝ) : H x = H 0 :=
    choquet_deny hHuc hHb hHharm (dense_closure_support_of_nullSingletonClass ν) x 0
  -- the tail identity finds the constant
  have hid (t : ℝ) (ht : 0 ≤ t) : ∫ s in (0)..t, z' s = ∫ r in (0)..t, Z' (t - r) * G r := by
    rw [← integral_sub_integral_comp_sub hν hZ' hZ'0 hZ'b ht]
    exact intervalIntegral.integral_congr fun s _ ↦ eq_sub_of_add_eq (hZh s).symm
  have hlhs : Tendsto (fun n ↦ ∫ s in (0)..(T n), z' s) atTop (𝓝 (∫ x in Ioi 0, z x)) := by
    have : ∫ x in Ioi 0, z x = ∫ x in Ioi 0, z' x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
        (indicator_of_mem (mem_Ici.2 (le_of_lt hx)) z).symm
    rw [this]
    exact intervalIntegral_tendsto_integral_Ioi 0 hz'i.integrableOn hT
  have hrhs : Tendsto (fun n ↦ ∫ r in (0)..(T n), Z' (T n - r) * G r) atTop
      (𝓝 (∫ r in Ioi 0, H 0 * G r)) := by
    have h1 : Tendsto (fun n ↦ ∫ r in Ioi 0, (Iic (T n)).indicator
        (fun r ↦ Z' (T n - r) * G r) r) atTop (𝓝 (∫ r in Ioi 0, H 0 * G r)) := by
      refine tendsto_integral_of_dominated_convergence (fun r ↦ 2 * A * G r)
        (fun n ↦ (((hZ'.comp (measurable_const_sub _)).mul hGm).indicator
          measurableSet_Iic).aestronglyMeasurable) (hGi.const_mul _)
        (fun n ↦ ae_of_all _ fun r ↦ ?_) (ae_of_all _ fun r ↦ ?_)
      · refine (norm_indicator_le_norm_self (fun r ↦ Z' (T n - r) * G r) r).trans ?_
        rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ G r from measureReal_nonneg)]
        exact mul_le_mul_of_nonneg_right (hbound _) measureReal_nonneg
      · have h2 : Tendsto (fun n ↦ Z' (T n - r) * G r) atTop (𝓝 (H 0 * G r)) := by
          have := (hz'T (-r)).add (hH (-r))
          rw [zero_add, hconst] at this
          refine (this.congr fun n ↦ ?_).mul_const _
          rw [hZh, sub_eq_add_neg]
        refine h2.congr' ?_
        filter_upwards [hT.eventually_ge_atTop r] with n hn
        rw [indicator_of_mem (mem_Iic.2 hn)]
    refine h1.congr' ?_
    filter_upwards [hT.eventually_ge_atTop 0] with n hn
    rw [intervalIntegral.integral_of_le hn, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic]
  have hC' : ∫ x in Ioi 0, z x = H 0 * ∫ y, y ∂ν := by
    rw [← hGint, ← integral_const_mul]
    refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
    filter_upwards [hT.eventually_ge_atTop 0] with n hn using (hid _ hn).symm
  refine ⟨φ, ?_⟩
  have hlim := (hz'T 0).add (hH 0)
  rw [zero_add] at hlim
  rw [hC', mul_div_assoc, div_self hGpos.ne', mul_one]
  refine hlim.congr' ?_
  filter_upwards [hT.eventually_ge_atTop 0] with n hn
  rw [← hZh, add_zero, hZ'def, indicator_of_mem (mem_Ici.2 hn)]

end MathFinLib
