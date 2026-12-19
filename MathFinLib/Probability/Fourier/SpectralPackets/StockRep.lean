/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.SpectralPackets.SpectrumConv

/-!
# Exponential increments of Laplace representations

The series `s ∑ m ≥ 1, w^{*m} / m!` of convolution powers represents `s (exp f - 1)` when `w`
represents `f`. The cutoff `ρ > 0` makes the series locally finite, and the factorials give
absolute convergence in every exponentially weighted `L¹` space of `w`.

## Main definitions

* `stockDensity s w`: the density `s ∑' m, w^{*m} / m!`, starting at `m = 1`.

## Main results

* `Spectrum.stockPower`: convolution powers of a spectrum are spectra.
* `stockPower_below`: `w^{*m}` vanishes below `m ρ`.
* `stockDensity_eq_sum`: below `(n + 1) ρ` the series is the finite sum up to `n`.
* `stockPower_lap`: the Laplace transform of `w^{*m}` is `(twoSidedLaplace w) ^ m`.
* `stockDensity_rep`: if `w` represents `f` and `g = s (exp f - 1)` on a tail, then
  `stockDensity s w` represents `g`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, convolution power, exponential series, spectral density,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped Convolution

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
open Filter MeasureTheory Set
open scoped Topology ENNReal
noncomputable section

variable {T ρ t : ℝ} {w v f g : ℝ → ℂ}

theorem Spectrum.stockPower (hρ : 0 < ρ) (hw : Spectrum T ρ w) (m : ℕ) :
    Spectrum T ρ (convolutionPower w m) := by
  match m with
  | 0 =>
    rw [convolutionPower]
    refine ⟨continuous_const, fun _ _ => rfl, fun t _ => ?_⟩
    rw [show exponentialTilt t 0 = 0 from funext (fun x => by simp [exponentialTilt])]
    exact integrable_zero _ _ _
  | 1 => exact hw
  | m+2 =>
    rw [convolutionPower]
    exact Spectrum.conv hρ (stockPower hρ hw (m+1)) hw

theorem stockPower_below (hw : ∀ x < ρ, w x = 0) (m : ℕ) :
    ∀ x < (m:ℝ)*ρ, convolutionPower w m x = 0 := by
  intro x hx
  match m with
  | 0 => rfl
  | 1 => exact hw x (by simpa using hx)
  | m+2 =>
    rw [convolutionPower, MeasureTheory.convolution_def]
    apply integral_eq_zero_of_ae
    filter_upwards with u
    change convolutionPower w (m+1) u * w (x-u) = 0
    by_cases hu : u < ((m+1:ℕ):ℝ)*ρ
    · rw [stockPower_below hw (m+1) u hu, zero_mul]
    · push_cast at hx hu
      rw [hw _ (by linarith : x-u < ρ), mul_zero]

/-- The rate density for the exponential minus its constant term. -/
def stockDensity (s : ℂ) (w : ℝ → ℂ) (x : ℝ) : ℂ :=
  s * ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * convolutionPower w m x

theorem stockDensity_eq_sum (hρ : 0 < ρ) (hw : ∀ x < ρ, w x = 0) (s : ℂ)
    (n : ℕ) {x : ℝ} (hx : x < n*ρ+ρ) :
    stockDensity s w x =
      s * ∑ m ∈ Finset.Icc 1 n, (m.factorial : ℂ)⁻¹ * convolutionPower w m x := by
  unfold stockDensity
  congr 1
  apply tsum_eq_sum
  intro m hm
  by_cases h : m = 0
  · simp [h, convolutionPower]
  have hmn : n+1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hmn) hρ.le
  rw [stockPower_below hw m x (by push_cast at hh; linarith), mul_zero]

theorem stockDensity_cont (hρ : 0 < ρ) (hw : Spectrum T ρ w) (s : ℂ) :
    Continuous (stockDensity s w) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt (x/ρ)
  have hx : x < (n:ℝ)*ρ+ρ := by linarith [(div_lt_iff₀ hρ).mp hn]
  have hc : Continuous (fun z => s *
      ∑ m ∈ Finset.Icc 1 n, (m.factorial : ℂ)⁻¹ * convolutionPower w m z) :=
    continuous_const.mul (continuous_finsetSum _ fun m _ =>
      continuous_const.mul (hw.stockPower hρ m).cont)
  apply hc.continuousAt.congr
  filter_upwards [eventually_lt_nhds hx] with z hz
  exact (stockDensity_eq_sum hρ hw.below s n hz).symm

/-- Young's bound for the `L¹` norm of the convolution of two integrable complex functions. -/
theorem integral_norm_convolution_le (hw : Integrable w) (hv : Integrable v) :
    (∫ x, ‖(w ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x‖) ≤ (∫ x, ‖w x‖) * ∫ x, ‖v x‖ := by
  have hc : Integrable ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) :=
    hw.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hv
  refine (integral_mono hc.norm
    (hw.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hv.norm) ?_).trans_eq
      (integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hw.norm hv.norm)
  intro x
  change ‖(w ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x‖ ≤ ∫ u, ‖w u‖ * ‖v (x-u)‖
  simpa only [norm_mul, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply'] using
    (norm_integral_le_integral_norm (fun u => w u * v (x-u)))

private theorem stockPower_L1_le (hρ : 0 < ρ) (hw : Spectrum T ρ w) (ht : T < t) (m : ℕ) :
    (∫ x, ‖exponentialTilt t (convolutionPower w m) x‖) ≤ (∫ x, ‖exponentialTilt t w x‖) ^ m := by
  match m with
  | 0 => simp [convolutionPower, exponentialTilt]
  | 1 => simp [convolutionPower]
  | m+2 =>
    rw [convolutionPower, tilt_conv, pow_succ]
    exact (integral_norm_convolution_le ((hw.stockPower hρ (m+1)).int t ht) (hw.int t ht)).trans
      (mul_le_mul_of_nonneg_right (stockPower_L1_le hρ hw ht (m+1))
        (integral_nonneg fun _ => norm_nonneg _))

theorem stockPower_lap (hρ : 0 < ρ) (hw : Spectrum T ρ w) (ht : T < t)
    (m : ℕ) (hm : 0 < m) :
    (∫ x, exponentialTilt t (convolutionPower w m) x) = (twoSidedLaplace w t) ^ m := by
  match m with
  | 0 => omega
  | 1 => rw [pow_one]; rfl
  | m+2 =>
    rw [convolutionPower, tilt_conv, pow_succ]
    change (∫ x, convolution (exponentialTilt t (convolutionPower w (m+1))) (exponentialTilt t w)
      (ContinuousLinearMap.mul ℂ ℂ) volume x) = _
    rw [integral_convolution _ ((hw.stockPower hρ (m+1)).int t ht) (hw.int t ht),
      stockPower_lap hρ hw ht (m+1) (by omega)]
    rfl

private def stockTerm (t : ℝ) (w : ℝ → ℂ) (m : ℕ) (x : ℝ) :=
  (m.factorial : ℂ)⁻¹ * exponentialTilt t (convolutionPower w m) x

private theorem stockTerm_int (hρ : 0 < ρ) (hw : Spectrum T ρ w) (ht : T < t) (m : ℕ) :
    Integrable (stockTerm t w m) :=
  ((hw.stockPower hρ m).int t ht).const_mul _

private theorem stockTerm_sum (hρ : 0 < ρ) (hw : Spectrum T ρ w) (ht : T < t) :
    Summable fun m => ∫ x, ‖stockTerm t w m x‖ := by
  refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) ?_
    (Real.summable_pow_div_factorial (∫ x, ‖exponentialTilt t w x‖))
  intro m
  simp only [stockTerm, norm_mul, norm_inv, Complex.norm_natCast, integral_const_mul]
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (stockPower_L1_le hρ hw ht m) (by positivity)

private theorem stockTerm_tsum_int (hρ : 0 < ρ) (hw : Spectrum T ρ w) (ht : T < t) :
    Integrable (fun x => ∑' m, stockTerm t w m x) := by
  let F := stockTerm t w
  have hi : ∀ i, Integrable (F i) := stockTerm_int hρ hw ht
  have hs : Summable (fun i => ∫ x, ‖F i x‖) := stockTerm_sum hρ hw ht
  refine ⟨AEStronglyMeasurable.tsum (fun m => (hi m).1), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) ?_
  rw [lintegral_tsum (f := fun i x => ‖F i x‖ₑ) fun i => (hi i).1.enorm]
  have hh (i : ℕ) : ∫⁻ x, ‖F i x‖ₑ = ‖∫ x, ‖F i x‖‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi i),
      Real.eNorm_of_nonneg (integral_nonneg (fun x => norm_nonneg (F i x)))]
  rw [funext hh]
  exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2
    (NNReal.summable_coe.1 hs.abs))

private theorem stockTerm_tsum_lap (hρ : 0 < ρ) (hw : Spectrum T ρ w) (ht : T < t) :
    (∫ x, ∑' m, stockTerm t w m x) = Complex.exp (twoSidedLaplace w t) - 1 := by
  have he := (NormedSpace.expSeries_div_hasSum_exp (twoSidedLaplace w t)).sub
    (hasSum_ite_eq (0:ℕ) (1:ℂ))
  rw [Complex.exp_eq_exp_ℂ, ← he.tsum_eq,
    ← integral_tsum_of_summable_integral_norm (stockTerm_int hρ hw ht) (stockTerm_sum hρ hw ht)]
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  · simp [hm, stockTerm, convolutionPower, exponentialTilt]
  · unfold stockTerm
    rw [integral_const_mul, stockPower_lap hρ hw ht m (Nat.pos_of_ne_zero hm),
      ite_eq_right hm, sub_zero, div_eq_mul_inv, mul_comm]

private theorem stockDensity_tilt (t : ℝ) (w : ℝ → ℂ) (s : ℂ) :
    exponentialTilt t (stockDensity s w) = fun x => s * ∑' m, stockTerm t w m x := by
  funext x
  rw [exponentialTilt, stockDensity, mul_left_comm, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro m
  rw [stockTerm, exponentialTilt, mul_left_comm]

theorem stockDensity_rep (hρ : 0 < ρ) (hw : Rep T ρ f w) {s : ℂ}
    (he : ∀ᶠ t in atTop, g t = s * (Complex.exp (f t) - 1)) :
    Rep T ρ g (stockDensity s w) := by
  refine ⟨⟨stockDensity_cont hρ hw.toSpectrum s, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [stockDensity_eq_sum hρ hw.below s 0 (by simpa using hx)]
    simp
  · intro t ht
    rw [stockDensity_tilt]
    exact (stockTerm_tsum_int hρ hw.toSpectrum ht).const_mul _
  · filter_upwards [he, hw.tail, eventually_gt_atTop T] with t hg hf ht
    rw [hg, hf]
    change _ = ∫ x, exponentialTilt t (stockDensity s w) x
    rw [stockDensity_tilt, integral_const_mul, stockTerm_tsum_lap hρ hw.toSpectrum ht]

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
