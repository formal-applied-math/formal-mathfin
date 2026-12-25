/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.SDE.VolterraEquation

/-!
# Convolution kernels with Hölder increments in `L²`

A kernel `K` on `[0, ∞)` is taken with an exponent `γ > 0` when it is measurable and for every `T`
there is `C` with

`∫₀ʰ K² ≤ C h^γ` and `∫₀ᵀ (K(r + h) - K(r))² dr ≤ C h^γ` for all `h ≤ T`.

These are the two bounds that the increments of `t ↦ ∫₀ᵗ K(t - s) dB_s` need in mean square. The
kernel may be singular at `0`. For a kernel that is nonnegative and nonincreasing on `(0, ∞)` the
second bound follows from the first. So the fractional kernel `t^(H - 1/2)`, `0 < H ≤ 1/2`, has
the exponent `γ = 2 H`; the case `H = 1/2` is the constant kernel `1`.

## Main definitions

* `IsVolterraKernel K γ`: the two bounds.

## Main results

* `IsVolterraKernel.of_antitoneOn`: for a nonnegative nonincreasing kernel the bound near `0` is
  enough.
* `isVolterraKernel_rpow`: the fractional kernel, and `integral_sq_rpow_kernel` its mass.
* `IsVolterraKernel.integrableOn_sq`: the kernel is square integrable on every `(0, T]`.

## References

* [E. Abi Jaber, M. Larsson and S. Pulido, *Affine Volterra processes*][AbiJaberLarssonPulido2019],
  Assumption 2.5 and Example 2.3

## Tags

convolution kernel, fractional kernel, singular kernel, rough volatility, MSC 45D05, MSC 60G22
-/

@[expose] public section

noncomputable section

namespace MathFinLib.FilteredIto

open MeasureTheory Set
open MathFinLib.ItoIntegralL2 (timeMeasure measurePreserving_add_left_timeMeasure
  setIntegral_timeMeasure_Ioc_eq_intervalIntegral)
open scoped NNReal ENNReal

/-- **A convolution kernel with Hölder increments in `L²`**, of exponent `γ`: on every `[0, T]` the
mass of `K²` on `(0, h]`, and the mean square distance on `(0, T]` of `K` from its translate by
`h`, are at most `C h^γ`. -/
structure IsVolterraKernel (K : ℝ≥0 → ℝ) (γ : ℝ) : Prop where
  /-- The kernel is measurable. -/
  measurable : Measurable K
  /-- The exponent is positive. -/
  pos : 0 < γ
  /-- The two bounds, with one constant for each horizon. -/
  bound : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ h ≤ T,
    ∫⁻ r in Ioc 0 h, ‖K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ ∧
    ∫⁻ r in Ioc 0 T, ‖K (r + h) - K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ

namespace IsVolterraKernel

variable {K : ℝ≥0 → ℝ} {γ : ℝ}

/-- The mass of `K²` on `(0, T]` is finite. -/
theorem lintegral_sq_ne_top (hK : IsVolterraKernel K γ) (T : ℝ≥0) :
    ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure ≠ ∞ := by
  obtain ⟨C, hC⟩ := hK.bound T
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hK.pos.le ENNReal.coe_ne_top)) (hC T le_rfl).1

/-- The kernel is square integrable on every `(0, T]`. -/
theorem integrableOn_sq (hK : IsVolterraKernel K γ) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ K s ^ 2) (Ioc 0 T) timeMeasure := by
  refine ⟨(hK.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
  have h (r : ℝ≥0) : ‖K r ^ 2‖ₑ = ‖K r‖ₑ ^ 2 := by rw [pow_two, eNorm_mul, ← pow_two]
  simp only [HasFiniteIntegral, h]
  exact (hK.lintegral_sq_ne_top T).lt_top

/-- **For a nonincreasing kernel the bound near zero is enough.** Let `K` be measurable,
nonnegative and nonincreasing on `(0, ∞)`, with `∫₀ʰ K² ≤ C h^γ` for `h ≤ T`, for every `T`. -/
theorem of_antitoneOn (hKm : Measurable K) (h0 : ∀ r, 0 < r → 0 ≤ K r)
    (ha : AntitoneOn K (Ioi 0)) (hγ : 0 < γ)
    (h : ∀ T : ℝ≥0, ∃ C : ℝ≥0, ∀ h ≤ T,
      ∫⁻ r in Ioc 0 h, ‖K r‖ₑ ^ 2 ∂timeMeasure ≤ C * (h : ℝ≥0∞) ^ γ) :
    IsVolterraKernel K γ := by
  refine ⟨hKm, hγ, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := h T
  refine ⟨C, fun d hd ↦ ⟨hC d hd, le_trans ?_ (hC d hd)⟩⟩
  have hm : Measurable fun r ↦ ‖K r‖ₑ ^ 2 := hKm.eNorm.pow_const 2
  set B := ∫⁻ r in Ioc d (d + T), ‖K r‖ₑ ^ 2 ∂timeMeasure with hB
  have hBfin : B ≠ ∞ := by
    obtain ⟨C', hC'⟩ := h (d + T)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hγ.le ENNReal.coe_ne_top))
      ((lintegral_mono_set (Ioc_subset_Ioc_left zero_le)).trans (hC' _ le_rfl))
  have hshift : ∫⁻ r in Ioc 0 T, ‖K (d + r)‖ₑ ^ 2 ∂timeMeasure = B :=
    (measurePreserving_add_left_timeMeasure d T).lintegral_comp hm
  have hpt : ∫⁻ r in Ioc 0 T, (‖K (r + d) - K r‖ₑ ^ 2 + ‖K (d + r)‖ₑ ^ 2) ∂timeMeasure
      ≤ ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure := by
    refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
    have hrd : 0 < r + d := hr.1.trans_le le_self_add
    have h1 : K (r + d) ≤ K r := ha hr.1 hrd le_self_add
    have h2 : 0 ≤ K (r + d) := h0 _ hrd
    have hsq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]
    rw [add_comm d r, hsq, hsq, hsq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]
  have hsplit : ∫⁻ r in Ioc 0 T, ‖K r‖ₑ ^ 2 ∂timeMeasure
      ≤ ∫⁻ r in Ioc 0 d, ‖K r‖ₑ ^ 2 ∂timeMeasure + B := by
    refine le_trans (lintegral_mono_set fun r hr ↦ ?_) (lintegral_union_le _ _ _)
    rcases le_or_gt r d with h | h
    · exact Or.inl ⟨hr.1, h⟩
    · exact Or.inr ⟨h, hr.2.trans le_add_self⟩
  rw [lintegral_add_right (fun r ↦ ‖K (r + d) - K r‖ₑ ^ 2)
    (g := fun r ↦ ‖K (d + r)‖ₑ ^ 2) (hm.comp (measurable_const_add d)), hshift] at hpt
  exact (ENNReal.add_le_add_iff_right hBfin).1 (hpt.trans hsplit)

end IsVolterraKernel

/-- The mass of the squared fractional kernel on `(0, h]`, for `H > 0`. -/
theorem integral_sq_rpow_kernel {H : ℝ} (hH : 0 < H) (h : ℝ≥0) :
    ∫ r in Ioc 0 h, ((r : ℝ) ^ (H - 1 / 2)) ^ 2 ∂timeMeasure = (h : ℝ) ^ (2 * H) / (2 * H) := by
  have h1 : ∫ r in Ioc 0 h, ((r : ℝ) ^ (H - 1 / 2)) ^ 2 ∂timeMeasure
      = ∫ r in Ioc 0 h, (r : ℝ) ^ (2 * H - 1) ∂timeMeasure := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr0 : (0 : ℝ) < r := NNReal.coe_pos.2 hr.1
    rw [← Real.rpow_natCast ((r : ℝ) ^ (H - 1 / 2)) 2, ← Real.rpow_mul hr0.le]
    congr 1
    push_cast
    ring
  rw [h1, setIntegral_timeMeasure_Ioc_eq_intervalIntegral (zero_le (a := h))
    (fun x ↦ x ^ (2 * H - 1)), integral_rpow (Or.inl (by linarith)), NNReal.coe_zero,
    show 2 * H - 1 + 1 = 2 * H by ring, Real.zero_rpow (by positivity), sub_zero]

/-- **The fractional kernel** `t^(H - 1/2)` has Hölder increments in `L²` of exponent `2 H`, for
`0 < H ≤ 1/2`. -/
theorem isVolterraKernel_rpow {H : ℝ} (hH : 0 < H) (hH2 : H ≤ 1 / 2) :
    IsVolterraKernel (fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2)) (2 * H) := by
  have hm : Measurable fun t : ℝ≥0 ↦ (t : ℝ) ^ (H - 1 / 2) := by fun_prop
  refine IsVolterraKernel.of_antitoneOn hm (fun r _ ↦ Real.rpow_nonneg r.2 _)
    (fun a ha b _ hab ↦ Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.2 ha)
      (NNReal.coe_le_coe.2 hab) (by linarith)) (by linarith) fun _ ↦ ?_
  refine ⟨(2 * H)⁻¹.toNNReal, fun h _ ↦ le_of_eq ?_⟩
  have hsq (r : ℝ≥0) : ‖(r : ℝ) ^ (H - 1 / 2)‖ₑ ^ 2
      = ENNReal.ofReal (((r : ℝ) ^ (H - 1 / 2)) ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hint : IntegrableOn (fun r : ℝ≥0 ↦ ((r : ℝ) ^ (H - 1 / 2)) ^ 2) (Ioc 0 h) timeMeasure := by
    simpa only [one_mul] using integrableOn_sq_rpow_kernel hH 1 h
  simp only [hsq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    integral_sq_rpow_kernel hH h, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg h) (by linarith : (0 : ℝ) ≤ 2 * H),
    ENNReal.ofReal_coe_nnreal]
  rfl

end MathFinLib.FilteredIto
