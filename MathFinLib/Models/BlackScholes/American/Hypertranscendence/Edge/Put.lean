/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.Tauberian.Data
public import MathFinLib.Models.BlackScholes.American.LateMaturity.SharpUpper
public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Balance.PickBoundary

/-!
# The edge hypotheses for the canonical log gap

For the canonical put with `k > 0` and `h ≥ 0`, let `f` be the log gap of the exercise boundary
above its perpetual level and `ρ = speed k h ^ 2`. This module checks the hypotheses of the edge
Tauberian argument for the scaled ray `exp (ρ t) f t`: `f` is measurable, antitone and
nonnegative on `(0, ∞)`, the scaled ray is integrable and bounded by `C / (1 + t⁺)^(3/2)`,
its Laplace transform near `0⁺` is the first sheet evaluated at `√x`, and the first sheet is
analytic at `√z` whenever `0 ≤ Re z < ρ`.

## Main results

* `edge_put_bounds`: measurability, monotonicity, sign, the envelope bound and integrability.
* `edge_put_match`: for small `x > 0`, the Laplace transform of the scaled ray is
  `firstSheet k h (balanceEntire k h) (√x)`.
* `edge_put_analytic`: the first sheet is analytic at `√z` for `0 ≤ Re z < speed k h ^ 2`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]
## Tags

American put, exercise boundary, Laplace transform, Tauberian theorem, MSC 35R35, MSC 44A10,
MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.BlackScholes.AmericanPut.Stopping

namespace MathFinLib.BlackScholes.AmericanPut.Hyper
open Filter MeasureTheory Set Geometry Stopping
open scoped Topology

variable {k h : ℝ}

private theorem edge_signal_integrable {ρ C : ℝ} {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ t : ℝ, edgeWeight t * ‖edgeSignal ρ f t‖ ≤ C) :
    Integrable (edgeSignal ρ f) := by
  have edge_weight_integrable :
      IntegrableOn (fun t : ℝ => (1 + t) ^ (-(3/2 : ℝ))) (Ioi 0) := by
    have ht := ((measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ))
      |>.integrableOn_comp_preimage (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding).mpr
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) (by norm_num : (0:ℝ) < 1))
    have he : (fun x : ℝ => 1 + x) ⁻¹' Ioi 1 = Ioi 0 := by ext x; simp
    rw [he] at ht
    exact ht
  have hu : Measurable (edgeSignal ρ f) := by
    unfold edgeSignal
    apply Measurable.ite measurableSet_Ioi _ measurable_const
    exact Complex.measurable_ofReal.comp
      (((measurable_const.mul measurable_id').exp).mul hm)
  have hg := ((integrable_indicator_iff measurableSet_Ioi).mpr edge_weight_integrable).const_mul C
  apply hg.mono' hu.aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 0 < t
  · rw [indicator_of_mem (mem_Ioi.mpr ht), Real.rpow_neg (by linarith : 0 ≤ 1+t),
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1+t) (3/2))]
    simpa only [edgeWeight, rayWeight, max_eq_left ht.le, mul_comm] using hb t
  · simp [edgeSignal, ht]

/-- The log gap `f` is measurable, antitone and nonnegative on `(0, ∞)`, and its scaled ray
`exp (ρ t) f t` is integrable and bounded by `C / (1 + t⁺)^(3/2)` for some `C`. The bound comes
from the Gaussian upper estimate for the log gap. -/
theorem edge_put_bounds (hk : 0 < k) (hh : 0 ≤ h) :
    let f := realLogGap k h
    let ρ := speed k h ^ 2
    Measurable f ∧ AntitoneOn f (Ioi 0) ∧ (∀ t, 0 < t → 0 ≤ f t) ∧
      (∃ C : ℝ, ∀ t, edgeWeight t * ‖edgeSignal ρ f t‖ ≤ C) ∧
      Integrable (edgeSignal ρ f) := by
  intro f ρ
  have hm : Measurable f :=
    (canonicalStockBoundary_antitone (h := h) hk.le).measurable.log.sub measurable_const
  have ha : AntitoneOn f (Ioi 0) := by
    intro x _ y hy hxy
    exact sub_le_sub_right (Real.log_le_log ((floor_pos hk h).trans_le (stock_floor hk hh hy))
      (canonicalStockBoundary_antitone hk.le hxy)) _
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ f t := (sub_pos.mpr (log_floor_strict hk hh ht)).le
  let C := upperCoeff (speed k h) ((k-h-1)/2) (perpetualExponent k h) (Real.log (floorBoundary k h))
  have hb (t : ℝ) : edgeWeight t * ‖edgeSignal ρ f t‖ ≤ |C| := by
    by_cases ht : 0 < t
    · have ht' : 0 < 1 + t := by linarith
      rw [edgeSignal, ite_eq_left ht, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hn t ht)), edgeWeight,
        rayWeight, max_eq_left ht.le, Real.rpow_def_of_pos ht']
      have hs : f t ≤ C * tailScale (speed k h) t :=
        canonicalLogBoundary_gap_le_upperCoeff_tailScale hk hh ht
      calc
        _ ≤ Real.exp (Real.log (1+t) * (3/2)) *
            (Real.exp (ρ*t) * (C * tailScale (speed k h) t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
            (Real.exp_pos _).le
        _ = C := by
          rw [tailScale, mul_left_comm (Real.exp (ρ*t)) C, mul_left_comm _ C,
            ← Real.exp_add, ← Real.exp_add]
          unfold ρ
          ring_nf
          simp
        _ ≤ |C| := le_abs_self C
    · simp [edgeSignal, ht]
  exact ⟨hm, ha, hn, ⟨_, hb⟩, edge_signal_integrable hm hb⟩

/-- On the positive ray the weight used in edge inversion is just a
translation of the log gap's transform parameter. -/
private theorem edge_put_translate (k h : ℝ) (z : ℂ) :
    twoSidedLaplace (edgeSignal (speed k h ^ 2) (realLogGap k h)) z =
      rateTransform 0 (logGap k h) ((speed k h : ℂ) ^ 2 - z) := by
  unfold twoSidedLaplace rateTransform
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  by_cases ht : 0 < t
  · simp only [indicator_of_mem (mem_Ioi.mpr ht), rateKernel, edgeSignal, ite_eq_left ht,
      realLogGap, logGap, maturityLogBoundary, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_pow, Complex.ofReal_sub]
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  · simp [ht, edgeSignal]

/-- For small real `x > 0`, the Laplace transform of the scaled log gap equals the first sheet
at `√x`: the real germ of the physical transform at the spectral edge. -/
theorem edge_put_match (hk : 0 < k) (hh : 0 ≤ h) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,
      twoSidedLaplace (edgeSignal (speed k h ^ 2) (realLogGap k h)) x =
        firstSheet k h (balanceEntire k h) (Complex.sqrt x) := by
  have hv := speed_pos hk h
  have hu := eventually_lt_nhds (pow_pos hv 2)
  filter_upwards [self_mem_nhdsWithin, hu.filter_mono nhdsWithin_le_nhds] with x hx hx'
  have hp : 0 < x := hx
  rw [edge_put_translate, Complex.sqrt_of_nonneg (by exact_mod_cast hp.le), Complex.ofReal_re,
    firstSheet_eq_real hk hh (balanceEntire_masterIdentity hk hh) (Real.sqrt_pos.mpr hp)
      ((Real.sqrt_lt' hv).mpr hx'), ← Complex.ofReal_pow (Real.sqrt x), Real.sq_sqrt hp.le]

/-- The first sheet is analytic at `√z` whenever `0 ≤ Re z < speed k h ^ 2`. -/
theorem edge_put_analytic (hk : 0 < k) (hh : 0 ≤ h) (z : ℂ)
    (hz : 0 ≤ z.re) (hu : z.re < speed k h ^ 2) :
    AnalyticAt ℂ (firstSheet k h (balanceEntire k h)) (Complex.sqrt z) := by
  have he : (pickRate k h (Complex.sqrt z)).re = speed k h ^ 2 - z.re := by
    rw [pickRate, Complex.sqrt, Complex.cpow_ofNat_inv_pow, ← Complex.ofReal_pow,
      Complex.sub_re, Complex.ofReal_re]
  apply pick_sheet_analytic hk hh
  · intro hzero
    rw [hzero, Complex.zero_re] at he
    linarith
  · linarith

end MathFinLib.BlackScholes.AmericanPut.Hyper
