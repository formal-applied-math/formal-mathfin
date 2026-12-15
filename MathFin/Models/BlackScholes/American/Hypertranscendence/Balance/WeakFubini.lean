/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Balance.Data
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Fubini step for the weighted balance identity

For `k > 0`, `T > 0` and `d ≤ L`, suppose that for every log-spot `x` the time derivative of
`canonicalPrice k h x` integrates over `[0, T]` to its increment, and that the
`Real.exp (-s * t)`-weighted identity for the intrinsic premium holds on `[0, T]`. This module
integrates these one-dimensional identities over the strip `[d, L] × [0, T]` with the weight
`Real.exp (-l * x)` and exchanges the order of integration. The time derivative of the price is
nonnegative, so the first identity gives integrability of the balance density on the strip with
no bound on derivatives near `t = 0`.

## Main results

* `weak_fubini`: under the two pointwise identities, `balanceDensity k h l · t` is interval
  integrable on `[d, L]` for almost every `t ∈ (0, T]`, the weighted time integrand is interval
  integrable on `[0, T]`, and its integral equals
  `Real.exp (-s * T) * balanceMass k h l d L T - balanceMass k h l d L 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

American put, free boundary, Fubini, weak formulation, balance identity, MSC 35R35, MSC 91G20,
JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Stopping MeasureTheory Set

/-- Integrating the weighted one-dimensional identity over a finite
strip. Nonnegativity converts the unweighted identity into the norm
estimate for Fubini, without a bound on derivatives near maturity zero. -/
theorem weak_fubini {k h T d L : ℝ} (hk : 0 < k) (hT : 0 < T) (hd : d ≤ L) (l s : ℝ)
    (hu : ∀ x : ℝ, (∫ t in (0:ℝ)..T, deriv (fun u => canonicalPrice k h x u.toNNReal) t) =
      canonicalPrice k h x T.toNNReal - canonicalPrice k h x (Real.toNNReal 0))
    (hw : ∀ x : ℝ, (∫ t in (0:ℝ)..T, Real.exp (-s*t) *
      (deriv (fun u => canonicalPrice k h x u.toNNReal) t -
        s * canonicalIntrinsicPremium k h x t)) =
      Real.exp (-s*T) * canonicalIntrinsicPremium k h x T - canonicalIntrinsicPremium k h x 0) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T),
      IntervalIntegrable (fun x => balanceDensity k h l x t) volume d L) ∧
    IntervalIntegrable (fun t => Real.exp (-s*t) *
      ((∫ x in d..L, balanceDensity k h l x t) - s * balanceMass k h l d L t)) volume 0 T ∧
    (∫ t in (0:ℝ)..T, Real.exp (-s*t) *
      ((∫ x in d..L, balanceDensity k h l x t) - s * balanceMass k h l d L t)) =
      Real.exp (-s*T) * balanceMass k h l d L T - balanceMass k h l d L 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc d L)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let D := balanceDensity k h l
  let M := fun x t => Real.exp (-l*x) * canonicalIntrinsicPremium k h x t
  let w := fun t : ℝ => Real.exp (-s*t)
  have hp : Continuous (Function.uncurry fun (x t : ℝ) => canonicalPrice k h x t.toNNReal) :=
    canonicalPrice_clamped_continuous hk.le
  have hM : Continuous (Function.uncurry M) :=
    (show Continuous (fun z : ℝ × ℝ => Real.exp (-l*z.1)) by fun_prop).mul
      (canonicalIntrinsicPremium_continuous hk.le)
  have hMi (t : ℝ) : Integrable (fun x => M x t) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp
      ((hM.comp (Continuous.prodMk_left t)).intervalIntegrable d L)
  have hDp : Integrable (Function.uncurry D) (μ.prod ν) := by
    have hmeas : Measurable (Function.uncurry D) :=
      (show Measurable (fun z : ℝ × ℝ => Real.exp (-l*z.1)) by fun_prop).mul
        (measurable_deriv_with_param hp)
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · refine Filter.Eventually.of_forall fun x => ?_
      have hmono : Monotone (fun s : ℝ => canonicalPrice k h x s.toNNReal) := fun a b hab =>
        canonicalPrice_monotone_time hk.le x (Real.toNNReal_mono hab)
      have hi : Integrable (deriv (fun s => canonicalPrice k h x s.toNNReal)) ν :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
          (hmono.monotoneOn _).intervalIntegrable_deriv
      exact hi.const_mul (Real.exp (-l*x))
    · have hnorm (x : ℝ) : (∫ t, ‖Function.uncurry D (x,t)‖ ∂ν) =
          Real.exp (-l*x) * (canonicalPrice k h x T.toNNReal -
            canonicalPrice k h x (Real.toNNReal 0)) := by
        have hnn (t : ℝ) : ‖Function.uncurry D (x,t)‖ = D x t :=
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (canonicalPrice_time_deriv_nonneg hk.le x t))
        simp_rw [hnn]
        unfold D balanceDensity ν
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le, hu]
      simp_rw [hnorm]
      have hc : Continuous (fun x => Real.exp (-l*x) *
          (canonicalPrice k h x T.toNNReal - canonicalPrice k h x (Real.toNNReal 0))) :=
        (show Continuous (fun x : ℝ => Real.exp (-l*x)) by fun_prop).mul
          ((hp.comp (Continuous.prodMk_left T)).sub (hp.comp (Continuous.prodMk_left 0)))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp (hc.intervalIntegrable d L)
  have hDa : ∀ᵐ t ∂ν, Integrable (fun x => D x t) μ := hDp.prod_left_ae
  refine ⟨hDa.mono fun _ ht => (intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mpr ht, ?_⟩
  have hMp : Integrable (Function.uncurry M) (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict]
    exact (hM.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := d) (b := L)).prod (isCompact_Icc (a := (0 : ℝ)) (b := T)))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  let F := fun x t => w t * (D x t - s * M x t)
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    have hc : Continuous w := by unfold w; fun_prop
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
      hc.continuousOn
    have hb : ∀ᵐ z ∂μ.prod ν, ‖w z.2‖ ≤ B := by
      unfold μ ν
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
      exact hB z.2 (Ioc_subset_Icc_self hz.2)
    exact (hDp.sub (hMp.const_mul s)).bdd_mul
      (hc.comp continuous_snd).aestronglyMeasurable hb
  have hx (x : ℝ) : (∫ t, F x t ∂ν) = w T * M x T - M x 0 := by
    calc
      _ = ∫ t in (0:ℝ)..T, Real.exp (-l*x) * (Real.exp (-s*t) *
            (deriv (fun u => canonicalPrice k h x u.toNNReal) t -
              s * canonicalIntrinsicPremium k h x t)) := by
        rw [intervalIntegral.integral_of_le hT.le]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun t => ?_
        unfold F D balanceDensity M w
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, hw]
        unfold M w
        ring
  have he : (fun t => ∫ x, F x t ∂μ) =ᵐ[ν]
      (fun t => w t * ((∫ x, D x t ∂μ) - s * ∫ x, M x t ∂μ)) := by
    filter_upwards [hDa] with t ht
    unfold F
    rw [integral_const_mul, integral_sub ht ((hMi t).const_mul s), integral_const_mul]
  unfold balanceMass
  simp_rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hd]
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
    exact hF.integral_prod_right.congr he
  change (∫ t, w t * ((∫ x, D x t ∂μ) - s * ∫ x, M x t ∂μ) ∂ν) =
    w T * (∫ x, M x T ∂μ) - ∫ x, M x 0 ∂μ
  calc
    _ = ∫ t, ∫ x, F x t ∂μ ∂ν := integral_congr_ae he.symm
    _ = ∫ x, ∫ t, F x t ∂ν ∂μ := (integral_integral_swap (f := F) hF).symm
    _ = _ := by
      simp_rw [hx]
      rw [integral_sub ((hMi T).const_mul (w T)) (hMi 0), integral_const_mul]

end MathFin.BlackScholes.AmericanPut.Hyper
