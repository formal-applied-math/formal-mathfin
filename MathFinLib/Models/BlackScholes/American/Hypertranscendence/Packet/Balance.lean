/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Models.BlackScholes.American.Hypertranscendence.Packet.First

/-!
# Localization of the exact transform identity on every higher band

Let `w` be a rate density for the canonical logarithmic gap (`Rep T (speed k h ^ 2) (logGap k h)
w`). On the band around `n * speed k h ^ 2`, `n ≥ 2`, the continued transform identity holds
exactly at the points `x - e i`, `e > 0`. Testing against a smooth compactly supported function
and letting `e → 0⁺` gives the localized balance law `Law k h n w`.

## Main definitions

* `sample e x`: the complex point `x - e i`.
* `moment k h D w m`: the `m`-th power term of the continued transform, weighted by `mult k h m`.

## Main results

* `exact_eq`: the transform identity at `sample e x` for `x` in the `n`-th band.
* `rhs_wave`: the tested right-hand side is rapidly decreasing.
* `integral_eq`: the tested form of `exact_eq`.
* `rep_law`: for `0 < k`, `0 ≤ h` and `n ≥ 2`, a rate density of the logarithmic gap satisfies
  `Law k h n w`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, Fourier localization, boundary trace, exercise boundary, hypertranscendence,
MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff FourierTransform
noncomputable section

variable {k h T D : ℝ} {n : ℕ} {w χ : ℝ → ℂ} {A : ℂ} {a : PowerSeries ℂ}

/-- The complex point `x - e i`. -/
def sample (e x : ℝ) : ℂ := x - e * Complex.I

@[simp] theorem sample_re (e x : ℝ) : (sample e x).re = x := by simp [sample]
@[simp] theorem sample_im (e x : ℝ) : (sample e x).im = -e := by simp [sample]
@[simp] theorem sample_zero (x : ℝ) : sample 0 x = x := by simp [sample]

/-- The `m`-th power term `mult k h m z * sheetM (logGap k h ^ m) (convolutionPower w m) D z`
of the continued transform identity. -/
def moment (k h D : ℝ) (w : ℝ → ℂ) (m : ℕ) (z : ℂ) :=
  mult k h m z * sheetM (logGap k h ^ m) (convolutionPower w m) D z

theorem mult_one (k h : ℝ) (z : ℂ) : mult k h 1 z = 1 := by
  simp [mult, recurrenceCoeff, weight]

theorem exact_eq (hk:0<k) (hh:0≤h) (hn:2≤n)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w)
    (hD:T<D) (hD0:0<D) (ht:∀ t : ℝ,D≤t → logGap k h t = twoSidedLaplace w t)
    {e x : ℝ} (he:0<e) (hx:x ∈ spectralBand (speed k h ^2) n) :
    moment k h D w 1 (sample e x) +
      ∑ m ∈ Finset.Icc 2 n, moment k h D w m (sample e x) = rhs k h n (sample e x) := by
  have hn' : 1 ≤ n := by omega
  let d := packetSheet hk hh hn' hw hD hD0 ht
  have hz : (sample e x).im < 0 := by simpa
  have hu : sample e x ∈ d.U := by
    exact ⟨hz,by rw [sample_re];exact (band_bounds (pow_pos (speed_pos hk h) 2) hn hx).2⟩
  have hj := d.trace_eq hk hh hn' (balanceEntire_masterIdentity hk hh) hu
  rw [moment,mult_one,one_mul]
  simp only [moment,rhs,mult,lower_eq k h hz]
  exact hj

private theorem branch_analytic (k h : ℝ) {e x : ℝ} (hx:speed k h ^ 2 < x) :
    AnalyticAt ℂ (lowerRate k h) (sample e x) := by
  have hs : sample e x - (speed k h : ℂ)^2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re,← Complex.ofReal_pow,Complex.ofReal_re,sample_re]
    exact sub_pos.mpr hx
  exact analyticAt_const.add (analyticAt_const.mul
    ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hs))

private theorem rhs_slide (hk:0<k) (hh:0≤h) (hn:2≤n)
    {x : ℝ} (hx:x ∈ spectralBand (speed k h ^2) n) (e:ℝ) :
    AnalyticAt ℂ (rhs k h n) (sample e x) := by
  obtain ⟨hlo,hhi⟩ := band_bounds (pow_pos (speed_pos hk h) 2) hn hx
  have hr := branch_analytic (e:=e) k h hlo
  have hs : AnalyticAt ℂ (fun z => balanceEntire k h (lowerRate k h z)) (sample e x) :=
    (balanceEntire_analytic k h _ (mem_univ _)).comp hr
  have he : sample e x ≠ 0 := fun h0 => ((sq_nonneg _).trans_lt hlo).ne'
    (by simpa using congrArg Complex.re h0)
  exact (hs.div analyticAt_id he).sub (logGapRemainder_analyticOnNhd hk hh (negativeRootMagnitude
    k h) n
    analyticAt_id hr (by simpa using hhi))

theorem rhs_wave (hk:0<k) (hh:0≤h) (hn:2≤n)
    (hc:Test (spectralBand (speed k h ^ 2) n) χ) :
    rapid (fun x:ℝ => rhs k h n x) χ := by
  apply regular_wave hc
  intro x hx
  have ht := rhs_slide hk hh hn hx 0
  rw [sample_zero] at ht
  exact (ht.contDiffAt.restrict_scalars ℝ).comp x Complex.ofRealCLM.contDiff.contDiffAt

theorem rhs_trace (hk:0<k) (hh:0≤h) (hn:2≤n)
    (hc:Test (spectralBand (speed k h ^ 2) n) χ) (y:ℝ) :
    Tendsto (fun e:ℝ => ∫ x:ℝ, phase y x * χ x * rhs k h n (sample e x))
      (𝓝[>] 0) (𝓝 (windowFourier (fun x:ℝ => rhs k h n x) χ y)) := by
  have ha : Continuous (fun p:ℝ×ℝ => sample p.1 p.2) := by unfold sample; fun_prop
  have ht := trace_limit (H:=fun p => rhs k h n (sample p.1 p.2)) hc
    (fun e _ x hx => (rhs_slide hk hh hn hx e).continuousAt.comp_continuousWithinAt
      (x:=(e,x)) (f:=fun p:ℝ×ℝ => sample p.1 p.2) ha.continuousWithinAt) y
  simpa only [sample_zero] using ht

theorem moment_int (hk:0<k) (hh:0≤h) (hn:2≤n)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w) (hD:T<D) (hD0:0<D)
    (hc:Test (spectralBand (speed k h ^ 2) n) χ)
    {e:ℝ} (he:0<e) (y:ℝ) (m:ℕ) :
    Integrable (fun x:ℝ => phase y x * χ x * moment k h D w m (sample e x)) := by
  have hρ := pow_pos (speed_pos hk h) 2
  have hphase : Continuous (phase y) :=
    phase_cont.comp (continuous_const.prodMk continuous_id)
  have hs : Continuous (sample e) := by unfold sample; fun_prop
  have ht : Continuous (fun x:ℝ => phase y x * χ x * moment k h D w m (sample e x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hr := branch_analytic (e:=e) k h (band_bounds hρ hn (hc.sub hx)).1
      have hm : AnalyticAt ℂ (mult k h m) (sample e x) := by
        unfold mult recurrenceCoeff weight
        fun_prop
      have hi := sheetM_analytic hk hh m hD hD0 (hw.toSpectrum.stockPower hρ m) hρ
        (show (sample e x).im < 0 by simpa)
      exact (hphase.mul hc.smooth.continuous).continuousAt.mul
        ((hm.mul hi).continuousAt.comp hs.continuousAt)
    · apply (continuousAt_const (y:=(0:ℂ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with u hu
      simp [show χ u=0 from hu]
  apply ht.integrable_of_hasCompactSupport
  exact (hc.compact.mul_left (f:=phase y)).mul_right (f':=fun x=>moment k h D w m (sample e x))

theorem integral_eq (hk:0<k) (hh:0≤h) (hn:2≤n)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w) (hD:T<D) (hD0:0<D)
    (ht:∀ t : ℝ,D≤t → logGap k h t = twoSidedLaplace w t)
    (hc:Test (spectralBand (speed k h ^ 2) n) χ)
    {e:ℝ} (he:0<e) (y:ℝ) :
    (∫ x:ℝ, phase y x * χ x * moment k h D w 1 (sample e x)) +
      ∑ m ∈ Finset.Icc 2 n, (∫ x:ℝ, phase y x * χ x * moment k h D w m (sample e x)) =
      ∫ x:ℝ, phase y x * χ x * rhs k h n (sample e x) := by
  have hi := moment_int hk hh hn hw hD hD0 hc he y
  rw [← integral_finsetSum _ (fun m _ => hi m),
      ← integral_add (hi 1) (integrable_finsetSum _ (fun m _ => hi m))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : χ x = 0
  · simp [hx]
  rw [← Finset.mul_sum,← mul_add,exact_eq hk hh hn hw hD hD0 ht he (hc.sub (subset_tsupport χ hx))]

theorem rep_law (hk:0<k) (hh:0≤h) (hw:Rep T (speed k h ^ 2) (logGap k h) w)
    (n:ℕ) (hn:2≤n) : Law k h n w := by
  intro ψ hψ p hp
  have hρ := pow_pos (speed_pos hk h) 2
  obtain ⟨D,hD,hD0,ht⟩ := hw.cutoff
  have hB (m : ℕ) : ∃ B:ℝ→ℂ, (∀ y:ℝ, Tendsto (fun e:ℝ =>
      ∫ x:ℝ, phase y x * ψ x * moment k h D w m (sample e x))
        (𝓝[>] 0) (𝓝 (B y))) ∧
      Tendsto (fun y => (rayWeight p y : ℂ) *
        (B y + K * windowFourier (convolutionPower w m) (weightedTest k h m ψ) y)) atTop (𝓝 0) := by
    have hs := hw.toSpectrum.stockPower hρ m
    obtain ⟨B,hb,hr⟩ := sheet_trace hψ hs.cont (hs.int D hD) (partialM_entire hk hh m D hD0)
      (mult k h m) (fun _ hx => mult_analytic k h m (band_bounds hρ hn hx).1)
    exact ⟨B,hb,hr p hp⟩
  choose B hBlim hBerr using hB
  have he (y:ℝ) : B 1 y + ∑ m ∈ Finset.Icc 2 n, B m y =
      windowFourier (fun x:ℝ => rhs k h n x) ψ y := by
    refine tendsto_nhds_unique ((hBlim 1 y).add
      (tendsto_finsetSum (Finset.Icc 2 n) (fun m _ => hBlim m y))) ?_
    apply (rhs_trace hk hh hn hψ y).congr'
    filter_upwards [self_mem_nhdsWithin] with e he'
    exact (integral_eq hk hh hn hw hD hD0 ht hψ he' y).symm
  have hv := ((hBerr 1).add
    (tendsto_finsetSum (Finset.Icc 2 n) (fun m _ => hBerr m))).sub
      (rhs_wave hk hh hn hψ p hp)
  simp only [Finset.sum_const_zero,add_zero,sub_zero] at hv
  have hz := hv.div_const K
  rw [zero_div] at hz
  refine hz.congr' ?_
  filter_upwards with y
  have h1 : weightedTest k h 1 ψ = ψ := by ext x; simp [weightedTest,mult_one]
  rw [←he y, h1, show convolutionPower w 1 = w by rfl]
  simp only [fourierSum,←Finset.mul_sum, Finset.sum_add_distrib, phase_eq_exp, Complex.ofReal_zero,
    mul_zero,zero_mul,Complex.exp_zero,mul_one]
  field_simp [K_ne]
  ring

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Packet
