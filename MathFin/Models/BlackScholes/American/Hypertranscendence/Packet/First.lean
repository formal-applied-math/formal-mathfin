/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Law
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Sheet
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Trace
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Root
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Local
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Initial

/-!
# The first Fourier mode and its nonzero amplitude

For a rate density `w` of the canonical logarithmic gap, the continued transform on the first
band is the explicit function `start k h`. Its square-root edge at `speed k h ^ 2` has a nonzero
local Fourier coefficient of order `3 / 2`, so the first mode of `w` has a nonzero amplitude.

## Main results

* `initial_eq`: on the first band, the continued transform of the logarithmic gap at `x - e i`
  equals `start k h (x - e i)`.
* `start_trace`: the weighted sum `windowFourier start χ + K * windowFourier w χ` tends to zero.
* `start_mode`: `start k h` has a nonzero order-`3 / 2` coefficient at `speed k h ^ 2`.
* `first_modes`: for `0 < k`, `0 ≤ h`, a rate density `w` and a series `a` satisfying the cut
  recurrence, `Modes (speed k h ^ 2) A w a 1` for some `A ≠ 0`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Fourier coefficient, square-root singularity, Laplace transform, exercise boundary,
MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff FourierTransform
noncomputable section

variable {k h T D : ℝ} {n : ℕ} {w χ : ℝ → ℂ} {A : ℂ} {a : PowerSeries ℂ}

theorem K_ne : K ≠ 0 := by
  unfold K
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem start_real_cont (hk : 0<k) (hh : 0≤h) (x : ℝ)
    (hx:x ∈ spectralBand (speed k h ^2) 1) :
    ContinuousAt (fun y:ℝ => start k h y) x := by
  have ht : Tendsto (fun u:ℝ => ((0:ℝ),u)) (𝓝 x) (𝓝[Ici 0 ×ˢ univ] (0,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
      Eventually.of_forall (fun _ => ⟨mem_Ici.mpr (le_refl (0:ℝ)),mem_univ _⟩)⟩
  have hn := (start_cont hk hh le_rfl hx).tendsto.comp ht
  simpa only [ContinuousAt, Function.comp_def,Complex.ofReal_zero,zero_mul,sub_zero] using hn

theorem initial_eq (hk : 0<k) (hh : 0≤h)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w) (hD:T<D) (hD0:0<D)
    (ht:∀ t : ℝ,D≤t → logGap k h t = twoSidedLaplace w t)
    {e x : ℝ} (he:0<e) (hx:x ∈ spectralBand (speed k h ^2) 1) :
    sheetM (logGap k h ^ 1) w D ((x:ℂ)-e*Complex.I) =
      start k h ((x:ℂ)-e*Complex.I) := by
  let d := packetSheet hk hh (n:=1) le_rfl hw hD hD0 ht
  let z := (x:ℂ)-e*Complex.I
  have hz : z ∈ d.U := by
    change z.im < 0 ∧ z.re < ((1+1:ℕ):ℝ)*speed k h^2
    constructor
    · simpa [z] using he
    · simpa [z,two_mul] using hx.2
  have hi := d.trace_eq hk hh le_rfl (balanceEntire_masterIdentity hk hh) hz
  rw [Finset.Icc_eq_empty_of_lt (show (1:ℕ)<2 by decide),Finset.sum_empty,add_zero] at hi
  rw [start_eq]
  exact hi

theorem start_trace (hk : 0<k) (hh : 0≤h)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w) (hc:Test (spectralBand (speed k h ^2) 1) χ)
    (p : ℝ) (hp:0≤p) :
    Tendsto (fun y => (rayWeight p y : ℂ) *
      (windowFourier (fun x:ℝ => start k h x) χ y + K * windowFourier w χ y)) atTop (𝓝 0) := by
  obtain ⟨D,hD,hD0,ht⟩ := hw.cutoff
  obtain ⟨B,hB,hlim⟩ := sheet_trace hc hw.cont (hw.int D hD)
    (partialM_entire hk hh 1 D hD0) (fun _ => 1) (fun _ _ => analyticAt_const)
  have hB' (y:ℝ) : B y = windowFourier (fun x:ℝ => start k h x) χ y := by
    have hj := trace_limit (H:=fun p => start k h ((p.2:ℂ)-p.1*Complex.I))
      hc (fun _ he _ hx => start_cont hk hh he hx) y
    simp only [Complex.ofReal_zero,zero_mul,sub_zero] at hj
    refine tendsto_nhds_unique (hB y) (hj.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with e he
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : χ x = 0
    · simp [hx]
    rw [one_mul,initial_eq hk hh hw hD hD0 ht he (hc.sub (subset_tsupport χ hx))]
  simpa only [hB',mul_one] using hlim p hp

theorem start_mode (hk : 0 < k) (hh : 0 ≤ h) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ χ, Test (spectralBand (speed k h ^ 2) 1) χ →
      limit (3/2) (speed k h ^ 2) (fun x:ℝ => start k h x) χ (C* χ (speed k h ^ 2)) := by
  obtain ⟨C,δ,hC,hδ,hlocal⟩ := root_limit
    (firstSheet_analytic hk hh (balanceEntire_masterIdentity hk hh).entire)
    (slope_ne hk hh) (speed k h ^ 2)
  refine ⟨C,hC, fun _ hc => extend_limit (by norm_num) hδ (start_real_cont hk hh)
    (fun _ hx => start_smooth hk hh hx) ?_ hc⟩
  simpa only [start,Complex.ofReal_pow] using hlocal

theorem first_modes (hk : 0<k) (hh : 0≤h)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w)
    (ha:CutRecurrence (speed k h) (negativeRootMagnitude k h) canonicalRoot a) :
    ∃ A : ℂ, A ≠ 0 ∧ Modes (speed k h ^ 2) A w a 1 := by
  obtain ⟨C,hC,hstart⟩ := start_mode hk hh
  refine ⟨-C/K,div_ne_zero (neg_ne_zero.mpr hC) K_ne,?_,?_⟩
  · intro n hn hn' ψ hψ
    have he : n = 1 := by omega
    subst n
    have hv := ((phase_decay (speed k h ^ 2) (start_trace hk hh hw hψ (3/2) (by norm_num))).sub
      (hstart ψ hψ)).div_const K
    rw [zero_sub] at hv
    simp only [order, Nat.cast_one, one_mul, mul_one, pow_one,ha.one]
    rw [div_mul_eq_mul_div,neg_mul]
    apply hv.congr'
    filter_upwards with y
    field_simp [K_ne]
    ring
  · intro n hn hn' ψ hψ
    have he : n = 1 := by omega
    subst n
    have hb := gap_test_band (pow_pos (speed_pos hk h) 2) hψ
    have hr := regular_wave hψ (f:=fun x:ℝ => start k h x) (fun x hx =>
      start_smooth hk hh (show x ∈ spectralBand _ 1 from
        ⟨(sub_lt_self _ (pow_pos (speed_pos hk h) 2)).trans hx.1,hx.2⟩)
        (by have ht := hx.1; simp only [Nat.cast_one,one_mul] at ht; exact ht.ne'))
    intro p hp
    have hu := ((phase_decay 0 (start_trace hk hh hw hb p hp)).sub (hr p hp)).div_const K
    rw [sub_zero,zero_div] at hu
    apply hu.congr'
    filter_upwards with y
    field_simp [K_ne]
    ring

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
