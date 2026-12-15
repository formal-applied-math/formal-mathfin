/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.StockRep
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.StockTaylor
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Transfer

/-!
# Fourier modes of the exponential density

Below the center `(n + 1) ρ` the density of `s (exp f - 1)` is a finite sum of convolution
powers, matching the degree range of the formal series `stockGapSeries s a`.

## Main results

* `stockDensity_modes`: if each convolution power `w^{*m}` has the modes of `a ^ m`, then
  `stockDensity s w` has the modes of `stockGapSeries s a`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

Laplace transform, Fourier modes, convolution power, exponential series,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter MeasureTheory Set PowerSeries CauchyWindow
open scoped Topology
noncomputable section

variable {T ρ : ℝ} {A : ℂ} {w χ : ℝ → ℂ} {a : PowerSeries ℂ}
  {U : Set ℝ} {n N : ℕ}

private theorem stockDensity_wave (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (hc : Test U χ) (hu : U ⊆ Iio (n*ρ+ρ)) (s : ℂ) (y : ℝ) :
    windowFourier (stockDensity s w) χ y =
      ∑ m ∈ Finset.Icc 1 n, s * (m.factorial : ℂ)⁻¹ * windowFourier (convolutionPower w m) χ y := by
  let F (m : ℕ) (x : ℝ) := phase y x * χ x * convolutionPower w m x
  have hi (m : ℕ) : Integrable (F m) := by
    have hp : Continuous (phase y) :=
      phase_cont.comp (continuous_const.prodMk continuous_id)
    have hf : Continuous (F m) :=
      (hp.mul hc.smooth.continuous).mul (hw.stockPower hρ m).cont
    exact hf.integrable_of_hasCompactSupport hc.compact.mul_left.mul_right
  change _ = ∑ m ∈ Finset.Icc 1 n, s * (m.factorial : ℂ)⁻¹ * ∫ x, F m x
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun m _ => (hi m).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : χ x = 0
  · simp [F, hx]
  have hx' : x < n*ρ+ρ := hu (hc.sub (subset_tsupport χ hx))
  rw [stockDensity_eq_sum hρ hw.below s n hx', Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold F
  ring

private theorem stockDensity_limit (hρ : 0 < ρ) (hw : Spectrum T ρ w)
    (hc : Test U χ) (hu : U ⊆ Iio (n*ρ+ρ)) (s : ℂ) {p u : ℝ} {b : ℕ → ℂ}
    (h : ∀ m ∈ Finset.Icc 1 n, limit p u (convolutionPower w m) χ (b m)) :
    limit p u (stockDensity s w) χ
      (∑ m ∈ Finset.Icc 1 n, s * (m.factorial : ℂ)⁻¹ * b m) := by
  unfold limit at *
  apply (tendsto_finsetSum _ (fun m hm => (h m hm).const_mul (s * (m.factorial : ℂ)⁻¹))).congr'
  filter_upwards with y
  rw [stockDensity_wave hρ hw hc hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem stockDensity_modes (hρ : 0 < ρ) (hw : Spectrum T ρ w) (h0 : coeff 0 a = 0)
    (hpow : ∀ m : ℕ, 0 < m → Modes ρ A (convolutionPower w m) (a ^ m) N)
    (s : ℂ) : Modes ρ A (stockDensity s w) (stockGapSeries s a) N := by
  constructor
  · intro n hn hn' χ hc
    have hl := stockDensity_limit hρ hw hc (n := n) (fun _ hx => hx.2) s
      (b := fun m => A^n * coeff n (a ^ m) * χ (n*ρ))
      (fun m hm => (hpow m (Finset.mem_Icc.mp hm).1).peak n hn hn' χ hc)
    rw [stockGapSeries, coeff_stockSeries_sub_one h0 s hn, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    convert hl using 1
    apply Finset.sum_congr rfl
    intro m _
    ring
  · intro n hn hn' χ hc p hp
    have hl := stockDensity_limit hρ hw hc (n := n) (fun _ hx => hx.2) s
      (b := fun _ => 0) (fun m hm => (hpow m (Finset.mem_Icc.mp hm).1).away n hn hn' χ hc p hp)
    simpa using hl

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
