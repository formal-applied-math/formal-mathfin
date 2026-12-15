/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.ProductWindow
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Pair

/-!
# The leading coefficient of a localized pair

For two densities split by the tiles of `Cuts`, the convolution of a pair of tiles has a local
Fourier coefficient at `n ρ` equal to `A ^ n * coeff i a * coeff j b * χ (n ρ)` when both tiles
are centers with `i + j = n`, and zero otherwise.

## Main definitions

* `contribution A a b n z (i, j)`: that coefficient, as a function of the pair of tiles.

## Main results

* `pair_contribution`: the convolution of the tiles `i`, `j` has coefficient
  `contribution A a b n (χ (n ρ)) (i, j)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

convolution, Fourier coefficient, localization, power series product,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped Convolution

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet.Product
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff
noncomputable section

variable {ρ δ p u : ℝ} {A : ℂ} {N n : ℕ} {w v χ : ℝ → ℂ}
  {a b : PowerSeries ℂ} {α β : ℕ → ℝ → ℂ}

private theorem weaker_zero {q z : ℝ} (h : limit q z w χ 0) (hp : p ≤ q) :
    limit p u w χ 0 := by
  apply squeeze_zero_norm' _ (tendsto_zero_iff_norm_tendsto_zero.mp h)
  filter_upwards with y
  have hy : 1 ≤ 1 + max y 0 := le_add_of_nonneg_right (le_max_right _ _)
  have hy' := zero_le_one.trans hy
  simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, rayWeight,
    Real.norm_of_nonneg (Real.rpow_nonneg hy' _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy hp) (norm_nonneg _)

private def degree (p : ℝ) (i : ℕ × Bool) := if i.2 then order i.1 else p
private def center (ρ : ℝ) (i : ℕ × Bool) := if i.2 then i.1 * ρ else 0
private def value (A : ℂ) (a : PowerSeries ℂ) (i : ℕ × Bool) :=
  if i.2 then A^i.1 * coeff i.1 a else 0

private theorem deg_nonneg (hp : 0 ≤ p) (i : ℕ × Bool) : 0 ≤ degree p i := by
  unfold degree order
  split <;> positivity

private theorem tile_factor (C : Cuts ρ δ N α β) (hd : δ < ρ)
    (hf : Modes ρ A w a N) (hp : 0 ≤ p) {i : ℕ × Bool} (hi : i ∈ tiles N) :
    limit (degree p i) (center ρ i) w (tile α β i) (value A a i) := by
  have hi' := (Finset.mem_product.mp hi).1
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi'
  obtain ⟨ha,he,hb⟩ := C.test i.1 hi'
  unfold degree center tile value
  split
  · have hband : Test (spectralBand ρ i.1) (α i.1) := by
      refine ⟨ha.smooth,ha.compact,?_⟩
      intro x hx
      obtain ⟨hl,hr⟩ := ha.sub hx
      exact ⟨by linarith,by linarith⟩
    simpa only [he,mul_one] using hf.peak i.1 hi₁ hi₂ _ hband
  · exact hf.away i.1 hi₁ hi₂ _ hb p hp

/-- `A ^ n * coeff i a * coeff j b * z` if the tiles are centers `i`, `j` with `i + j = n`, and
`0` otherwise. -/
def contribution (A : ℂ) (a b : PowerSeries ℂ) (n : ℕ) (z : ℂ)
    (ij : (ℕ × Bool) × (ℕ × Bool)) :=
  if ij.1.2 ∧ ij.2.2 ∧ ij.1.1+ij.2.1 = n then
    A^n * (coeff ij.1.1 a * coeff ij.2.1 b) * z else 0

theorem pair_contribution (C : Cuts ρ δ N α β) (D : Separated ρ δ N n χ)
    (hw : Continuous w) (hv : Continuous v) (hc : Test univ χ)
    (hf : Modes ρ A w a N) (hg : Modes ρ A v b N) (hp : 0 ≤ p)
    (hs : 0 < n → p = order n ∧ u = n*ρ)
    {i j : ℕ × Bool} (hi : i ∈ tiles N) (hj : j ∈ tiles N) :
    limit p u (((tile α β i * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (tile α β j * v))) χ
      (contribution A a b n (χ (n*ρ)) (i,j)) := by
  have H := pair_limit (deg_nonneg hp i) (deg_nonneg hp j) hw hv (C.global hi) (C.global hj)
    hc (tile_factor C D.small hf hp hi) (tile_factor C D.small hg hp hj)
  by_cases hi' : i.2 = true
  · by_cases hj' : j.2 = true
    · have hi₁ := (Finset.mem_product.mp hi).1
      have hj₁ := (Finset.mem_product.mp hj).1
      by_cases he : i.1 + j.1 = n
      · have hn : 0 < n := by
          have h := (Finset.mem_Icc.mp hi₁).1
          omega
        obtain ⟨rfl,rfl⟩ := hs hn
        simp only [degree, center, value, hi', hj', ite_true] at H
        have ho : order i.1 + order j.1 = order n := by
          rw [← he, order, order, order, Nat.cast_add]
          ring
        have hx : i.1*ρ + j.1*ρ = n*ρ := by rw [← he,Nat.cast_add,add_mul]
        have ha : A^i.1 * coeff i.1 a * (A^j.1 * coeff j.1 b) =
            A^n * (coeff i.1 a * coeff j.1 b) := by
          rw [← he,pow_add]
          ring
        rw [ho,hx,ha] at H
        simpa only [contribution,hi',hj',he,and_self,ite_true] using H
      · simp only [contribution,hi',hj',he, and_false, ite_false, tile, ite_true]
        exact separated_limit D C hi₁ hj₁ he
    · simp [contribution,hj']
      simp [value,hj'] at H
      apply weaker_zero H
      rw [show degree p j = p by simp [degree,hj']]
      exact le_add_of_nonneg_left (deg_nonneg hp i)
  · simp [contribution,hi']
    simp [value,hi'] at H
    apply weaker_zero H
    rw [show degree p i = p by simp [degree,hi']]
    exact le_add_of_nonneg_right (deg_nonneg hp j)

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet.Product
