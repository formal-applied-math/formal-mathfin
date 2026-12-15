/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Partition
public import Mathlib.Analysis.Convolution

/-!
# Finite localization of a tested convolution

A smooth partition of the rate axis into tests at the centers `i ρ` and in the gaps splits a
tested convolution into a finite sum over pairs of tiles. The local Fourier coefficients of the
pieces add up.

## Main definitions

* `tiles N`: the indices `(i, b)`, `1 ≤ i ≤ N`, with `b = true` for a center and `false` for a
  gap.
* `tile α β`: the test `α i` or `β i` of an index.
* `Cuts ρ δ N α β`: the tests form such a partition of `[ρ, (N + 1) ρ - δ]`.

## Main results

* `cuts_exist`: such tests exist for `0 < δ < ρ`.
* `Cuts.total`: the tiles sum to one on `[ρ, (N + 1) ρ - δ]`.
* `collect_limits`: if every pair of tiles has a coefficient, the convolution has their sum.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

convolution, partition of unity, Fourier coefficient, localization,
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

/-- The Boolean index distinguishes a center from a gap. -/
def tiles (N : ℕ) : Finset (ℕ × Bool) := Finset.Icc 1 N ×ˢ Finset.univ

/-- The test of an index: `α i` for a center, `β i` for a gap. -/
def tile (α β : ℕ → ℝ → ℂ) (i : ℕ × Bool) : ℝ → ℂ := if i.2 then α i.1 else β i.1

/-- Tests `α i` near `i ρ` with `α i (i ρ) = 1` and `β i` in the gaps, `1 ≤ i ≤ N`, summing to one
on `[ρ, (N + 1) ρ - δ]`. -/
structure Cuts (ρ δ : ℝ) (N : ℕ) (α β : ℕ → ℝ → ℂ) : Prop where
  test : ∀ i ∈ Finset.Icc 1 N,
    Test (Ioo (i*ρ-δ) (i*ρ+δ)) (α i) ∧ α i (i*ρ) = 1 ∧ Test (betweenThresholds ρ i) (β i)
  sum : ∀ x ∈ Icc ρ ((N+1)*ρ-δ), (∑ i ∈ Finset.Icc 1 N, (α i x + β i x)) = 1

theorem cuts_exist (hρ : 0 < ρ) (hd : 0 < δ) (hd' : δ < ρ) (N : ℕ) :
    ∃ α β, Cuts ρ δ N α β := by
  by_cases hN : 1 ≤ N
  · obtain ⟨α,β,ht,hs⟩ := packet_partition hρ hd hd' hN
    exact ⟨α,β,ht,hs⟩
  have : N = 0 := by omega
  subst N
  refine ⟨0,0,?_,?_⟩
  · intro i hi
    simp at hi
  · intro x hx
    norm_num at hx
    linarith [hx.1,hx.2]

theorem Cuts.total (C : Cuts ρ δ N α β) (x : ℝ) (hx : x ∈ Icc ρ ((N+1)*ρ-δ)) :
    (∑ i ∈ tiles N, tile α β i x) = 1 := by
  simp only [tiles, Finset.sum_product, Fintype.sum_bool, tile, ↓reduceIte, Bool.false_eq_true]
  exact C.sum x hx

theorem Cuts.global (C : Cuts ρ δ N α β) {i : ℕ × Bool} (hi : i ∈ tiles N) :
    Test univ (tile α β i) := by
  obtain ⟨h,_,h'⟩ := C.test _ (Finset.mem_product.mp hi).1
  unfold tile
  split
  · exact ⟨h.smooth,h.compact,subset_univ _⟩
  · exact ⟨h'.smooth,h'.compact,subset_univ _⟩

private theorem split_integral {ι : Type*} (S : Finset ι) {m : ι → ℝ → ℂ}
    (hw : Continuous w) (hv : Continuous v) (hm : ∀ i ∈ S, Test univ (m i))
    {x : ℝ} (hs : ∀ t, w t ≠ 0 → v (x-t) ≠ 0 →
      (∑ i ∈ S, m i t) = 1 ∧ (∑ i ∈ S, m i (x-t)) = 1) :
    (w ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x = ∑ ij ∈ S ×ˢ S, ((m ij.1 * w)
      ⋆[ContinuousLinearMap.mul ℂ ℂ] (m ij.2 * v)) x := by
  let f (ij : ι × ι) (t : ℝ) := (m ij.1 * w) t * (m ij.2 * v) (x-t)
  have hi : ∀ ij ∈ S ×ˢ S, Integrable (f ij) := by
    intro ij hij
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hij
    have hcont : Continuous (f ij) :=
      ((hm _ h₁).smooth.continuous.mul hw).mul
        (((hm _ h₂).smooth.continuous.mul hv).comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport ((hm _ h₁).compact.mul_right.mul_right)
  change _ = ∑ ij ∈ S ×ˢ S, ∫ t, f ij t
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [Finset.sum_product]
  simp only [f, Pi.mul_apply, ContinuousLinearMap.mul_apply', ← Finset.mul_sum,
    ← Finset.sum_mul]
  by_cases h : w t = 0
  · simp [h]
  by_cases h' : v (x-t) = 0
  · simp [h']
  rw [(hs t h h').1, (hs t h h').2, one_mul, one_mul]

private theorem split_wave {ι : Type*} (S : Finset ι) {m : ι → ℝ → ℂ}
    (hw : Continuous w) (hv : Continuous v) (hm : ∀ i ∈ S, Test univ (m i))
    (hc : Test univ χ)
    (hs : ∀ x, χ x ≠ 0 → ∀ t, w t ≠ 0 → v (x-t) ≠ 0 →
      (∑ i ∈ S, m i t) = 1 ∧ (∑ i ∈ S, m i (x-t)) = 1) (y : ℝ) :
    windowFourier ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) χ y =
      ∑ ij ∈ S ×ˢ S, windowFourier (((m ij.1 * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (m ij.2 * v))) χ
        y := by
  let f (ij : ι × ι) (x : ℝ) := phase y x * χ x * ((m ij.1 * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (m
    ij.2 * v)) x
  have hi : ∀ ij ∈ S ×ˢ S, Integrable (f ij) := by
    intro ij hij
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hij
    have hconv : Continuous (((m ij.1 * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (m ij.2 * v))) :=
      (hm _ h₂).compact.mul_right.continuous_convolution_right
        (ContinuousLinearMap.mul ℂ ℂ) (μ := volume)
        ((hm _ h₁).smooth.continuous.mul hw).locallyIntegrable ((hm _ h₂).smooth.continuous.mul hv)
    have hphase : Continuous (phase y) :=
      phase_cont.comp (continuous_const.prodMk continuous_id)
    have hcont : Continuous (f ij) := (hphase.mul hc.smooth.continuous).mul hconv
    exact hcont.integrable_of_hasCompactSupport hc.compact.mul_left.mul_right
  change _ = ∑ ij ∈ S ×ˢ S, ∫ x, f ij x
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [f, ← Finset.mul_sum]
  by_cases hx : χ x = 0
  · simp [hx]
  rw [split_integral S hw hv hm (hs x hx)]

theorem collect_limits (C : Cuts ρ δ N α β) (hw : Continuous w) (hv : Continuous v)
    (hw0 : ∀ x < ρ, w x = 0) (hv0 : ∀ x < ρ, v x = 0)
    (hc : Test univ χ) (hs : ∀ x, χ x ≠ 0 → x ≤ (N+2)*ρ-δ)
    {c : (ℕ × Bool) × (ℕ × Bool) → ℂ}
    (h : ∀ ij ∈ tiles N ×ˢ tiles N,
      limit p u (((tile α β ij.1 * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (tile α β ij.2 * v))) χ (c
        ij)) :
    limit p u ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) χ (∑ ij ∈ tiles N ×ˢ tiles N, c ij) := by
  have hsplit (x : ℝ) (hx : χ x ≠ 0) (t : ℝ) (ht : w t ≠ 0) (ht' : v (x-t) ≠ 0) :
      (∑ i ∈ tiles N, tile α β i t) = 1 ∧ (∑ i ∈ tiles N, tile α β i (x-t)) = 1 := by
    have ht₁ := le_of_not_gt (fun h => ht (hw0 _ h))
    have ht₂ := le_of_not_gt (fun h => ht' (hv0 _ h))
    exact ⟨C.total _ ⟨ht₁,by linarith [hs x hx]⟩, C.total _ ⟨ht₂,by linarith [hs x hx]⟩⟩
  unfold limit at *
  apply (tendsto_finsetSum _ h).congr'
  filter_upwards with y
  rw [split_wave (tiles N) hw hv (fun _ hi => C.global hi) hc hsplit, Finset.mul_sum]

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet.Product
