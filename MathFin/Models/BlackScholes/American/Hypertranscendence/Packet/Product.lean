/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.ProductPair

/-!
# Fourier modes multiply under convolution

Let `w` and `v` be continuous densities vanishing below `ρ > 0`, with modes given by series `a`
and `b` without constant terms. Splitting both by a smooth partition at the centers and gaps,
their convolution has modes given by `a * b`, with one more center than the factors.

## Main results

* `Modes.product`: `Modes ρ A w a N` and `Modes ρ A v b N` give
  `Modes ρ A ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) (a * b) (N + 1)`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

convolution, Fourier modes, power series product, localization,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped Convolution

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Filter Set MeasureTheory PowerSeries Product
open scoped Topology ContDiff
noncomputable section

variable {ρ δ p u : ℝ} {A : ℂ} {N n : ℕ} {w v χ : ℝ → ℂ} {a b : PowerSeries ℂ}

/-- The missing endpoints of the antidiagonal have zero weight because the
constant terms vanish. This is also valid for an empty collection of windows. -/
private theorem contribution_sum (A z : ℂ) (ha : coeff 0 a = 0) (hb : coeff 0 b = 0)
    (hn : n ≤ N+1) :
    (∑ ij ∈ tiles N ×ˢ tiles N, contribution A a b n z ij) = A^n * coeff n (a*b) * z := by
  let S := Finset.Icc 1 N
  let F (ij : ℕ × ℕ) := A^n * (coeff ij.1 a * coeff ij.2 b) * z
  have he : (∑ ij ∈ tiles N ×ˢ tiles N, contribution A a b n z ij) =
      ∑ ij ∈ S ×ˢ S with ij.1 + ij.2 = n, F ij := by
    rw [Finset.sum_filter]
    simp [tiles,Finset.sum_product,contribution,S,F]
  rw [he, coeff_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_subset
  · intro ij hij
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2
  · intro ij hij hnot
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have he : ij.1 = 0 ∨ ij.2 = 0 := by
      by_contra! h
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hsum⟩
      all_goals apply Finset.mem_Icc.mpr; omega
    rcases he with h | h
    · simp [F,h,ha]
    · simp [F,h,hb]

private theorem localized_product (hρ : 0 < ρ) (hw : Continuous w) (hv : Continuous v)
    (hw0 : ∀ x < ρ, w x = 0) (hv0 : ∀ x < ρ, v x = 0)
    (ha : coeff 0 a = 0) (hb : coeff 0 b = 0)
    (hf : Modes ρ A w a N) (hg : Modes ρ A v b N)
    (hc : Test univ χ) (D : Separated ρ δ N n χ) (hn : n ≤ N+1) (hp : 0 ≤ p)
    (hs : 0 < n → p = order n ∧ u = n*ρ) :
    limit p u ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) χ (A^n * coeff n (a*b) * χ (n*ρ)) := by
  obtain ⟨α,β,C⟩ := cuts_exist hρ D.pos D.small N
  rw [← contribution_sum _ _ ha hb hn]
  apply collect_limits C hw hv hw0 hv0 hc D.upper
  intro ij hij
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  exact pair_contribution C D hw hv hc hf hg hp hs hi hj

/-- The lower support cutoff gives one extra center for the product. -/
theorem Modes.product (hρ : 0 < ρ) (hw : Continuous w) (hv : Continuous v)
    (hw0 : ∀ x < ρ, w x = 0) (hv0 : ∀ x < ρ, v x = 0)
    (ha : coeff 0 a = 0) (hb : coeff 0 b = 0)
    (hf : Modes ρ A w a N) (hg : Modes ρ A v b N) :
    Modes ρ A ((w ⋆[ContinuousLinearMap.mul ℂ ℂ] v)) (a*b) (N+1) := by
  constructor
  · intro n _ hn χ hc
    obtain ⟨δ,D⟩ := band_separated hρ hn hc
    exact localized_product hρ hw hv hw0 hv0 ha hb hf hg
      ⟨hc.smooth,hc.compact,subset_univ _⟩ D hn (by unfold order; positivity)
      (fun _ => ⟨rfl,rfl⟩)
  · intro n _ hn χ hc p hp
    obtain ⟨δ,D⟩ := gap_separated hρ hn hc
    have h := localized_product (u := 0) hρ hw hv hw0 hv0 ha hb hf hg
      ⟨hc.smooth,hc.compact,subset_univ _⟩ D (Nat.zero_le _) hp (fun h => (lt_irrefl _ h).elim)
    simpa [coeff_mul,ha] using h

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
