/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFinLib.Probability.Fourier.SpectralPackets.ProductSum

/-!
# Keeping nonmatching sums of centers outside a Fourier test

A test supported in the `n`-th band or gap meets, up to a margin `2 δ`, only the center `n ρ`
(or none). Convolving two center tiles whose indices do not sum to `n` therefore gives a function
vanishing on the support of the test.

## Main definitions

* `Separated ρ δ N n χ`: the support of `χ` lies below `(N + 2) ρ - δ` and meets the
  `2 δ`-neighbourhood of `m ρ` only for `m = n`.

## Main results

* `band_separated`, `gap_separated`: tests in a band or gap are separated for some `δ`.
* `separated_limit`: for center tiles with `i + j ≠ n`, the tested convolution has coefficient
  zero.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

convolution, Fourier coefficient, support, localization,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

open scoped Convolution

namespace MathFinLib.BlackScholes.AmericanPut.Hyper.Packet.Product
open Filter Set MeasureTheory PowerSeries CauchyWindow
open scoped Topology ContDiff
noncomputable section

variable {ρ δ p u : ℝ} {A : ℂ} {N n : ℕ} {w v χ : ℝ → ℂ}
  {a b : PowerSeries ℂ} {α β : ℕ → ℝ → ℂ}

/-- Index zero is reserved for tests in a gap. -/
structure Separated (ρ δ : ℝ) (N n : ℕ) (χ : ℝ → ℂ) : Prop where
  pos : 0 < δ
  small : δ < ρ
  upper : ∀ x, χ x ≠ 0 → x ≤ (N+2)*ρ-δ
  hit : ∀ x, χ x ≠ 0 → ∀ m : ℕ, m*ρ-2*δ < x → x < m*ρ+2*δ → m = n

private theorem margin {l r : ℝ} (hρ : 0 < ρ) (hc : Test (Ioo l r) χ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ x, χ x ≠ 0 → l+2*δ ≤ x ∧ x ≤ r-2*δ := by
  by_cases hs : (tsupport χ).Nonempty
  · obtain ⟨a,ha⟩ := hc.compact.isCompact.exists_isLeast hs
    obtain ⟨b,hb⟩ := hc.compact.isCompact.exists_isGreatest hs
    have hl := (hc.sub ha.1).1
    have hr := (hc.sub hb.1).2
    obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hρ (lt_min
      (half_pos (sub_pos.mpr hl)) (half_pos (sub_pos.mpr hr))))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
    obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
    refine ⟨δ,hδ,h₁,?_⟩
    intro x hx
    have hx' := subset_tsupport χ (Function.mem_support.mpr hx)
    constructor <;> linarith [ha.2 hx',hb.2 hx']
  exact ⟨ρ/2,half_pos hρ,half_lt_self hρ,fun x hx =>
    (hs ⟨x,subset_tsupport χ (Function.mem_support.mpr hx)⟩).elim⟩

theorem band_separated (hρ : 0 < ρ) (hn : n ≤ N+1) (hc : Test (spectralBand ρ n) χ) :
    ∃ δ, Separated ρ δ N n χ := by
  obtain ⟨δ,hd,hd',h⟩ := margin hρ hc
  refine ⟨δ,hd,hd',?_,?_⟩
  · intro x hx
    have hN : (n:ℝ) ≤ N + 1 := by exact_mod_cast hn
    linarith [(h x hx).2, mul_le_mul_of_nonneg_right hN hρ.le]
  · intro x hx m hl hr
    rcases lt_trichotomy m n with hm | hm | hm
    · have hnext : (m:ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hm)
      linarith [(h x hx).1, mul_le_mul_of_nonneg_right hnext hρ.le]
    · exact hm
    · have hnext : (n:ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
      linarith [(h x hx).2, mul_le_mul_of_nonneg_right hnext hρ.le]

theorem gap_separated (hρ : 0 < ρ) (hn : n ≤ N+1) (hc : Test (betweenThresholds ρ n) χ) :
    ∃ δ, Separated ρ δ N 0 χ := by
  obtain ⟨δ,hd,hd',h⟩ := margin hρ hc
  refine ⟨δ,hd,hd',?_,?_⟩
  · intro x hx
    have hN : (n:ℝ) ≤ N + 1 := by exact_mod_cast hn
    linarith [(h x hx).2, mul_le_mul_of_nonneg_right hN hρ.le]
  · intro x hx m hl hr
    rcases le_or_gt m n with hm | hm
    · have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm
      linarith [(h x hx).1,mul_le_mul_of_nonneg_right hmn hρ.le]
    · have hnext : (n:ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
      linarith [(h x hx).2, mul_le_mul_of_nonneg_right hnext hρ.le]

theorem separated_limit (D : Separated ρ δ N n χ) (C : Cuts ρ δ N α β)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 N) (hj : j ∈ Finset.Icc 1 N)
    (hne : i+j ≠ n) :
    limit p u (((α i * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (α j * v))) χ 0 := by
  have hconv (x : ℝ) (hx : χ x ≠ 0) : ((α i * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (α j * v)) x = 0
    := by
    rw [MeasureTheory.convolution_def]
    have hz (t : ℝ) : (α i * w) t * (α j * v) (x-t) = 0 := by
      by_cases ht : α i t = 0
      · simp [ht]
      by_cases ht' : α j (x-t) = 0
      · simp [ht']
      have a := (C.test i hi).1.sub (subset_tsupport _ (Function.mem_support.mpr ht))
      have b := (C.test j hj).1.sub (subset_tsupport _ (Function.mem_support.mpr ht'))
      apply (hne (D.hit x hx (i+j) ?_ ?_)).elim
      · push_cast
        linarith [a.1,b.1]
      · push_cast
        linarith [a.2,b.2]
    simp_rw [ContinuousLinearMap.mul_apply', hz]
    simp
  have hz (y x : ℝ) : phase y x * χ x * ((α i * w) ⋆[ContinuousLinearMap.mul ℂ ℂ] (α j * v)) x =
    0 := by
    by_cases hx : χ x = 0
    · simp [hx]
    simp [hconv x hx]
  simp only [limit,windowFourier,hz,integral_zero,mul_zero]
  exact tendsto_const_nhds

end
end MathFinLib.BlackScholes.AmericanPut.Hyper.Packet.Product
