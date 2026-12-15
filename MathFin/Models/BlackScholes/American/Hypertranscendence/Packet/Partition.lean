/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Data
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth localization at the packet centers and gaps

Each test is the difference of two smooth steps. Adjacent tests share one step, so the sum over
centers and gaps telescopes to one on `[ρ, (N + 1) ρ - δ]`.

## Main results

* `packet_partition`: for `0 < δ < ρ` and `1 ≤ N`, there are tests `α i` near `i ρ` with
  `α i (i ρ) = 1` and `β i` in the gaps, summing to one on `[ρ, (N + 1) ρ - δ]`.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

partition of unity, smooth test function, localization,
MSC 44A10, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper.Packet
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {r a b x : ℝ}

private def packetStep (r a x : ℝ) : ℂ := Real.smoothTransition ((x-a)/r)

private theorem step_smooth (r a : ℝ) : ContDiff ℝ ∞ (packetStep r a) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x => (x-a)/r) by fun_prop))

private theorem step_left (hr : 0 < r) (hx : x ≤ a) : packetStep r a x = 0 := by
  rw [packetStep,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hr.le),Complex.ofReal_zero]

private theorem step_right (hr : 0 < r) (hx : a + r ≤ x) : packetStep r a x = 1 := by
  have hh : 1 ≤ (x-a)/r := (le_div_iff₀ hr).mpr (by linarith)
  rw [packetStep,Real.smoothTransition.one_of_one_le hh,Complex.ofReal_one]

private theorem step_test {s : Set ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hs : Icc a (b+r) ⊆ s) :
    Test s (fun x => packetStep r a x - packetStep r b x) := by
  have hsub : Function.support (fun x => packetStep r a x - packetStep r b x) ⊆
      Icc a (b+r) := by
    intro x hx
    change packetStep r a x - packetStep r b x ≠ 0 at hx
    constructor
    · by_contra! he
      exact hx (by rw [step_left hr he.le,step_left hr (he.le.trans hab),sub_self])
    · by_contra! he
      exact hx (by rw [step_right hr (show a+r ≤ x by linarith),step_right hr he.le,sub_self])
  exact ⟨(step_smooth r a).sub (step_smooth r b),
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub,
    (closure_minimal hsub isClosed_Icc).trans hs⟩

/-- The center tests have value one on their own threshold. The remaining
tests have closed support strictly inside the corresponding open gaps. -/
theorem packet_partition {ρ δ : ℝ} {N : ℕ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hd : δ < ρ) (hN : 1 ≤ N) :
    ∃ α β : ℕ → ℝ → ℂ,
      (∀ i ∈ Finset.Icc 1 N, Test (Ioo (i*ρ-δ) (i*ρ+δ)) (α i) ∧
        α i (i*ρ) = 1 ∧ Test (betweenThresholds ρ i) (β i)) ∧
      (∀ x ∈ Icc ρ ((N+1)*ρ-δ),
        (∑ i ∈ Finset.Icc 1 N, (α i x + β i x)) = 1) := by
  let r := δ/4
  have hr : 0 < r := by unfold r; positivity
  have hspan : 3*r < ρ := by unfold r; linarith only [hρ,hd]
  let left := fun i : ℕ => (i:ℝ)*ρ - 2*r
  let right := fun i : ℕ => (i:ℝ)*ρ + r
  let α := fun (i : ℕ) x => packetStep r (left i) x - packetStep r (right i) x
  let β := fun (i : ℕ) x => packetStep r (right i) x - packetStep r (left (i+1)) x
  refine ⟨α,β,?_,?_⟩
  · intro i _
    refine ⟨step_test hr (by unfold left right; linarith) ?_, ?_,
      step_test hr (by unfold left right; push_cast; linarith) ?_⟩
    · rintro y ⟨hy,hy'⟩
      dsimp only [left,right,r] at hy hy'
      exact ⟨by linarith,by linarith⟩
    · unfold α
      rw [step_right hr (show left i + r ≤ (i:ℝ)*ρ by unfold left; linarith),
        step_left hr (show (i:ℝ)*ρ ≤ right i by unfold right; linarith),sub_zero]
    · rintro y ⟨hy,hy'⟩
      dsimp only [left,right] at hy hy'
      push_cast at hy'
      exact ⟨by linarith,by linarith⟩
  · rintro y ⟨hy,hy'⟩
    have he : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
    have hfirst : packetStep r (left 1) y = 1 := by
      apply step_right hr
      simp only [left,Nat.cast_one,one_mul]
      linarith
    have hlast : packetStep r (left (N+1)) y = 0 := by
      apply step_left hr
      simp only [left,Nat.cast_add,Nat.cast_one,r]
      linarith
    rw [he]
    calc
      _ = ∑ i ∈ Finset.Ico 1 (N+1),
            (-packetStep r (left (i+1)) y - -packetStep r (left i) y) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        unfold α β
        ring
      _ = -packetStep r (left (N+1)) y - -packetStep r (left 1) y :=
        Finset.sum_Ico_sub (fun i => -packetStep r (left i) y) (hN.trans (Nat.le_succ _))
      _ = 1 := by rw [hfirst,hlast]; ring

end
end MathFin.BlackScholes.AmericanPut.Hyper.Packet
