/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A concave function of a modular pair

For a concave `g` and reals `l ≤ a, b ≤ u` with `a + b = u + l`, the outer pair `(u, l)` is more
spread than the inner pair `(a, b)`, so `g u + g l ≤ g a + g b`. This is the two-point case of
Karamata's majorisation inequality, and it is the step that makes a concave function of a
modular set function (a probability measure) a submodular one.

## Main results

* `ConcaveOn.add_le_add_of_add_eq`: `g u + g l ≤ g a + g b` when `l ≤ a, b ≤ u`, `a + b = u + l`
  and `l, u` lie in the set on which `g` is concave.

## References

* [G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*][HardyLittlewoodPolya1934], Ch. 3

## Tags

concave function, majorisation, Karamata inequality, submodular, MSC 26A51
-/

@[expose] public section

/-- Concavity gives `g u + g l ≤ g a + g b` whenever `l ≤ a, b ≤ u` and `a + b = u + l`:
a concave function of a modular pair is supermodular on it. -/
lemma ConcaveOn.add_le_add_of_add_eq {s : Set ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ s g)
    {l a b u : ℝ} (hl : l ∈ s) (hu : u ∈ s) (hla : l ≤ a) (hau : a ≤ u) (hlb : l ≤ b)
    (hbu : b ≤ u) (hab : a + b = u + l) : g u + g l ≤ g a + g b := by
  rcases (hla.trans hau).eq_or_lt with h | h
  · have ha : a = l := le_antisymm (by rw [h]; exact hau) hla
    have hb : b = l := le_antisymm (by rw [h]; exact hbu) hlb
    have hgu : g u = g l := by rw [h]
    rw [ha, hb]
    linarith
  · have hul : u - l ≠ 0 := (sub_pos.2 h).ne'
    obtain ⟨t, ht⟩ : ∃ t, t = (a - l) / (u - l) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (sub_nonneg.2 hla) (sub_pos.2 h).le
    have ht1 : t ≤ 1 := by rw [ht]; exact (div_le_one (sub_pos.2 h)).2 (by linarith)
    have htl : t * (u - l) = a - l := by rw [ht]; field_simp
    have ha' : a = t * u + (1 - t) * l := by nlinarith [htl]
    have hb' : b = (1 - t) * u + t * l := by linarith
    have h1 := hg.2 hu hl ht0 (sub_nonneg.2 ht1) (by ring : t + (1 - t) = 1)
    have h2 := hg.2 hu hl (sub_nonneg.2 ht1) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at h1 h2
    rw [← ha'] at h1
    rw [← hb'] at h2
    nlinarith
