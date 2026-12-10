/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Risk.CompleteMixability.UniformPiece
public import MathFin.Risk.CompleteMixability.Pairing

/-!
# Absolutely continuous laws on a bounded interval are completely mixable for all large `n`

Wang's Open Problem 7 (MF-OP-017): an absolutely continuous law `F` on a bounded interval is
`n`-completely mixable for all large `n`. `F ∗ F` contains a uniform piece
(`exists_uniform_le_conv_self`), so `a` copies of it and one copy of `F` are jointly mixable for
all large `a` (`jointlyMixable_of_uniform_piece`). Splitting the pairs gives `2a + 1` copies of
`F`, and adding two such mixes gives the even numbers.

The outline is Shmalo's; the step for laws with a uniform piece is proved differently
(`UniformPiece.lean`). His Theorem 1.1 says more than is proved here: it covers every law on a
bounded interval with a nonzero absolutely continuous part, and gives an explicit threshold.

## Main results

* `MathFin.eventually_completelyMixable_of_absolutelyContinuous`.

## References

* [R. Wang, *Current open questions in complete mixability*][Wang2015CompleteMixability],
  §2.6, Open Problem 7
* [Y. Shmalo, *Absolutely continuous laws on a bounded interval are completely mixable for all
  large n*][Shmalo2026CompleteMixability], Theorem 1.1

## Tags

complete mixability, absolutely continuous law, bounded support, risk aggregation, MSC 60E05,
MSC 91G70, JEL G32
-/

@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter

/-- `F ∗ F` is carried by `[2a, 2b]` when `F` is carried by `[a, b]`. -/
private lemma conv_self_carried {F : Measure ℝ} [IsProbabilityMeasure F] {a b : ℝ}
    (hab : F (Icc a b)ᶜ = 0) : (F ∗ F) (Icc (2 * a) (2 * a + 2 * (b - a)))ᶜ = 0 := by
  have hab' : ∀ᵐ x ∂F, x ∈ Icc a b := ae_iff.2 hab
  have hmem : ∀ᵐ p ∂(F.prod F), p.1 + p.2 ∈ Icc (2 * a) (2 * a + 2 * (b - a)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hab',
      Measure.quasiMeasurePreserving_snd.ae hab'] with p h1 h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Icc.compl]
  exact ae_iff.1 hmem

/-- **An absolutely continuous law carried by a bounded interval is `n`-completely mixable for all
large `n`** (Wang's Open Problem 7, MF-OP-017). The threshold is not explicit. -/
theorem eventually_completelyMixable_of_absolutelyContinuous {F : Measure ℝ}
    [IsProbabilityMeasure F] (hac : F ≪ volume) {a b : ℝ} (hab : F (Icc a b)ᶜ = 0) :
    ∀ᶠ n in atTop, CompletelyMixable n F := by
  obtain ⟨c, H, q, hH, hq, -, -, hU⟩ := exists_uniform_le_conv_self hac hab
  haveI : IsProbabilityMeasure (F ∗ F) :=
    ⟨by rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ]; simp⟩
  have hF : F (Icc a (a + (b - a)))ᶜ = 0 := by rwa [add_sub_cancel]
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    ((jointlyMixable_of_uniform_piece (conv_self_carried hab) hF hH hq hU).mono fun N h ↦
      completelyMixable_two_mul_add_one_of_conv h)
  refine eventually_atTop.2 ⟨4 * N0 + 3, fun n hn ↦ ?_⟩
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := (hN0 N0 le_rfl).add (hN0 (j - 1 - N0) (by omega))
    rwa [show 2 * N0 + 1 + (2 * (j - 1 - N0) + 1) = 2 * j by omega] at h
  · exact hN0 j (by omega)

end MathFin
