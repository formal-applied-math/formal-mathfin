/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Two investors who approach the same maximal target have close wealths at all times

Two investors trade in the same market with the initial capital `1` and without debt. With other
strategies each of them approaches at the time `T` the same final wealth `ξ`, and `ξ` cannot be
improved. How far apart can their wealths be before `T`?

They are close at all times: the largest difference on `[0, T]` tends to `0` in probability
(`tendsto_measure_le_supUpTo_sub`). This is a known step in the proof of the first fundamental
theorem: Cuchiero and Teichmann quote it as Lemma 4.5 of Delbaen and Schachermayer and Lemma 3.2 of
Kabanov. Here it follows from the convergence in the semimartingale topology. For a risk manager
this says that the way to a maximal final wealth is determined: a large distance on the way becomes
unlikely when both final wealths approach the target.

Prices may jump and need not be locally bounded. The theorem gives no rate, and it says nothing
about the numbers of shares, which need not be close if the assets are redundant.

## Main results

* `tendsto_measure_le_supUpTo_sub`: the distance of the two wealths tends to `0` in probability.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Lemma 4.5
* [Yu. M. Kabanov, *On the FTAP of Kreps–Delbaen–Schachermayer*][Kabanov1997], Lemma 3.2
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of the
  proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015]
* [C. Kardaras, *On the closure in the Emery topology of semimartingale wealth-process
  sets*][Kardaras2013Emery]

## Tags

wealth process, maximal element, semimartingale topology, admissible strategy, JEL G11, MSC 91G10
-/

@[expose] public section

namespace MathFinLib.Examples.SameTargetSameWealth

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ξ : Ω → ℝ}

/-- **The way to a maximal final wealth is determined.** For finitely many assets, a finite measure
and a complete filtration, let the final wealths of admissible strategies with the initial capital
`1` be bounded in probability. If the final values of two
sequences of such wealth processes tend in probability to the same asymptotically maximal `ξ`, then
the largest distance of the two processes on `[0, T]` tends to `0` in probability. -/
theorem tendsto_measure_le_supUpTo_sub [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ admissibleWealth 𝓕 P S T, P {ω | R ≤ X T ω} ≤ ε)
    (hξ : IsAsymptoticallyMaximal P ((· T) '' admissibleWealth 𝓕 P S T) ξ)
    {X Y : ℕ → ℝ≥0 → Ω → ℝ} (hX : ∀ n, X n ∈ admissibleWealth 𝓕 P S T)
    (hY : ∀ n, Y n ∈ admissibleWealth 𝓕 P S T)
    (hXξ : TendstoInMeasure P (fun n ↦ X n T) atTop ξ)
    (hYξ : TendstoInMeasure P (fun n ↦ Y n T) atTop ξ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ε ≤ supUpTo T (X n - Y n) ω}) atTop (𝓝 0) := by
  have hS := (hX 0).exists_integrand.choose_spec.integrator
  have hW := isWealthProcessSet_admissibleWealth (P := P) (𝓕 := 𝓕) hS T
  -- both sequences together, along the filter "far out in one of them"
  set l : Filter (ℕ ⊕ ℕ) := map Sum.inl atTop ⊔ map Sum.inr atTop
  have hZ (i : ℕ ⊕ ℕ) : Sum.elim X Y i ∈ admissibleWealth 𝓕 P S T := by
    rcases i with n | n
    exacts [hX n, hY n]
  have hZξ : TendstoInMeasure P (fun i ↦ Sum.elim X Y i T) l ξ := fun δ hδ ↦
    tendsto_sup.2 ⟨tendsto_map'_iff.2 (hXξ δ hδ), tendsto_map'_iff.2 (hYξ δ hδ)⟩
  have hl : Tendsto (fun n : ℕ ↦ ((Sum.inl n, Sum.inr n) : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ))) atTop (l ×ˢ l) :=
    (tendsto_map.mono_right le_sup_left).prodMk (tendsto_map.mono_right le_sup_right)
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  filter_upwards [hl.eventually (hW.eventually_emerySup_sub_le hb hξ hZ hZξ
    (lt_min (ENNReal.half_pos hε.ne') hη))] with n hn
  have h0 : P {ω | ε / 2 ≤ ‖(X n - Y n) 0 ω‖ₑ} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hW.zero _ (hX n), hW.zero _ (hY n)] with ω h1 h2 h3
    change ε / 2 ≤ ‖X n 0 ω - Y n 0 ω‖ₑ at h3
    rw [h1, h2, sub_self, eNorm_zero] at h3
    exact (ENNReal.half_pos hε.ne').not_ge h3
  calc P {ω | ε ≤ supUpTo T (X n - Y n) ω}
      ≤ emerySup 𝓕 P T (ε / 2) (X n - Y n) + P {ω | ε / 2 ≤ ‖(X n - Y n) 0 ω‖ₑ} := by
        simpa only [ENNReal.add_halves] using
          measure_supUpTo_le_emerySup_add (𝓕 := 𝓕) (P := P) (X n - Y n) T (ε / 2) (ε / 2)
    _ ≤ η := by
        rw [h0, add_zero]
        exact (emerySup_anti T (min_le_left _ _) _).trans (hn.trans (min_le_right _ _))

end MathFinLib.Examples.SameTargetSameWealth
