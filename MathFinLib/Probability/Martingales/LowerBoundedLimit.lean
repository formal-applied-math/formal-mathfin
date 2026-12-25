/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Analysis.FatouLowerBound
public import MathFinLib.Probability.Martingales.DominatedLimit
public import MathFinLib.Probability.Martingales.MartingaleFrozen

/-!
# Limits of supermartingales with a common lower bound

An adapted process obtained as a date-wise almost sure limit of martingales
starting at zero need not be a martingale. An integrable random variable below
all of them at each date gives a supermartingale, and the same holds for limits
of supermartingales whose initial means are bounded above. Fatou's lemma gives
integrability. The conditional inequality passes to the limit by capping the
processes, first with a fixed cap and then letting that cap increase. If initial
and final expectations agree the limit is a martingale.

## Main results

* `supermartingale_of_lower_bounded_limits`: limits of supermartingales which have, at each date, a
  common integrable lower bound are supermartingales.
* `Supermartingale.integral_nonpos_of_bot`, `Supermartingale.ae_eq_zero_of_nonneg`: a
  supermartingale which starts at `0` has nonpositive means and vanishes at every time at which it
  is nonnegative.
* `Supermartingale.martingale_min_of_integral_le`: a supermartingale whose mean at the time `T` is
  not below its mean at the start is a martingale up to `T`.
* `Supermartingale.martingale_of_integral_top_eq_bot` upgrades the conclusion under equality.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

Fatou lemma, supermartingale, martingale, dominated convergence, MSC 60G44, MSC 60G42
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsFiniteMeasure Q]
    [Preorder I] {𝓕 : Filtration I m} {X : I → Ω → ℝ} {Y : ℕ → I → Ω → ℝ}

variable [OrderBot I]

/-- **Limits of supermartingales.** Let supermartingales whose initial means are at most `c`
converge almost surely at each date to an adapted process. If at each date one integrable random
variable is a lower bound for all of them, then the limit is a supermartingale. No continuity of the
filtration or of the paths is needed. -/
theorem supermartingale_of_lower_bounded_limits (ha : StronglyAdapted 𝓕 X)
    (hm : ∀ n, Supermartingale (Y n) 𝓕 Q) {c : ℝ} (h₀ : ∀ n, ∫ ω, Y n ⊥ ω ∂Q ≤ c)
    (hb : ∀ t, ∃ B : Ω → ℝ, Integrable B Q ∧ ∀ n, ∀ᵐ ω ∂Q, B ω ≤ Y n t ω)
    (ht : ∀ t, ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Y n t ω) atTop (𝓝 (X t ω))) :
    Supermartingale X 𝓕 Q := by
  have hi (t) : Integrable (X t) Q := by
    obtain ⟨B, hB, hBt⟩ := hb t
    refine (integrable_and_integral_le_of_tendsto (fun n ↦ (hm n).integrable t) hB hBt
      (b := fun _ ↦ c) (.of_forall fun n ↦ ?_) tendsto_const_nhds (ht t)).1
    simpa only [setIntegral_univ] using
      ((hm n).setIntegral_le (bot_le (a := t)) MeasurableSet.univ).trans
        (by simpa only [setIntegral_univ] using h₀ n)
  let cap (k : ℕ) (Z : I → Ω → ℝ) := -Z ⊔ (fun _ _ ↦ -(k : ℝ))
  have hcap (k : ℕ) : Submartingale (cap k X) 𝓕 Q := by
    have hk := (martingale_const 𝓕 Q (-(k : ℝ))).submartingale
    refine Submartingale.of_dominated_limits (Y := fun n ↦ cap k (Y n))
      (fun t ↦ @StronglyMeasurable.sup _ _ _ _ (𝓕 t) _ _ _ (ha.neg t) stronglyMeasurable_const)
      (fun n ↦ (hm n).neg.sup hk) ?_ ?_
    · intro t
      obtain ⟨B, hB, hBt⟩ := hb t
      refine ⟨fun ω ↦ |B ω| + k, hB.abs.add (integrable_const _), fun n ↦ ?_⟩
      filter_upwards [hBt n] with ω hw
      change ‖max (-(Y n t ω)) (-(k : ℝ))‖ ≤ _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_max_of_le_right (neg_le_neg (le_add_of_nonneg_left (abs_nonneg _)))
      · exact max_le (by linarith [neg_le_abs (B ω), Nat.cast_nonneg (α := ℝ) k])
          ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (by positivity))
    · exact fun t ↦ (ht t).mono fun _ h ↦ h.neg.max tendsto_const_nhds
  have hs : Submartingale (-X) 𝓕 Q := by
    refine Submartingale.of_dominated_limits ha.neg hcap ?_ ?_
    · intro t
      refine ⟨fun ω ↦ ‖X t ω‖, (hi t).norm, fun n ↦ ae_of_all _ fun ω ↦ ?_⟩
      change ‖max (-(X t ω)) (-(n : ℝ))‖ ≤ ‖X t ω‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      exact ⟨le_max_of_le_left (neg_le_neg (le_abs_self _)), max_le (neg_le_abs _)
        ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _))⟩
    · refine fun t ↦ ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (X t ω))]
        with k hk
      exact (max_eq_left (neg_le_neg hk)).symm
  simpa only [neg_neg] using hs.neg

/-- A supermartingale which starts at `0` has nonpositive means. -/
theorem Supermartingale.integral_nonpos_of_bot (h : Supermartingale X 𝓕 Q) (h₀ : X ⊥ =ᵐ[Q] 0)
    (t : I) : ∫ ω, X t ω ∂Q ≤ 0 := by
  have h1 := h.setIntegral_le (bot_le (a := t)) MeasurableSet.univ
  simp only [setIntegral_univ] at h1
  exact h1.trans_eq (integral_eq_zero_of_ae h₀)

/-- A supermartingale which starts at `0` vanishes at every time at which it is nonnegative. -/
theorem Supermartingale.ae_eq_zero_of_nonneg (h : Supermartingale X 𝓕 Q) (h₀ : X ⊥ =ᵐ[Q] 0)
    {t : I} (ht : 0 ≤ᵐ[Q] X t) : X t =ᵐ[Q] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae ht (h.integrable t)).1
    (le_antisymm (h.integral_nonpos_of_bot h₀ t) (integral_nonneg_of_ae ht))

/-- **A supermartingale whose mean has not decreased up to the time `T` is a martingale up to
`T`.** -/
theorem Supermartingale.martingale_min_of_integral_le {I : Type*} [LinearOrder I] [OrderBot I]
    {𝓕 : Filtration I m} {X : I → Ω → ℝ} {T : I} (h : Supermartingale X 𝓕 Q)
    (he : ∫ ω, X ⊥ ω ∂Q ≤ ∫ ω, X T ω ∂Q) : Martingale (fun t ↦ X (min t T)) 𝓕 Q := by
  have hle {i j : I} (hij : i ≤ j) : ∫ ω, X j ω ∂Q ≤ ∫ ω, X i ω ∂Q := by
    simpa only [setIntegral_univ] using h.setIntegral_le hij .univ
  refine MathFinLib.martingale_min_iff.2 ⟨fun t _ ↦ h.stronglyAdapted t, fun t _ ↦ h.integrable t,
    fun s t hst ht ↦ .symm ?_⟩
  refine (integral_eq_iff_of_ae_le integrable_condExp (h.integrable s) (h.condExp_ae_le hst)).1 ?_
  rw [integral_condExp (𝓕.le s)]
  exact le_antisymm (hle hst) ((hle bot_le).trans (he.trans (hle ht)))

/-- A supermartingale whose endpoint means agree is a martingale. -/
theorem Supermartingale.martingale_of_integral_top_eq_bot [OrderTop I]
    (h : Supermartingale X 𝓕 Q) (he : (∫ ω, X ⊤ ω ∂Q) = ∫ ω, X ⊥ ω ∂Q) :
    Martingale X 𝓕 Q := by
  have hle {i j : I} (hij : i ≤ j) : (∫ ω, X j ω ∂Q) ≤ ∫ ω, X i ω ∂Q := by
    simpa only [setIntegral_univ] using h.setIntegral_le hij MeasurableSet.univ
  refine ⟨h.stronglyAdapted, fun i j hij ↦
    (integral_eq_iff_of_ae_le integrable_condExp (h.integrable i) (h.condExp_ae_le hij)).mp ?_⟩
  rw [integral_condExp (𝓕.le i)]
  exact le_antisymm (hle hij) ((hle bot_le).trans (he ▸ hle le_top))

end MeasureTheory
