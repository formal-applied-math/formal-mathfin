/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.DominatedLimit
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Limits of martingales with a common lower bound

An adapted process obtained as a date-wise almost sure limit of martingales
starting at zero need not be a martingale. A common lower bound gives a
supermartingale. Fatou's lemma gives integrability. The conditional inequality
passes to the limit by capping the processes, first with a fixed cap and
then letting that cap increase. If initial and final expectations agree the
limit is a martingale.

## Main results

* `supermartingale_of_lower_bounded_limits` allows a common lower bound.
* `Supermartingale.integral_nonpos_of_bot`, `Supermartingale.ae_eq_zero_of_nonneg`: a
  supermartingale which starts at `0` has nonpositive means and vanishes at every time at which it
  is nonnegative.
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

/-- Fatou's lemma for integrability when the means vanish and all losses are bounded. -/
lemma integrable_of_tendsto_of_zero_mean {f : Ω → ℝ} {u : ℕ → Ω → ℝ} {b : ℝ}
    (hf : AEStronglyMeasurable f Q) (hi : ∀ n, Integrable (u n) Q)
    (he : ∀ n, ∫ ω, u n ω ∂Q = 0) (hb : ∀ n, ∀ᵐ ω ∂Q, b ≤ u n ω)
    (ht : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) : Integrable f Q := by
  let v (n : ℕ) (ω : Ω) := u n ω - b
  have hv (n) : Integrable (v n) Q := (hi n).sub (integrable_const b)
  have hc (n) : eLpNorm (v n) 1 Q = ENNReal.ofReal (0 - ∫ _ : Ω, b ∂Q) := by
    have hn : 0 ≤ᵐ[Q] v n := (hb n).mono fun _ h ↦ sub_nonneg.mpr h
    rw [eLpNorm_one_eq_lintegral_eNorm (hv n).aestronglyMeasurable,
      lintegral_congr_ae (hn.mono fun _ h ↦ Real.eNorm_of_nonneg h),
      ← ofReal_integral_eq_lintegral_ofReal (hv n) hn]
    simp only [v, integral_sub (hi n) (integrable_const b), he]
  have hl : MemLp (fun ω ↦ f ω - b) 1 Q := by
    have h := hf.sub (aestronglyMeasurable_const (b := b))
    refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := ℕ)) (f := v)
      (Eventually.of_forall fun n ↦ (hc n).le) (fun n ↦ (hv n).aestronglyMeasurable)
      h ?_) ENNReal.ofReal_lt_top
    exact ht.mono fun _ hω ↦ hω.sub_const _
  exact ((memLp_one_iff_integrable.mp hl).add (integrable_const b)).congr
    (ae_of_all _ fun ω ↦ sub_add_cancel (f ω) b)

variable [OrderBot I]

/-- Date-wise convergence with a common loss bound gives a supermartingale.
No continuity of the filtration or of the paths is needed. -/
theorem supermartingale_of_lower_bounded_limits (ha : StronglyAdapted 𝓕 X)
    (hm : ∀ n, Martingale (Y n) 𝓕 Q) (h₀ : ∀ n, Y n ⊥ =ᵐ[Q] 0)
    {b : ℝ} (hb : ∀ n t, ∀ᵐ ω ∂Q, b ≤ Y n t ω)
    (ht : ∀ t, ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Y n t ω) atTop (𝓝 (X t ω))) :
    Supermartingale X 𝓕 Q := by
  have hi (t) : Integrable (X t) Q := by
    refine integrable_of_tendsto_of_zero_mean ((ha t).mono (𝓕.le t)).aestronglyMeasurable
      (u := fun n ↦ Y n t) (fun n ↦ (hm n).integrable t) ?_ (fun n ↦ hb n t) (ht t)
    intro n
    have h := ((hm n).setIntegral_eq (bot_le (a := t)) MeasurableSet.univ).symm
    simp only [setIntegral_univ] at h
    exact h.trans (integral_eq_zero_of_ae (h₀ n))
  let cap (k : ℕ) (Z : I → Ω → ℝ) := -Z ⊔ (fun _ _ ↦ -(k : ℝ))
  have hcap (k : ℕ) : Submartingale (cap k X) 𝓕 Q := by
    have hk := (martingale_const 𝓕 Q (-(k : ℝ))).submartingale
    refine Submartingale.of_dominated_limits (Y := fun n ↦ cap k (Y n))
      (fun t ↦ @StronglyMeasurable.sup _ _ _ _ (𝓕 t) _ _ _ (ha.neg t) stronglyMeasurable_const)
      (fun n ↦ (hm n).supermartingale.neg.sup hk) ?_ ?_
    · intro t
      refine ⟨fun _ ↦ |b| + k, integrable_const _, fun n ↦ ?_⟩
      filter_upwards [hb n t] with ω hw
      change ‖max (-(Y n t ω)) (-(k : ℝ))‖ ≤ _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_max_of_le_right (neg_le_neg (le_add_of_nonneg_left (abs_nonneg _)))
      · exact max_le (by linarith [neg_le_abs b, Nat.cast_nonneg (α := ℝ) k])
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
