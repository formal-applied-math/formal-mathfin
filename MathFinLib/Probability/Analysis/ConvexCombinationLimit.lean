/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import BrownianMotion.StochasticIntegral.Komlos

/-!
# Almost sure limits of convex combinations of nonnegative functions

A sequence of nonnegative functions with bounded integrals on a finite measure space need not have
an almost surely convergent subsequence, but suitable convex combinations of its tails converge
almost surely to a finite limit. No uniform integrability is asked, so mass may be lost: the
integral of the limit can be smaller than every integral of the sequence.

The combinations nearly minimise `g ↦ ∫ exp (-g)` over the convex hulls of the tails
(`komlos_convex` of the BrownianMotion package). The convexity defect of this functional at two
points is `½ ∫ (exp (-g / 2) - exp (-h / 2))²`, so the functions `exp (-g / 2)` form a Cauchy
sequence in `L²`, and a subsequence converges almost surely. The bound on the integrals and
Fatou's lemma keep the limit of `g` finite.

## Main results

* `integral_sq_exp_neg_half_sub`: the convexity defect of `g ↦ ∫ exp (-g)` at a midpoint.
* `exists_convexHull_tendsto_ae_of_integral_le`: convex combinations of the tails that converge
  almost surely to a finite nonnegative limit.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Lemma A1.1 (the case of bounded integrals)

## Tags

convex combinations, almost sure convergence, Komlós theorem, Fatou's lemma, MSC 60F15, MSC 46E30
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- The convexity defect of `g ↦ ∫ exp (-g)` at the midpoint of two functions is half the squared
`L²` distance of `exp (-g / 2)` and `exp (-h / 2)`. The two integrals have to be finite. The measure
is arbitrary. -/
theorem integral_sq_exp_neg_half_sub {g h : Ω → ℝ} (hg : Integrable (fun ω ↦ Real.exp (-g ω)) μ)
    (hh : Integrable (fun ω ↦ Real.exp (-h ω)) μ) :
    ∫ ω, (Real.exp (-g ω / 2) - Real.exp (-h ω / 2)) ^ 2 ∂μ =
      ∫ ω, Real.exp (-g ω) ∂μ + ∫ ω, Real.exp (-h ω) ∂μ -
        2 * ∫ ω, Real.exp (-((g ω + h ω) / 2)) ∂μ := by
  have hsq (x : ℝ) : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hmem {k : Ω → ℝ} (hk : Integrable (fun ω ↦ Real.exp (-k ω)) μ) :
      MemLp (fun ω ↦ Real.exp (-k ω / 2)) 2 μ :=
    (memLp_two_iff_integrable_sq (by
      simpa only [Real.exp_half] using Real.continuous_sqrt.comp_aestronglyMeasurable hk.1)).2
      (by simpa only [hsq] using hk)
  have hmul (ω : Ω) : Real.exp (-g ω / 2) * Real.exp (-h ω / 2) =
      Real.exp (-((g ω + h ω) / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hgh : Integrable (fun ω ↦ Real.exp (-((g ω + h ω) / 2))) μ := by
    simpa only [Pi.mul_def, hmul] using (hmem hg).integrable_mul (hmem hh)
  rw [← integral_const_mul, ← integral_add hg hh]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    (integral_sub (hg.add hh) (hgh.const_mul 2))
  dsimp only [Pi.add_apply]
  rw [sub_sq, hsq, hsq, mul_assoc, hmul]
  ring

/-- **Convex combinations with an almost sure finite limit.** Let `f n` be almost surely
nonnegative integrable functions on a finite measure space with `∫ f n ≤ C` for all `n`. Then there
are convex combinations `g n` of `f n, f (n + 1), …` and a nonnegative measurable `W` with
`g n → W` almost surely. Convergence of the integrals is not claimed. -/
theorem exists_convexHull_tendsto_ae_of_integral_le [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {C : ℝ}
    (hf0 : ∀ n, 0 ≤ᵐ[μ] f n) (hf : ∀ n, Integrable (f n) μ) (hC : ∀ n, ∫ ω, f n ω ∂μ ≤ C) :
    ∃ (g : ℕ → Ω → ℝ) (W : Ω → ℝ), (∀ n, g n ∈ convexHull ℝ (range fun m ↦ f (n + m))) ∧
      Measurable W ∧ 0 ≤ᵐ[μ] W ∧ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (W ω)) := by
  -- the properties kept by convex combinations
  let D : Set (Ω → ℝ) := {h | 0 ≤ᵐ[μ] h ∧ Integrable h μ ∧ ∫ ω, h ω ∂μ ≤ C}
  have hD : Convex ℝ D := by
    rintro h ⟨h0, hi, hc⟩ k ⟨k0, ki, kc⟩ a b ha hb hab
    refine ⟨?_, (hi.smul a).add (ki.smul b), ?_⟩
    · filter_upwards [h0, k0] with ω h1 h2
      exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
    · have h1 : ∫ ω, (a • h + b • k) ω ∂μ = a * (∫ ω, h ω ∂μ) + b * ∫ ω, k ω ∂μ := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [integral_add (hi.const_mul a) (ki.const_mul b), integral_const_mul, integral_const_mul]
      rw [h1]
      calc a * (∫ ω, h ω ∂μ) + b * ∫ ω, k ω ∂μ ≤ a * C + b * C :=
            add_le_add (mul_le_mul_of_nonneg_left hc ha) (mul_le_mul_of_nonneg_left kc hb)
        _ = C := by rw [← add_mul, hab, one_mul]
  have hhull {h : Ω → ℝ} {n : ℕ} (hh : h ∈ convexHull ℝ (range fun m ↦ f (n + m))) : h ∈ D :=
    convexHull_min (t := D) (range_subset_iff.2 fun m ↦ ⟨hf0 _, hf _, hC _⟩) hD hh
  -- nearly minimise `∫ exp (-g)` over the hulls of the tails
  obtain ⟨g₀, hg₀, hdefect⟩ := komlos_convex ℝ (f := f)
    (φ := fun h ↦ ∫ ω, Real.exp (-h ω) ∂μ) (fun h ↦ integral_nonneg fun ω ↦ (Real.exp_pos _).le)
    ⟨μ.real univ, fun n ↦ by
      have h1 : ∫ ω, Real.exp (-f n ω) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) (integrable_const _)
          ((hf0 n).mono fun ω hω ↦ Real.exp_le_one_iff.2 (neg_nonpos.2 hω))
      simpa using h1⟩
  have hg₀D (n : ℕ) : g₀ n ∈ D := hhull (hg₀ n)
  have hexp (n : ℕ) : Integrable (fun ω ↦ Real.exp (-g₀ n ω)) μ := Integrable.of_bound
    (Real.continuous_exp.comp_aestronglyMeasurable (hg₀D n).2.1.aestronglyMeasurable.neg) 1
    ((hg₀D n).1.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 hω))
  choose N hN using fun k : ℕ ↦ hdefect (((1 / 2 : ℝ) ^ k) ^ 2 / 2) (by positivity)
  -- a subsequence along which `exp (-g / 2)` is Cauchy at a summable rate
  obtain ⟨s, hs, hsN⟩ : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ k, N k ≤ s k := by
    refine ⟨fun k ↦ k + ∑ i ∈ Finset.range (k + 1), N i, strictMono_nat_of_lt_succ fun k ↦ ?_,
      fun k ↦ ?_⟩
    · rw [Finset.sum_range_succ _ (k + 1)]
      omega
    · dsimp only
      rw [Finset.sum_range_succ]
      omega
  let a (k : ℕ) (ω : Ω) : ℝ := Real.exp (-g₀ (s k) ω / 2)
  have ham (k : ℕ) : AEStronglyMeasurable (a k) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (((hg₀D (s k)).2.1.aestronglyMeasurable.neg).mul_const (2 : ℝ)⁻¹ |>.congr
        (ae_of_all _ fun ω ↦ by simp [div_eq_mul_inv]))
  have ha1 (k : ℕ) : ∀ᵐ ω ∂μ, ‖a k ω‖ ≤ 1 := by
    filter_upwards [(hg₀D (s k)).1] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h0 : 0 ≤ g₀ (s k) ω := hω
    exact Real.exp_le_one_iff.2 (by linarith)
  have hcauchy (k n l : ℕ) (hn : k ≤ n) (hl : k ≤ l) :
      eLpNorm (a n - a l) 2 μ < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    have hmem : MemLp (a n - a l) 2 μ := (memLp_top_of_bound ((ham n).sub (ham l)) 2 (by
      filter_upwards [ha1 n, ha1 l] with ω h1 h2
      exact (norm_sub_le _ _).trans (by linarith))).mono_exponent le_top
    have hsq := integral_sq_exp_neg_half_sub (hexp (s n)) (hexp (s l))
    have hlt := hN k (s n) (s l) ((hsN k).trans (hs.monotone hn)) ((hsN k).trans (hs.monotone hl))
    have hmid : ∫ ω, Real.exp (-((2 : ℝ)⁻¹ • (g₀ (s n) + g₀ (s l))) ω) ∂μ =
        ∫ ω, Real.exp (-((g₀ (s n) ω + g₀ (s l) ω) / 2)) ∂μ := by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hint : ∫ ω, ‖(a n - a l) ω‖ ^ (2 : ℝ≥0∞).toReal ∂μ < ((1 / 2 : ℝ) ^ k) ^ 2 := by
      calc ∫ ω, ‖(a n - a l) ω‖ ^ (2 : ℝ≥0∞).toReal ∂μ
          = ∫ ω, (Real.exp (-g₀ (s n) ω / 2) - Real.exp (-g₀ (s l) ω / 2)) ^ 2 ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            simp [a]
        _ < ((1 / 2 : ℝ) ^ k) ^ 2 := by rw [hsq]; linarith
    calc (∫ ω, ‖(a n - a l) ω‖ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
        < (((1 / 2 : ℝ) ^ k) ^ 2) ^ ((2 : ℝ≥0∞).toReal)⁻¹ :=
          Real.rpow_lt_rpow (integral_nonneg fun ω ↦ by positivity) hint (by norm_num)
      _ = (1 / 2 : ℝ) ^ k := by
          rw [ENNReal.toReal_ofNat, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ k) 2,
            ← Real.rpow_mul (by positivity)]
          norm_num
  have hsum : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hlim := Lp.ae_tendsto_of_cauchy_eLpNorm ham one_le_two hsum hcauchy
  -- the bound on the integrals keeps the limit of `g` finite
  have hfin : ∀ᵐ ω ∂μ, liminf (fun k ↦ ENNReal.ofReal (g₀ (s k) ω)) atTop < ∞ := by
    refine ae_lt_top' (AEMeasurable.liminf fun k ↦
      (hg₀D (s k)).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ne_top_of_le_ne_top
        (ENNReal.ofReal_ne_top (r := C)) ((lintegral_liminf_le' fun k ↦
          (hg₀D (s k)).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans ?_))
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hg₀D (s k)).2.1 (hg₀D (s k)).1]
    exact ENNReal.ofReal_le_ofReal (hg₀D (s k)).2.2
  have hconv : ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun k ↦ g₀ (s k) ω) atTop (𝓝 l) := by
    filter_upwards [hlim, hfin] with ω ⟨l, hl⟩ hω
    have hg (k : ℕ) : g₀ (s k) ω = -2 * Real.log (a k ω) := by
      simp only [a, Real.log_exp]
      ring
    have hl0 : l ≠ 0 := by
      rintro rfl
      have h1 : Tendsto (fun k ↦ g₀ (s k) ω) atTop atTop := by
        have h2 : Tendsto (fun k ↦ Real.log (a k ω)) atTop atBot :=
          Real.tendsto_log_nhdsGT_zero.comp
            (tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall fun k ↦ Real.exp_pos _⟩)
        simp only [hg]
        exact h2.const_mul_atBot_of_neg (by norm_num)
      exact hω.ne (ENNReal.tendsto_ofReal_atTop.comp h1).liminf_eq
    refine ⟨-2 * Real.log l, ?_⟩
    simp only [hg]
    exact (hl.log hl0).const_mul (-2)
  obtain ⟨W, hWm, hW⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun k ↦ (hg₀D (s k)).2.1.aestronglyMeasurable) hconv
  refine ⟨fun k ↦ g₀ (s k), W, fun k ↦ convexHull_mono ?_ (hg₀ (s k)), hWm.measurable, ?_, hW⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨s k - k + i, by
      have := hs.id_le k
      simp only [id_eq] at this
      dsimp only
      congr 1
      omega⟩
  · filter_upwards [hW, ae_all_iff.2 fun k ↦ (hg₀D (s k)).1] with ω h1 h2
    exact ge_of_tendsto' h1 h2

end MeasureTheory
