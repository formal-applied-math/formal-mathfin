/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A superlinear weight that an integrable function still integrates

An integrable function `w` is a little better than integrable: there is a convex weight `G` that
grows faster than every linear function and for which `G ‖w‖` is still integrable. This is the
theorem of de la Vallée Poussin for one function.

The weight is used to repair exponential moments. If `R` is a finite measure and `dR'` is
`e^(-G ‖w‖) dR`, normalised, then `‖w‖` has all exponential moments under `R'`, whatever it had
under `R`. For a law `Q` under which `G ‖w‖` is integrable, the change from `R` to `R'` changes the
relative entropy by a finite amount.

The proof is short. Choose levels `N k ≥ k` with `∫ (‖w‖ - N k)⁺ ≤ 2⁻ᵏ` and put
`G s = ∑ k, (s - N k)⁺`. The integral of `G ‖w‖` is at most `2`, and above the first `n` levels `G`
has slope at least `n`.

## Main results

* `exists_superlinear_weight`: the weight, for a function with values in a normed group.
* `integrable_exp_mul_norm_tilted`: all exponential moments of `‖w‖` under the weighted measure.

## Tags

de la Vallée Poussin, uniform integrability, exponential moments, exponential tilting, MSC 28A25,
MSC 46E30
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace MathFinLib

variable {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup F]

/-- The mean excess of `‖w‖` over the level `n` tends to zero. -/
theorem tendsto_integral_max_norm_sub {w : Ω → F} (hw : Integrable w μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, max (‖w ω‖ - n) 0 ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ ∫ ω, max (‖w ω‖ - n) 0 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖w ω‖)
      (fun n ↦ ((hw.1.norm.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const))
      hw.norm (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖w ω‖⌉₊] with n hn
      exact (max_eq_right (sub_nonpos.2 (Nat.ceil_le.1 hn))).symm
  simpa using h

/-- **De la Vallée Poussin's weight for one integrable function.** There is a convex, continuous and
nondecreasing `G ≥ 0` for which `G ‖w‖` is integrable and which outgrows every linear function. -/
theorem exists_superlinear_weight {w : Ω → F} (hw : Integrable w μ) :
    ∃ G : ℝ → ℝ, ConvexOn ℝ univ G ∧ Continuous G ∧ Monotone G ∧ (∀ s, 0 ≤ G s) ∧
      Integrable (fun ω ↦ G ‖w ω‖) μ ∧ ∀ t, ∃ C, ∀ s, 0 ≤ s → t * s ≤ G s + C := by
  have hN : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ ∫ ω, max (‖w ω‖ - n) 0 ∂μ ≤ (1 / 2) ^ k := fun k ↦
    ((eventually_ge_atTop k).and
      ((tendsto_integral_max_norm_sub hw).eventually_le_const (by positivity))).exists
  choose N hkN hN using hN
  -- Only finitely many terms of the sum differ from zero.
  have hzero : ∀ (s : ℝ) (k : ℕ), k ∉ Finset.range ⌈s⌉₊ → max (s - N k) 0 = 0 := fun s k hk ↦ by
    have h1 : s ≤ k := Nat.ceil_le.1 (not_lt.1 (Finset.mem_range.not.1 hk))
    have h2 : (k : ℝ) ≤ N k := mod_cast hkN k
    exact max_eq_right (by linarith)
  have hsum : ∀ s : ℝ, Summable fun k ↦ max (s - N k) 0 := fun s ↦
    summable_of_ne_finset_zero (hzero s)
  set G : ℝ → ℝ := fun s ↦ ∑' k, max (s - N k) 0 with hG
  have hconv : ConvexOn ℝ univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [hG, smul_eq_mul]
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((hsum x).mul_left a).tsum_add ((hsum y).mul_left b)]
    refine (hsum _).tsum_le_tsum (fun k ↦ ?_) (((hsum x).mul_left a).add ((hsum y).mul_left b))
    refine max_le ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (x - N k) 0) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (y - N k) 0) hb
    have h3 : (N k : ℝ) = a * N k + b * N k := by rw [← add_mul, hab, one_mul]
    linarith
  have hcont : Continuous G := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  refine ⟨G, hconv, hcont, fun x y hxy ↦ (hsum x).tsum_le_tsum
    (fun k ↦ max_le_max_right 0 (by linarith)) (hsum y),
    fun s ↦ tsum_nonneg fun k ↦ le_max_right _ _, ?_, fun t ↦ ?_⟩
  · have hint : ∀ k, Integrable (fun ω ↦ max (‖w ω‖ - N k) 0) μ := fun k ↦
      hw.norm.mono' ((hw.1.norm.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [((N k).cast_nonneg : (0 : ℝ) ≤ N k)]) (norm_nonneg _))
    refine ⟨hcont.comp_aestronglyMeasurable hw.1.norm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ tsum_nonneg fun k ↦ le_max_right _ _)]
    calc ∫⁻ ω, ENNReal.ofReal (G ‖w ω‖) ∂μ
        = ∫⁻ ω, ∑' k, ENNReal.ofReal (max (‖w ω‖ - N k) 0) ∂μ :=
          lintegral_congr fun ω ↦
            ENNReal.ofReal_tsum_of_nonneg (fun k ↦ le_max_right _ _) (hsum ‖w ω‖)
      _ = ∑' k, ENNReal.ofReal (∫ ω, max (‖w ω‖ - N k) 0 ∂μ) := by
          rw [lintegral_tsum fun k ↦ (hint k).1.aemeasurable.ennreal_ofReal]
          exact tsum_congr fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hint k)
            (ae_of_all _ fun ω ↦ le_max_right _ _)).symm
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2) ^ k) :=
          tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hN k)
      _ < ⊤ := (summable_geometric_two.tsum_ofReal_lt_top)
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    refine ⟨∑ k ∈ Finset.range n, (N k : ℝ), fun s hs ↦ ?_⟩
    calc t * s ≤ n * s := mul_le_mul_of_nonneg_right hn hs
      _ = ∑ k ∈ Finset.range n, (s - N k) + ∑ k ∈ Finset.range n, (N k : ℝ) := by
          rw [← Finset.sum_add_distrib]; simp
      _ ≤ G s + ∑ k ∈ Finset.range n, (N k : ℝ) := by
          gcongr
          exact (Finset.sum_le_sum fun k _ ↦ le_max_left _ _).trans
            ((hsum s).sum_le_tsum _ fun k _ ↦ le_max_right _ _)

/-- A superlinear weight makes all exponentials integrable under a finite measure. -/
theorem integrable_exp_mul_norm_sub [IsFiniteMeasure μ] {w : Ω → F}
    (hw : AEStronglyMeasurable w μ) {G : ℝ → ℝ} (hG : Measurable G)
    (h : ∀ t, ∃ C, ∀ s, 0 ≤ s → t * s ≤ G s + C) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ‖w ω‖ - G ‖w ω‖)) μ := by
  obtain ⟨C, hC⟩ := h t
  have hm : AEMeasurable (fun ω ↦ ‖w ω‖) μ := hw.norm.aemeasurable
  refine (integrable_const (Real.exp C)).mono'
    ((hm.const_mul t).sub (hG.comp_aemeasurable hm)).exp.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.2 (sub_le_iff_le_add'.2 (hC _ (norm_nonneg _)))

/-- **All exponential moments after weighting.** Under the finite measure `μ`, weighted with
`e^(-G ‖w‖)` for a superlinear `G`, the norm of `w` has all exponential moments. -/
theorem integrable_exp_mul_norm_tilted [IsFiniteMeasure μ] {w : Ω → F}
    (hw : AEStronglyMeasurable w μ) {G : ℝ → ℝ} (hG : Measurable G)
    (h : ∀ t, ∃ C, ∀ s, 0 ≤ s → t * s ≤ G s + C) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ‖w ω‖)) (μ.tilted fun ω ↦ -G ‖w ω‖) := by
  have h0 : Integrable (fun ω ↦ Real.exp (-G ‖w ω‖)) μ := by
    simpa using integrable_exp_mul_norm_sub hw hG h 0
  rw [integrable_tilted_iff h0]
  refine (integrable_exp_mul_norm_sub hw hG h t).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [smul_eq_mul]
  rw [← Real.exp_add]
  ring_nf

end MathFinLib
