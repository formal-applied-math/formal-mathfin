/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Bounded representatives of continuous linear functionals on real L¹

On a probability space the real `L²` space embeds continuously in `L¹`. Represent the
restriction of the functional by an `L²` vector. Testing indicators bounds the vector
almost everywhere by the original operator norm. Simple-function induction extends
the representation from `L²` to `L¹`. With the theorem of Hahn and Banach the representation gives
the closure of a linear space in `L¹` from its bounded annihilator.

## Main definitions

* `Lp.toL1OfProb` is the continuous inclusion of real `Lᵖ` in `L¹` for `1 ≤ p`.

## Main results

* `Lp.exists_bounded_dual` represents a continuous linear functional on real `L¹` by a
  function bounded almost everywhere by its operator norm.
* `exists_tendsto_integral_abs_sub_of_annihilator`: an integrable function which is orthogonal to
  the bounded annihilator of a linear space of integrable functions is a limit in `L¹` of functions
  in this space.

## Tags

duality, bounded functions, annihilator, Hahn–Banach theorem, probability measure, MSC 46E30
-/

@[expose] public section

open Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

namespace Lp

/-- On a probability space the inclusion of `Lᵖ` into `L¹` has operator norm at most one. -/
noncomputable def toL1OfProb (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    Lp ℝ p Q →L[ℝ] Lp ℝ 1 Q :=
  let L : Lp ℝ p Q →ₗ[ℝ] Lp ℝ 1 Q :=
    { toFun := fun f ↦ ⟨f.val, Lp.antitone hp.out f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearMap.mkContinuous L 1 (by
    intro f
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_le_eLpNorm_of_exponent_le hp.out))

@[simp] theorem toL1OfProb_indicatorConstLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {s : Set Ω}
    (hs : MeasurableSet s) (hQ : Q s ≠ ∞) (c : ℝ) :
    toL1OfProb p (indicatorConstLp p hs hQ c) = indicatorConstLp 1 hs hQ c := rfl

/-- The `L²` representative of the restriction is bounded almost surely by the dual norm. -/
lemma bound_representative (F : Lp ℝ 1 Q →L[ℝ] ℝ) (Z : Lp ℝ 2 Q)
    (hZ : ∀ g : Lp ℝ 2 Q, F (toL1OfProb 2 g) = ⟪Z, g⟫_ℝ) :
    ∀ᵐ ω ∂Q, ‖Z ω‖ ≤ ‖F‖ := by
  have hb (s : Set Ω) (hs : MeasurableSet s) (hQ : Q s < ∞) :
      |∫ ω in s, Z ω ∂Q| ≤ ‖F‖ * Q.real s := by
    rw [← L2.inner_indicatorConstLp_one hs hQ.ne Z, real_inner_comm, ← hZ,
      toL1OfProb_indicatorConstLp, ← Real.norm_eq_abs]
    have h := F.le_opNorm (indicatorConstLp 1 hs hQ.ne (1 : ℝ))
    simpa [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top] using h
  have hi : Integrable (fun ω ↦ Z ω) Q :=
    memLp_one_iff_integrable.mp ((Lp.memLp Z).mono_exponent (by norm_num))
  have hu : Z ≤ᵐ[Q] (fun _ ↦ ‖F‖) := by
    refine ae_le_of_forall_setIntegral_le hi (integrable_const _) fun s hs hQ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact (abs_le.mp (hb s hs hQ)).2
  have hl : (fun _ ↦ -‖F‖) ≤ᵐ[Q] Z := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hi fun s hs hQ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm, neg_mul]
    exact (abs_le.mp (hb s hs hQ)).1
  filter_upwards [hu, hl] with ω hu' hl'
  exact abs_le.mpr ⟨hl', hu'⟩

/-- Every real continuous functional on `L¹` of a probability space is integration
against an essentially bounded real function. The pointwise bound is the original
operator norm. -/
theorem exists_bounded_dual (F : Lp ℝ 1 Q →L[ℝ] ℝ) :
    ∃ z : Lp ℝ ∞ Q, (∀ᵐ ω ∂Q, ‖z ω‖ ≤ ‖F‖) ∧
      ∀ f : Lp ℝ 1 Q, F f = ∫ ω, z ω * f ω ∂Q := by
  obtain ⟨Z, he⟩ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 Q)).surjective (F.comp (toL1OfProb 2))
  have hZ (g : Lp ℝ 2 Q) : F (toL1OfProb 2 g) = ⟪Z, g⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply, he]
    rfl
  have hb := bound_representative F Z hZ
  have hm := memLp_top_of_bound (Lp.aestronglyMeasurable Z) ‖F‖ hb
  let z := hm.toLp (fun ω ↦ Z ω)
  have hz : z =ᵐ[Q] Z := hm.coeFn_toLp
  let G := (ContinuousLinearMap.mul ℝ ℝ).lpPairing Q ∞ 1 z
  have hG (g : Lp ℝ 1 Q) : G g = ∫ ω, z ω * g ω ∂Q :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral z g
  have h2 (g : Lp ℝ 2 Q) : F (toL1OfProb 2 g) = G (toL1OfProb 2 g) := by
    rw [hZ, L2.inner_def, hG]
    refine integral_congr_ae ?_
    filter_upwards [hz] with ω hω
    rw [hω]
    change g ω * Z ω = Z ω * g ω
    exact mul_comm _ _
  refine ⟨z, ?_, fun f ↦ ?_⟩
  · filter_upwards [hz, hb] with ω hω h
    rwa [hω]
  · rw [← hG]
    refine Lp.induction ENNReal.one_ne_top (fun g ↦ F g = G g) ?_ ?_ ?_ f
    · intro c s hs hQ
      rw [Lp.simpleFunc.coe_indicatorConst, ← toL1OfProb_indicatorConstLp 2]
      exact h2 _
    · intro f g hf hg _ he he'
      rw [map_add, map_add, he, he']
    · exact isClosed_eq F.continuous G.continuous

end Lp

/-- **Approximation in `L¹` from the annihilator.** Let `G` be a linear space of functions which are
integrable for a probability `Q`, and `f` integrable. If `f` is orthogonal to every `Z` with
`|Z| ≤ 1` that is orthogonal to all of `G`, then `f` is a limit in `L¹(Q)` of functions in `G`. -/
theorem exists_tendsto_integral_abs_sub_of_annihilator
    {G : Submodule ℝ (Ω → ℝ)} (hG : ∀ g ∈ G, Integrable g Q) {f : Ω → ℝ} (hf : Integrable f Q)
    (h : ∀ Z : Ω → ℝ, AEStronglyMeasurable Z Q → (∀ᵐ ω ∂Q, |Z ω| ≤ 1) →
      (∀ g ∈ G, ∫ ω, Z ω * g ω ∂Q = 0) → ∫ ω, Z ω * f ω ∂Q = 0) :
    ∃ g : ℕ → Ω → ℝ, (∀ n, g n ∈ G) ∧
      Tendsto (fun n ↦ ∫ ω, |f ω - g n ω| ∂Q) atTop (𝓝 0) := by
  -- the classes of the functions in `G`
  let K : Submodule ℝ (Lp ℝ 1 Q) :=
    { carrier := {x | ∃ g ∈ G, x =ᵐ[Q] g}
      zero_mem' := ⟨0, G.zero_mem, Lp.coeFn_zero ℝ 1 Q⟩
      add_mem' := by
        rintro x y ⟨g, hg, hx⟩ ⟨k, hk, hy⟩
        exact ⟨g + k, G.add_mem hg hk, (Lp.coeFn_add x y).trans (hx.add hy)⟩
      smul_mem' := by
        rintro c x ⟨g, hg, hx⟩
        exact ⟨c • g, G.smul_mem c hg, (Lp.coeFn_smul c x).trans (hx.const_smul c)⟩ }
  have key : hf.toL1 f ∈ closure (K : Set (Lp ℝ 1 Q)) := by
    by_contra hn
    obtain ⟨F, r, hF, hr⟩ := geometric_hahn_banach_closed_point
      K.convex.closure isClosed_closure hn
    have h0 : 0 < r := by simpa using hF 0 (subset_closure K.zero_mem)
    -- a linear functional which is bounded above on `K` vanishes there
    have hK (x : Lp ℝ 1 Q) (hx : x ∈ K) : F x = 0 := by
      by_contra hne
      have h1 := hF (((r + 1) / F x) • x) (subset_closure (K.smul_mem _ hx))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
      linarith
    obtain ⟨z, hz, hzF⟩ := Lp.exists_bounded_dual F
    have hc : 0 < ‖F‖ + 1 := by positivity
    have e {k : Ω → ℝ} (hk : Integrable k Q) :
        ∫ ω, (‖F‖ + 1)⁻¹ * z ω * k ω ∂Q = (‖F‖ + 1)⁻¹ * F (hk.toL1 k) := by
      rw [hzF, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hk.coeFn_toL1] with ω hω
      rw [hω, mul_assoc]
    have h1 := h (fun ω ↦ (‖F‖ + 1)⁻¹ * z ω) ((Lp.aestronglyMeasurable z).const_mul _) (by
      filter_upwards [hz] with ω hω
      rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_one₀ hc]
      exact hω.trans (lt_add_one _).le) fun g hg ↦ by
        rw [e (hG g hg), hK _ ⟨g, hg, (hG g hg).coeFn_toL1⟩, mul_zero]
    rw [e hf, mul_eq_zero, or_iff_right (inv_pos.2 hc).ne'] at h1
    linarith
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 key
  choose g hg hxg using hx
  refine ⟨g, hg, (tendsto_iff_norm_sub_tendsto_zero.1 hlim).congr fun n ↦ ?_⟩
  rw [norm_sub_rev, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toL1 f) (x n), hf.coeFn_toL1, hxg n] with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs]

end MeasureTheory
