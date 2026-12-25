/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.FiniteMeasureCauchySchwarz
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The running maximum of a path

`runningSup f t` is the maximum of `‖f s‖` over `s ≤ t`, for a path `f` in a normed group. It has
its values in `ℝ≥0∞`, so it is defined for every path and its moments can be written before they are
known to be finite. For a continuous path a dense sequence of times is enough, and so the running
maximum of a continuous process is measurable.

## Main definitions

* `MathFinLib.runningSup`: the maximum of the norm of a path up to a time, in `ℝ≥0∞`.

## Main results

* `MathFinLib.runningSup_eq_iSup_denseSeq`: a dense sequence of times is enough.
* `MathFinLib.aemeasurable_runningSup`, `MathFinLib.measurable_runningSup`: measurability.
* `MathFinLib.iSup_runningSup`: the limit is the maximum over all times.
* `MathFinLib.tendsto_of_runningSup_sub`: convergence in the space of continuous paths.
* `MathFinLib.lintegral_runningSup_sub_sq_le`: the distance of two processes, by the maximum in mean
  square, through a third one.
* `MathFinLib.ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero`: two processes agree up to `T` if
  the maximum of their distance on `[0, T]` is zero in mean square.
* `MathFinLib.memLp_two_toReal_runningSup`: with a finite second moment the maximum is a
  square-integrable bound for the path.

## Tags

running maximum, continuous process, compact convergence, measurability, MSC 60G17
-/

@[expose] public section

noncomputable section

namespace MathFinLib

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- The maximum of the norm of a path up to time `t`, in `ℝ≥0∞`. -/
def runningSup (f : ℝ≥0 → E) (t : ℝ≥0) : ℝ≥0∞ := ⨆ s ≤ t, ‖f s‖ₑ

theorem enorm_le_runningSup (f : ℝ≥0 → E) {s t : ℝ≥0} (h : s ≤ t) : ‖f s‖ₑ ≤ runningSup f t :=
  le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖f s‖ₑ) s h

theorem runningSup_le {f : ℝ≥0 → E} {t : ℝ≥0} {c : ℝ≥0∞} (h : ∀ s ≤ t, ‖f s‖ₑ ≤ c) :
    runningSup f t ≤ c := iSup₂_le h

theorem runningSup_mono (f : ℝ≥0 → E) : Monotone (runningSup f) := fun _ _ h ↦
  runningSup_le fun _ hs ↦ enorm_le_runningSup f (hs.trans h)

/-- The running maximum up to `T` depends on the path up to `T` only. -/
theorem runningSup_congr {f g : ℝ≥0 → E} {T : ℝ≥0} (h : ∀ t ≤ T, f t = g t) :
    runningSup f T = runningSup g T :=
  iSup_congr fun t ↦ iSup_congr fun ht ↦ by rw [h t ht]

/-- The limit of the running maximum is the maximum over all times. -/
theorem iSup_runningSup (f : ℝ≥0 → E) : ⨆ t, runningSup f t = ⨆ t, ‖f t‖ₑ :=
  le_antisymm (iSup_le fun _ ↦ runningSup_le fun s _ ↦ le_iSup (fun t ↦ ‖f t‖ₑ) s)
    (iSup_mono fun _ ↦ enorm_le_runningSup f le_rfl)

/-- A quantity of affine growth in the value of a path has affine growth in its running maximum. -/
theorem enorm_le_mul_runningSup_add_one {F : Type*} [NormedAddCommGroup F] {f : ℝ≥0 → E} {t : ℝ≥0}
    {z : F} {C : ℝ≥0} (h : ‖z‖ ≤ C * (‖f t‖ + 1)) :
    ‖z‖ₑ ≤ C * (runningSup f t + (1 : ℝ≥0)) := by
  have h1 := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_add (norm_nonneg _) zero_le_one,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one, ofReal_norm, ofReal_norm, ← ENNReal.coe_one]
    at h1
  exact h1.trans (mul_le_mul_right (add_le_add (enorm_le_runningSup f le_rfl) le_rfl) _)

/-- Paths converge in the space of paths when on each `[0, N]` the maximum of the distance tends to
zero. -/
theorem tendsto_of_runningSup_sub {κ : Type*} {l : Filter κ} {f : κ → C(ℝ≥0, E)} {x : C(ℝ≥0, E)}
    (h : ∀ N : ℕ, Tendsto (fun n ↦ runningSup (fun t ↦ f n t - x t) N) l (𝓝 0)) :
    Tendsto f l (𝓝 x) := by
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun S hS ↦ ?_
  obtain ⟨M, hM⟩ := hS.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [(h N).eventually_lt_const hε] with n hn s hs
  rw [edist_comm, eDist_eq_eNorm_sub]
  exact (enorm_le_runningSup (fun t ↦ f n t - x t) ((hM hs).trans hN)).trans_lt hn

/-- For a continuous path a dense sequence of times is enough. -/
theorem runningSup_eq_iSup_denseSeq {f : ℝ≥0 → E} {t : ℝ≥0} (hf : ContinuousOn f (Icc 0 t)) :
    runningSup f t = ⨆ n, ‖f (min (TopologicalSpace.denseSeq ℝ≥0 n) t)‖ₑ := by
  refine le_antisymm (runningSup_le fun s hs ↦ ?_)
    (iSup_le fun n ↦ enorm_le_runningSup f (min_le_right _ _))
  set c := ⨆ n, ‖f (min (TopologicalSpace.denseSeq ℝ≥0 n) t)‖ₑ
  have h1 : Continuous fun q : ℝ≥0 ↦ ‖f (min q t)‖ₑ :=
    (hf.comp_continuous (continuous_id.min continuous_const)
      fun q ↦ ⟨zero_le, min_le_right _ _⟩).eNorm
  have h2 (q : ℝ≥0) : ‖f (min q t)‖ₑ ≤ c :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on q (isClosed_le h1 continuous_const)
      (le_iSup fun n ↦ ‖f (min (TopologicalSpace.denseSeq ℝ≥0 n) t)‖ₑ)
  simpa only [min_eq_left hs] using h2 s

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The running maximum of a process with almost surely continuous paths. -/
theorem aemeasurable_runningSup {X : ℝ≥0 → Ω → E} {t : ℝ≥0}
    (hX : ∀ s, AEStronglyMeasurable (X s) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ X s ω) (Icc 0 t)) :
    AEMeasurable (fun ω ↦ runningSup (fun s ↦ X s ω) t) μ := by
  refine (AEMeasurable.iSup fun n ↦
    (hX (min (TopologicalSpace.denseSeq ℝ≥0 n) t)).eNorm).congr ?_
  filter_upwards [hc] with ω hω
  rw [runningSup_eq_iSup_denseSeq hω]

/-- The running maximum of a continuous process up to a random time that depends measurably on a
parameter. -/
theorem measurable_runningSup {α : Type*} [MeasurableSpace α] {X : ℝ≥0 → Ω → E}
    (hX : ∀ s, StronglyMeasurable (X s)) (hc : ∀ ω, Continuous fun s ↦ X s ω) {θ : α → ℝ≥0}
    (hθ : Measurable θ) {g : α → Ω} (hg : Measurable g) :
    Measurable fun a ↦ runningSup (fun s ↦ X s (g a)) (θ a) := by
  have h1 : StronglyMeasurable (Function.uncurry X) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc hX
  have h2 : (fun a ↦ runningSup (fun s ↦ X s (g a)) (θ a))
      = fun a ↦ ⨆ n, ‖Function.uncurry X (min (TopologicalSpace.denseSeq ℝ≥0 n) (θ a), g a)‖ₑ := by
    funext a
    exact runningSup_eq_iSup_denseSeq (hc (g a)).continuousOn
  rw [h2]
  exact Measurable.iSup fun n ↦
    (h1.comp_measurable ((measurable_const.min hθ).prodMk hg)).eNorm

/-- **The distance of two processes through a third one**, by the second moment of the maximum. -/
theorem lintegral_runningSup_sub_sq_le {X Y Z : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hY : ∀ s, StronglyMeasurable (Y s)) (hYc : ∀ ω, Continuous fun s ↦ Y s ω)
    (hZ : ∀ s, StronglyMeasurable (Z s)) (hZc : ∀ ω, Continuous fun s ↦ Z s ω) :
    ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) T ^ 2 ∂μ
      ≤ 2 * ∫⁻ ω, runningSup (fun s ↦ X s ω - Z s ω) T ^ 2 ∂μ
        + 2 * ∫⁻ ω, runningSup (fun s ↦ Y s ω - Z s ω) T ^ 2 ∂μ := by
  have hm : Measurable fun ω ↦ runningSup (fun s ↦ Y s ω - Z s ω) T :=
    measurable_runningSup (fun s ↦ (hY s).sub (hZ s)) (fun ω ↦ (hYc ω).sub (hZc ω))
      measurable_const measurable_id
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_const_mul _ (hm.pow_const 2),
    ← lintegral_add_right _ ((hm.pow_const 2).const_mul 2)]
  refine lintegral_mono fun ω ↦ (pow_le_pow_left₀ zero_le (runningSup_le fun s hs ↦ ?_)
    2).trans (sq_add_two_le _ _)
  calc ‖X s ω - Y s ω‖ₑ
    _ = ‖(X s ω - Z s ω) - (Y s ω - Z s ω)‖ₑ := by rw [sub_sub_sub_cancel_right]
    _ ≤ _ := eNorm_sub_le.trans (add_le_add
      (enorm_le_runningSup (fun s ↦ X s ω - Z s ω) hs)
      (enorm_le_runningSup (fun s ↦ Y s ω - Z s ω) hs))

/-- Two continuous processes agree up to `T` if the second moment of the maximum of their distance
is zero. -/
theorem ae_forall_eq_of_lintegral_runningSup_sub_sq_eq_zero {X Y : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hX : ∀ s, AEStronglyMeasurable (X s) μ) (hY : ∀ s, AEStronglyMeasurable (Y s) μ)
    (hXc : ∀ ω, Continuous fun s ↦ X s ω) (hYc : ∀ ω, Continuous fun s ↦ Y s ω)
    (h : ∫⁻ ω, runningSup (fun s ↦ X s ω - Y s ω) T ^ 2 ∂μ = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := by
  have hm : AEMeasurable (fun ω ↦ runningSup (fun t ↦ X t ω - Y t ω) T) μ :=
    aemeasurable_runningSup (fun s ↦ (hX s).sub (hY s))
      (ae_of_all _ fun ω ↦ ((hXc ω).sub (hYc ω)).continuousOn)
  filter_upwards [(lintegral_eq_zero_iff' (hm.pow_const 2)).1 h] with ω h1 t ht
  have h2 := (enorm_le_runningSup (fun t ↦ X t ω - Y t ω) ht).trans_eq
    ((pow_eq_zero_iff two_ne_zero).1 h1)
  exact sub_eq_zero.1 (eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h2))

/-- **A square-integrable bound for a whole path.** If the maximum of the norm on `[0, T]` has a
finite second moment, it is a square-integrable random variable, and it bounds the norm at every
time of `[0, T]`, almost surely. -/
theorem memLp_two_toReal_runningSup {X : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hX : ∀ s, AEStronglyMeasurable (X s) μ) (hXc : ∀ ω, Continuous fun s ↦ X s ω)
    (h : ∫⁻ ω, runningSup (fun s ↦ X s ω) T ^ 2 ∂μ ≠ ∞) :
    MemLp (fun ω ↦ (runningSup (fun s ↦ X s ω) T).toReal) 2 μ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, ‖X t ω‖ ≤ (runningSup (fun s ↦ X s ω) T).toReal := by
  have hm : AEMeasurable (fun ω ↦ runningSup (fun s ↦ X s ω) T) μ :=
    aemeasurable_runningSup hX (ae_of_all _ fun ω ↦ (hXc ω).continuousOn)
  refine ⟨(memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable).2 ?_, ?_⟩
  · simp_rw [← ENNReal.toReal_pow]
    exact integrable_toReal_of_lintegral_ne_top (hm.pow_const 2) h
  · filter_upwards [ae_lt_top' (hm.pow_const 2) h] with ω h1 t ht
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (fun h2 ↦ h1.ne (by simp [h2]))
      (enorm_le_runningSup (fun s ↦ X s ω) ht)

end MathFinLib
