/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Translation is continuous in `L¹`

For an integrable `f` on the line, `∫ |f (x + d) − f x| dx → 0` as `d → 0`. This is the continuity
of the translation action on `Lp`, in the form an estimate of a convolution consumes.

## Main results

* `MathFinLib.tendsto_integral_abs_comp_add_sub`: continuity of translation in `L¹`.

## Tags

translation, L1 norm, convolution, uniform continuity, MSC 28A25
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Translation is continuous in `L¹` of the line. -/
lemma tendsto_integral_abs_comp_add_sub {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun d : ℝ ↦ ∫ x, |f (x + d) - f x|) (𝓝 0) (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hfm : MemLp f 1 volume := memLp_one_iff_integrable.2 hf
  set F : Lp ℝ 1 (volume : Measure ℝ) := hfm.toLp f
  have hc : Continuous fun d : ℝ ↦ DomAddAct.mk d +ᵥ F :=
    (DomAddAct.continuous_mk.comp continuous_id).vadd continuous_const
  have h := (hc.tendsto 0).sub_const F
  rw [show DomAddAct.mk (0 : ℝ) +ᵥ F = F by rw [DomAddAct.mk_zero, zero_vadd], sub_self] at h
  refine (tendsto_zero_iff_norm_tendsto_zero.1 h).congr fun d ↦ ?_
  rw [L1.norm_eq_integral_norm]
  have hmp : MeasurePreserving (fun x : ℝ ↦ d + x) volume volume := measurePreserving_add_left _ d
  refine integral_congr_ae ?_
  have h1 : ⇑(DomAddAct.mk d +ᵥ F) =ᵐ[volume] fun x ↦ F (d + x) :=
    DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk d) F
  have h2 := hfm.coeFn_toLp
  filter_upwards [Lp.coeFn_sub (DomAddAct.mk d +ᵥ F) F, h1, h2,
    hmp.quasiMeasurePreserving.ae_eq_comp h2] with x hsub h1 h2 h3
  rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs, add_comm x d]
  congr 2

end MathFinLib
