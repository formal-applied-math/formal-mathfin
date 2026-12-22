/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
import MathFinLib.Probability.Martingales.Approximable
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Local martingale tests after a bounded change of law

Suppose a right-continuous process is a martingale under `Q` and a local
martingale under an equivalent probability `R` with bounded density.
At any fixed date the localized values, with the initial-date indicators
of `Locally`, are uniformly integrable under `Q` by optional sampling.
They converge in `L¹(Q)` and hence also in `L¹(R)`. This gives the true
martingale property under `R` without a bound on the process.

## Main results

* `exists_memLp_withDensity_of_le_smul` supplies a real density in every `Lp`.
* `Martingale.of_locally_of_le_smul` transfers the martingale property under
  an equivalent change of law with bounded density satisfying the local martingale test.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]

## Tags

local martingale, bounded density, optional sampling, uniform integrability, MSC 60G44
-/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} {Q R : Measure Ω}
    {c : ℝ≥0∞}

/-- If `R ≤ c • Q` with finite `c`, then `R` has a real nonnegative density
in every `Lp` space over the finite measure `Q`. -/
theorem exists_memLp_withDensity_of_le_smul [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (p : ℝ≥0∞) (hc0 : c ≠ 0) (hc : c ≠ ∞) (hr : R ≤ c • Q) :
    ∃ D : Lp ℝ p Q, (∀ᵐ ω ∂Q, 0 ≤ D ω) ∧
      R = Q.withDensity fun ω ↦ ENNReal.ofReal (D ω) := by
  have : IsFiniteMeasure (c • Q) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)
  have hle : ∀ᵐ ω ∂Q, R.rnDeriv Q ω ≤ c := by
    filter_upwards [Measure.rnDeriv_smul_right_of_ne_top' R Q hc0 hc,
      (Measure.absolutelyContinuous_smul hc0).ae_le (Measure.rnDeriv_le_one_of_le hr)]
      with ω he hl
    rw [he, Pi.smul_apply, smul_eq_mul, Pi.one_apply, ENNReal.inv_mul_le_iff hc0 hc, mul_one] at hl
    exact hl
  let d (ω) := (R.rnDeriv Q ω).toReal
  have hd : MemLp d p Q := by
    refine MemLp.of_bound (Measure.measurable_rnDeriv R Q).ennreal_toReal.aestronglyMeasurable
      c.toReal ?_
    filter_upwards [hle] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hc hω
  have hac := (Measure.absolutelyContinuous_of_le hr).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left c)
  refine ⟨hd.toLp d, ?_, (Measure.withDensity_rnDeriv_eq R Q hac).symm.trans ?_⟩
  · filter_upwards [hd.coeFn_toLp] with ω hω
    rw [hω]
    exact ENNReal.toReal_nonneg
  · refine withDensity_congr_ae ?_
    filter_upwards [hd.coeFn_toLp, Measure.rnDeriv_lt_top R Q] with ω hω ht
    rw [hω]
    exact (ENNReal.ofReal_toReal ht.ne).symm

/-- Set integrals against a dominated measure respect convergence in `L¹`
of the dominating measure. -/
lemma tendsto_setIntegral_of_le_smul {Y : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hc : c ≠ ∞) (hr : R ≤ c • Q) (hy : ∀ n, Integrable (Y n) Q)
    (hf : Integrable f Q) (he : Tendsto (fun n ↦ eLpNorm (Y n - f) 1 Q) atTop (𝓝 0))
    (A : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in A, Y n ω ∂R) atTop (𝓝 (∫ ω in A, f ω ∂R)) := by
  have hi : Integrable f R := (hf.smul_measure hc).mono_measure hr
  refine tendsto_setIntegral_of_L1 f hi.aestronglyMeasurable
    (.of_forall fun n ↦ ((hy n).smul_measure hc).mono_measure hr) ?_ A
  have ht := ENNReal.Tendsto.const_mul he (Or.inr hc)
  rw [mul_zero] at ht
  refine tendsto_nhds_bot_mono ht (.of_forall fun n ↦ ?_)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm ((hy n).sub hf).aestronglyMeasurable]
  exact (lintegral_mono' hr le_rfl).trans_eq (lintegral_smul_measure c _)

variable [IsFiniteMeasure Q] [IsFiniteMeasure R] [LinearOrder I] [OrderBot I]
    [TopologicalSpace I] [OrderTopology I]
    [SecondCountableTopology I] {𝓕 : Filtration I m} {X : I → Ω → ℝ}

/-- At a fixed date, stopping before that date gives conditional expectations
of a single integrable variable. The initial indicators can only decrease the norm. -/
lemma Martingale.unifIntegrable_stoppedProcess_indicator
    (hm : Martingale X 𝓕 Q) (hc : ∀ ω, IsRightContinuous (X · ω))
    {σ : ℕ → Ω → WithTop I} (hσ : ∀ n, IsStoppingTime 𝓕 (σ n)) (t : I) :
    UnifIntegrable (fun n ↦ MeasureTheory.stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (X i))
      (σ n) t) 1 Q := by
  let _ := approximableOfSecondCountable 𝓕 Q
  have hs (n) := (isStoppingTime_const 𝓕 t).min (hσ n)
  have hu := (hm.integrable t).uniformIntegrable_condExp
    (fun n ↦ (hs n).measurableSpace_le)
  refine hu.unifIntegrable.ae_mono
    (fun n ↦ ((hm.stoppedProcess_indicator hc (hσ n)).integrable t).aestronglyMeasurable) ?_
  intro n
  have he : MeasureTheory.stoppedProcess X (σ n) t =ᵐ[Q] Q[X t | (hs n).measurableSpace] :=
    hm.stoppedValue_ae_eq_condExp_of_le_const' hc (hs n) (fun _ ↦ min_le_left _ _)
  rw [stoppedProcess_indicator_comm]
  filter_upwards [he] with ω hω
  rw [← hω, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_indicator_le_norm_self _ _)

/-- A right-continuous martingale remains a martingale under an equivalent law
with bounded density if it is a local martingale under that law. -/
theorem Martingale.of_locally_of_le_smul (hm : Martingale X 𝓕 Q)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (hqr : Q ≪ R) (hfin : c ≠ ∞) (hr : R ≤ c • Q)
    (hl : Locally (fun Y ↦ Martingale Y 𝓕 R) 𝓕 X R) :
    Martingale X 𝓕 R := by
  obtain ⟨σ, hσ, hY⟩ := hl
  let Y := fun n : ℕ ↦ MeasureTheory.stoppedProcess (fun i ↦ {ω | ⊥ < σ n ω}.indicator (X i)) (σ n)
  let _ := approximableOfSecondCountable 𝓕 Q
  have hi (t) (n) : Integrable (Y n t) Q :=
    (hm.stoppedProcess_indicator hc (hσ.isStoppingTime n)).integrable t
  have ht (t) (A : Set Ω) : Tendsto (fun n ↦ ∫ ω in A, Y n t ω ∂R) atTop
      (𝓝 (∫ ω in A, X t ω ∂R)) := by
    have hmeas := fun n ↦ (hi t n).aestronglyMeasurable
    refine tendsto_setIntegral_of_le_smul hfin hr (hi t) (hm.integrable t)
      (tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hmeas
        (memLp_one_iff_integrable.mpr (hm.integrable t))
        (hm.unifIntegrable_stoppedProcess_indicator hc hσ.isStoppingTime t)
        (tendstoInMeasure_of_tendsto_ae hmeas ?_)) A
    filter_upwards [hqr.ae_le (hσ.eventuallyEq_stoppedProcess_indicator X t)] with ω hω
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hω)
  refine martingale_iff_setIntegral_eq.mpr ⟨hm.1, fun t ↦
    ((hm.integrable t).smul_measure hfin).mono_measure hr, fun s t hst A hA ↦ ?_⟩
  exact tendsto_nhds_unique ((ht s A).congr' (Eventually.of_forall
    fun n ↦ (hY n).setIntegral_eq hst hA)) (ht t A)

end MeasureTheory
