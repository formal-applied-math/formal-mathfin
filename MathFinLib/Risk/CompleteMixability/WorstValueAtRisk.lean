/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Risk.CompleteMixability
public import MathFinLib.Risk.ExpectedShortfall

/-!
# The worst-case value-at-risk of a sum, attained by complete mixability

Let `n` losses each have law `μ`, with the dependence between them unknown. How large can the
value-at-risk of their sum be at the levels above `α`? Expected shortfall bounds it. If
`VaR_β(X₁ + ⋯ + Xₙ) ≥ x` at every level `β ∈ (α, 1)`, then ES at level `α`, the average of
those VaRs, is at least `x`; ES is subadditive, so `x ≤ n · ES_α(μ)` for every coupling. The
construction of Wang, Peng and Yang (2013) and of Embrechts, Puccetti and Rüschendorf (2013)
attains this bound. Put the `n` losses in their upper `(1 − α)`-tails together, and in their lower
`α`-bodies together. If the tail law, `μ` conditioned on the quantile levels `(α, 1)`, is
`n`-completely mixable, mix the tails: the sum is then the constant `n · ES_α(μ)` with
probability `1 − α`. Make the bodies comonotone: there the sum is at most `n · VaR_α(μ)`, which
is below `n · ES_α(μ)`.

The library's `valueAtRisk` is the lower quantile `inf {x | α ≤ P(S ≤ x)}`. At the level `α`
itself the lower quantile of that sum is the largest body value, and the worst case there is a
different question, not treated here. It can be smaller: for the two loans of
`MathFinLibExamples/Applications/TwoLoanCapital.lean` it is `0` while `n · ES_α(μ) = 1`. What the
construction attains is the value `n · ES_α(μ)` at every level `β ∈ (α, 1)`, that is, as the upper
quantile at `α`. This is
the form proved here (`exists_valueAtRisk_sum_eq_of_completelyMixable`). Conversely, a sum whose
VaR is at least `x` at every level above `α` has ES at least `x` at level `α`, hence
`x ≤ n · ES_α(μ)` (`le_expectedShortfall_of_forall_le_valueAtRisk_sum`). Together:
`n · ES_α(μ)` is the largest value the upper `α`-quantile of the sum takes over all couplings
(`isGreatest_valueAtRisk_sum`).

The tail law is written through the quantile transform, as the image of the uniform law on
`(α, 1)` under `quantile μ`. For a law without atoms at `VaR_α(μ)` it is the law of a loss given
that it exceeds its value-at-risk; written this way it also covers laws with atoms.

## Main results

* `le_expectedShortfall_of_forall_le_valueAtRisk`: a VaR curve at least `x` above `α` gives
  `x ≤ ES_α`.
* `le_expectedShortfall_of_forall_le_valueAtRisk_sum`: for every coupling of `n` copies of `μ`, a
  sum whose VaR is at least `x` at every level above `α` has `x ≤ n · ES_α(μ)`.
* `integral_tailLaw`: expected shortfall is the mean of the tail law.
* `exists_valueAtRisk_sum_eq_of_completelyMixable`: if the tail law is `n`-completely mixable,
  some coupling has `VaR_β(sum) = n · ES_α(μ)` at every level `β ∈ (α, 1)`.
* `isGreatest_valueAtRisk_sum`: under the same hypothesis, `n · ES_α(μ)` is the worst case.
* `isGreatest_valueAtRisk_sum_uniform`: for `n ≥ 2` uniform losses on `(0, 1)` the worst case is
  `n (1 + α) / 2`.

## References

* [R. Wang, L. Peng and J. Yang, *Bounds for the sum of dependent risks and worst Value-at-Risk
  with monotone marginal densities*][WangPengYang2013]
* [P. Embrechts, G. Puccetti and L. Rüschendorf, *Model uncertainty and VaR
  aggregation*][EmbrechtsPuccettiRuschendorf2013]
* [C. Bernard, X. Jiang and R. Wang, *Risk aggregation with dependence
  uncertainty*][BernardJiangWang2014]
* [R. Wang, *Current open questions in complete mixability*][Wang2015CompleteMixability]

## Tags

worst-case value-at-risk, dependence uncertainty, complete mixability, expected shortfall,
risk aggregation, model uncertainty, MSC 91G70, MSC 60E05, JEL G32
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set

/-! ### The tail law -/

section TailLaw

variable {μ : Measure ℝ} {α : ℝ}

/-- The quantile function is measurable for the uniform law on the levels above `α`. -/
lemma aemeasurable_quantile_cond_Ioo (hα : α ∈ Ioo 0 1) :
    AEMeasurable (quantile μ) (volume[|Ioo α 1]) :=
  (aemeasurable_quantile.mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo_left hα.1.le) le_rfl)).smul_measure _

/-- The tail law of an integrable loss has a first moment. -/
lemma integrable_id_tailLaw [IsProbabilityMeasure μ] (hμ : Integrable id μ) (hα : α ∈ Ioo 0 1) :
    Integrable id ((volume[|Ioo α 1]).map (quantile μ)) := by
  refine (integrable_map_measure aestronglyMeasurable_id (aemeasurable_quantile_cond_Ioo hα)).2 ?_
  have := (integrableOn_valueAtRisk_Ioo (X := id) (P := μ) hμ hα).smul_measure
    (ENNReal.inv_ne_top.2 (by simp [hα.2] : volume (Ioo α 1) ≠ 0))
  rw [ProbabilityTheory.cond]
  simpa [valueAtRisk] using this

/-- **Expected shortfall is the mean of the tail law**, the law of the loss at a level drawn
uniformly from `(α, 1)`. -/
theorem integral_tailLaw (hα : α ∈ Ioo 0 1) :
    ∫ y, y ∂((volume[|Ioo α 1]).map (quantile μ)) = expectedShortfall id μ α := by
  rw [integral_map (aemeasurable_quantile_cond_Ioo hα) (f := fun y ↦ y) aestronglyMeasurable_id,
    ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioo, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.2 hα.2).le, expectedShortfall]
  simp [valueAtRisk]

end TailLaw

section Bounds

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {α x : ℝ}

/-- A loss whose value-at-risk is at least `x` at every level above `α` has expected shortfall at
least `x` at level `α`: ES averages those values. -/
theorem le_expectedShortfall_of_forall_le_valueAtRisk (hX : Integrable X P) (hα : α ∈ Ioo 0 1)
    (h : ∀ u ∈ Ioo α 1, x ≤ valueAtRisk X P u) : x ≤ expectedShortfall X P α := by
  rw [expectedShortfall, le_inv_mul_iff₀ (sub_pos.2 hα.2)]
  calc (1 - α) * x = ∫ _ in Ioo α 1, x := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hα.2.le, smul_eq_mul]
    _ ≤ ∫ u in Ioo α 1, valueAtRisk X P u :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (integrableOn_valueAtRisk_Ioo hX hα) measurableSet_Ioo h

end Bounds

variable {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

omit [IsProbabilityMeasure μ] in
/-- **The expected-shortfall bound on the worst-case VaR.** Let `π` couple `n` copies of an
integrable law `μ`. If the VaR of the sum is at least `x` at every level above `α`, then
`x ≤ n · ES_α(μ)`. -/
theorem le_expectedShortfall_of_forall_le_valueAtRisk_sum (hμ : Integrable id μ) (hα : α ∈ Ioo 0 1)
    {π : Measure (Fin n → ℝ)} [IsProbabilityMeasure π] (hπ : ∀ i, π.map (fun y ↦ y i) = μ)
    {x : ℝ} (hx : ∀ β ∈ Ioo α 1, x ≤ valueAtRisk (fun y ↦ ∑ i, y i) π β) :
    x ≤ n * expectedShortfall id μ α := by
  have hint (i : Fin n) : Integrable (fun y : Fin n → ℝ ↦ y i) π :=
    (hπ i ▸ hμ).comp_aemeasurable (measurable_pi_apply i).aemeasurable
  calc x ≤ expectedShortfall (fun y ↦ ∑ i, y i) π α :=
        le_expectedShortfall_of_forall_le_valueAtRisk
          (integrable_finsetSum _ fun i _ ↦ hint i) hα hx
    _ ≤ ∑ i, expectedShortfall (fun y ↦ y i) π α :=
        (expectedShortfall_isCoherentRiskMeasure hα).sum_le _ fun i _ ↦ hint i
    _ = n * expectedShortfall id μ α := by simp [expectedShortfall, valueAtRisk, hπ]

/-- **Complete mixability of the tail attains the worst-case VaR** (Wang, Peng and Yang;
Embrechts, Puccetti and Rüschendorf). Let `μ` be an integrable law and `α ∈ (0, 1)`, and let
the tail law, the image of the uniform law on `(α, 1)` under `quantile μ`, be `n`-completely
mixable. Then some coupling of `n` copies of `μ` has
`VaR_β(X₁ + ⋯ + Xₙ) = n · ES_α(μ)` at every level `β ∈ (α, 1)`. -/
theorem exists_valueAtRisk_sum_eq_of_completelyMixable (hμ : Integrable id μ)
    (hα : α ∈ Ioo 0 1) (hmix : CompletelyMixable n ((volume[|Ioo α 1]).map (quantile μ))) :
    ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧ (∀ i, π.map (fun y ↦ y i) = μ) ∧
      ∀ β ∈ Ioo α 1, valueAtRisk (fun y ↦ ∑ i, y i) π β = n * expectedShortfall id μ α := by
  obtain ⟨πT, hπT, hmT, c, hc⟩ := hmix
  have hQ : AEMeasurable (quantile μ) (volume.restrict (Ioo 0 1)) := aemeasurable_quantile
  set h := hQ.mk _
  have hh : Measurable h := hQ.measurable_mk
  have hq (u : ℝ) : valueAtRisk id μ u = quantile μ u := by simp [valueAtRisk]
  have hvol : volume (Ioo α 1) = ENNReal.ofReal (1 - α) := Real.volume_Ioo
  have hvol0 : volume (Ioo α 1) ≠ 0 := by simp [hα.2]
  have hsmul : ENNReal.ofReal (1 - α) • volume[|Ioo α 1] = volume.restrict (Ioo α 1) := by
    rw [ProbabilityTheory.cond, smul_smul, ← hvol,
      ENNReal.mul_inv_cancel hvol0 (hvol ▸ ENNReal.ofReal_ne_top), one_smul]
  have hTα : volume.restrict (Ioo α 1) ≤ volume.restrict (Ioo 0 1) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left hα.1.le) le_rfl
  have hBα : volume.restrict (Ioc 0 α) ≤ volume.restrict (Ioo 0 1) :=
    Measure.restrict_mono (Ioc_subset_Ioo_right hα.2) le_rfl
  -- The constant of the mix is `n · ES_α(μ)`: integrate the sum.
  have hmT' (i : Fin n) : πT.map (fun y ↦ y i) = (volume[|Ioo α 1]).map (quantile μ) := hmT i
  have hQc : AEMeasurable (quantile μ) (volume[|Ioo α 1]) := aemeasurable_quantile_cond_Ioo hα
  have hcES : c = n * expectedShortfall id μ α := by
    have hint (i : Fin n) : Integrable (fun y : Fin n → ℝ ↦ y i) πT :=
      (hmT' i ▸ integrable_id_tailLaw hμ hα).comp_aemeasurable (measurable_pi_apply i).aemeasurable
    have h1 (i : Fin n) : ∫ y, y i ∂πT = expectedShortfall id μ α := by
      rw [← integral_tailLaw hα, ← hmT' i]
      exact (integral_map (φ := fun y : Fin n → ℝ ↦ y i) (measurable_pi_apply i).aemeasurable
        aestronglyMeasurable_id).symm
    have := integral_congr_ae hc
    rw [integral_finsetSum _ fun i _ ↦ hint i] at this
    simpa [h1] using this.symm
  -- The coupling: the bodies comonotone, the tails mixed.
  set g : ℝ → Fin n → ℝ := fun u _ ↦ h u
  have hg : Measurable g := measurable_pi_iff.2 fun _ ↦ hh
  have hS : Measurable fun y : Fin n → ℝ ↦ ∑ i, y i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  set π := (volume.restrict (Ioc 0 α)).map g + ENNReal.ofReal (1 - α) • πT
  have hbody : (volume.restrict (Ioc 0 α)).map g univ = ENNReal.ofReal α := by
    rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero]
  have hπ : IsProbabilityMeasure π := ⟨by
    rw [add_apply, smul_apply, hbody, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hα.1.le (sub_pos.2 hα.2).le, add_sub_cancel, ENNReal.ofReal_one]⟩
  refine ⟨π, hπ, fun i ↦ ?_, fun β hβ ↦ ?_⟩
  · calc π.map (fun y ↦ y i)
        = (volume.restrict (Ioc 0 α)).map h + (volume.restrict (Ioo α 1)).map h := by
          rw [Measure.map_add _ _ (measurable_pi_apply i),
            Measure.map_smul _ (measurable_pi_apply i).aemeasurable, hmT' i,
            Measure.map_map (measurable_pi_apply i) hg, ← Measure.map_smul _ hQc, hsmul,
            Measure.map_congr (ae_mono hTα hQ.ae_eq_mk)]
          rfl
      _ = μ := by
          rw [← Measure.map_add _ _ hh, ← Measure.restrict_union
            (disjoint_left.2 fun x (h₁ : x ∈ Ioc 0 α) (h₂ : x ∈ Ioo α 1) ↦ h₁.2.not_gt h₂.1)
            measurableSet_Ioo,
            Ioc_union_Ioo_eq_Ioo hα.1.le hα.2, ← Measure.map_congr hQ.ae_eq_mk,
            (hasLaw_quantile μ).map_eq]
  have hβ' : β ∈ Ioo 0 1 := ⟨hα.1.trans hβ.1, hβ.2⟩
  rw [← hcES]
  refine le_antisymm ((valueAtRisk_le_iff hS.aemeasurable hβ').2 ?_)
    (le_of_forall_lt fun x hx ↦ (lt_valueAtRisk_iff hS.aemeasurable hβ').2 ?_)
  · -- the sum never exceeds `c`
    have hae : ∀ᵐ y ∂π, ∑ i, y i ≤ c := by
      refine ae_add_measure_iff.2 ⟨(ae_map_iff hg.aemeasurable
        (measurableSet_le hS measurable_const)).2 ?_,
        Measure.ae_smul_measure (hc.mono fun _ h ↦ h.le) _⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_mono hBα hQ.ae_eq_mk] with u hu hhu
      simp only [g, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcES]
      gcongr
      exact hhu ▸ (monotoneOn_quantile ⟨hu.1, hu.2.trans_lt hα.2⟩ hα hu.2).trans <|
        (hq α).symm.trans_le (valueAtRisk_le_expectedShortfall hμ hα)
    rw [measureReal_congr (ae_eq_univ.2 (ae_iff.1 hae)), probReal_univ]
    exact hβ.2.le
  · -- below `c`, only the body contributes
    have hT : πT {y | ∑ i, y i ≤ x} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (hc.mono fun y hy h ↦ (hy ▸ hx).not_ge h)
    have hle : π {y | ∑ i, y i ≤ x} ≤ ENNReal.ofReal α := by
      rw [add_apply, smul_apply, hT, smul_zero, add_zero, ← hbody]
      exact measure_mono (subset_univ _)
    exact (ENNReal.toReal_le_of_le_ofReal hα.1.le hle).trans_lt hβ.1

/-- **The worst-case VaR of a sum is `n · ES_α(μ)`** when the tail law of `μ` above level `α`
is `n`-completely mixable. Over all couplings `π` of `n` copies of `μ`, the largest `x` with
`x ≤ VaR_β(X₁ + ⋯ + Xₙ)` at every level `β ∈ (α, 1)` is `n · ES_α(μ)`. -/
theorem isGreatest_valueAtRisk_sum (hμ : Integrable id μ) (hα : α ∈ Ioo 0 1)
    (hmix : CompletelyMixable n ((volume[|Ioo α 1]).map (quantile μ))) :
    IsGreatest {x | ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun y ↦ y i) = μ) ∧
        ∀ β ∈ Ioo α 1, x ≤ valueAtRisk (fun y ↦ ∑ i, y i) π β}
      (n * expectedShortfall id μ α) := by
  obtain ⟨π, hπ, hm, h⟩ := exists_valueAtRisk_sum_eq_of_completelyMixable hμ hα hmix
  exact ⟨⟨π, hπ, hm, fun β hβ ↦ (h β hβ).ge⟩,
    fun x ⟨_, _, hm', hx⟩ ↦ le_expectedShortfall_of_forall_le_valueAtRisk_sum hμ hα hm' hx⟩

/-- **Worst-case VaR of uniform losses.** For `n ≥ 2` losses uniform on `(0, 1)` and `α ∈ (0, 1)`,
the largest `x` with `x ≤ VaR_β(X₁ + ⋯ + Xₙ)` at every level `β ∈ (α, 1)`, over all
dependences, is `n (1 + α) / 2`. The tail law is uniform on `(α, 1)`, which is `n`-completely
mixable. -/
theorem isGreatest_valueAtRisk_sum_uniform (hα : α ∈ Ioo 0 1) (hn : 2 ≤ n) :
    IsGreatest {x | ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun y ↦ y i) = volume.restrict (Ioo 0 1)) ∧
        ∀ β ∈ Ioo α 1, x ≤ valueAtRisk (fun y ↦ ∑ i, y i) π β}
      (n * ((1 + α) / 2)) := by
  set U : Measure ℝ := volume.restrict (Ioo 0 1)
  have hcdf {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : cdf U x = x := by
    rw [cdf_eq_real, measureReal_def, uniformIoo_Iic h0 h1, ENNReal.toReal_ofReal h0]
  have hq {p : ℝ} (hp : p ∈ Ioo 0 1) : quantile U p = p := by
    refine (quantile_eq_iff hp).2 ⟨(hcdf hp.1.le hp.2.le).ge, fun x hx ↦ ?_⟩
    calc cdf U x ≤ cdf U (max x 0) := monotone_cdf U (le_max_left x 0)
      _ = max x 0 := hcdf (le_max_right x 0) (max_le (hx.trans hp.2).le zero_le_one)
      _ < p := max_lt hx hp.1
  have hIoo : IntegrableOn id (Ioo (0 : ℝ) 1) :=
    continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have htail : (volume[|Ioo α 1]).map (quantile U) = volume[|Icc α 1] := by
    rw [Measure.map_congr ((ae_cond_mem measurableSet_Ioo).mono fun u hu ↦
        hq ⟨hα.1.trans hu.1, hu.2⟩), Measure.map_id', ProbabilityTheory.cond,
      ProbabilityTheory.cond, Measure.restrict_congr_set Ioo_ae_eq_Icc, Real.volume_Ioo,
      Real.volume_Icc]
  have hES : expectedShortfall id U α = (1 + α) / 2 := by
    have h1α : 1 - α ≠ 0 := (sub_pos.2 hα.2).ne'
    rw [expectedShortfall, setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
        (show valueAtRisk id U u = u by
          simpa [valueAtRisk] using hq ⟨hα.1.trans hu.1, hu.2⟩),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα.2.le, integral_id]
    field_simp
    ring
  simpa [hES] using isGreatest_valueAtRisk_sum (μ := U) hIoo hα
    (htail ▸ completelyMixable_uniformIcc hα.2 hn)

end MathFinLib
