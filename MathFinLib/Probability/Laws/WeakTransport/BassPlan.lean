/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.ConvexOrder
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import MathFinLib.Probability.Laws.WeakTransport.Coupling
import MathFinLib.Probability.Laws.WeakTransport.Duality
import MathFinLib.Probability.Laws.Strassen
import MathFinLib.Probability.Analysis.AnalyticSelection
import Mathlib.Probability.Kernel.CompProdEqIff
import MathFinLib.Probability.Gaussian.GaussianMoments
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.BoundedVariation

/-!
# Optimal Bass plans

The results are for laws with second moments in convex order; they are spread over this file,
`BassPlanShape` and `Probability/Brownian/BassMartingale`.

A Bass plan of two laws `μ` and `ν` on the line is a law of `(X, Y, Z)` with `X ~ μ`, `Y ~ ν`,
`Z` standard normal and independent of `X`, and `E[Y | X] = X`. Among these plans one minimises
`E (Y - Z)²`. For an irreducible pair it is unique, and `Y = f (a X + Z)` for a nondecreasing `f`.
The proof uses the duality of weak optimal transport for the cost that is the squared transport
distance from the conditional law of `Y` to the normal law. This file has the definitions, the
existence and the near potentials given by the duality; `BassPlanShape` has the shape of the
optimal plan and its uniqueness.

## Main definitions

* `MathFinLib.IsBassPlan`: the plans.
* `MathFinLib.IsOptimalBassPlan`: the plans of least squared distance.
* `MathFinLib.IsIrreduciblePair`: irreducibility of a pair of laws.

## Main results

* `MathFinLib.exists_isOptimalBassPlan`: existence for laws in convex order.
* `MathFinLib.exists_isBassPlan_iff_convexOrder`: there is a plan exactly in convex order.
* `MathFinLib.IsOptimalBassPlan.exists_near_potentials`: convex potentials that are almost
  supporting along an optimal plan.

## References

* [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale Benamou–Brenier:
  a probabilistic perspective*][BackhoffBeiglbockHuesmannKallblad2020]. The proofs here are
  different.

## Tags

Bass martingale, martingale optimal transport, weak optimal transport, MSC 49Q22, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathFinLib

/-- `Θ` is a law of `(X, Y, Z)`: `X ~ μ`, `Y ~ ν`, `Z` standard normal and independent of `X`,
and `E[Y | X] = X`. This is meant for `ν` with a first moment: otherwise the conditional
expectation is `0` by convention. -/
structure IsBassPlan (μ ν : Measure ℝ) (Θ : Measure (ℝ × ℝ × ℝ)) : Prop where
  /-- The first variable has law `μ`. -/
  map_fst : Θ.map (fun p ↦ p.1) = μ
  /-- The second variable has law `ν`. -/
  map_snd : Θ.map (fun p ↦ p.2.1) = ν
  /-- The third variable is a standard normal independent of the first. -/
  map_noise : Θ.map (fun p ↦ (p.1, p.2.2)) = μ.prod (gaussianReal 0 1)
  /-- The first two variables form a martingale. -/
  condExp_eq : Θ[fun p ↦ p.2.1 | MeasurableSpace.comap Prod.fst inferInstance]
    =ᵐ[Θ] fun p ↦ p.1

/-- A Bass plan of least squared distance between the target and the noise. This is meant for
laws with second moments: otherwise both integrals are `0` by convention. -/
def IsOptimalBassPlan (μ ν : Measure ℝ) (Θ : Measure (ℝ × ℝ × ℝ)) : Prop :=
  IsBassPlan μ ν Θ ∧ ∀ Θ', IsBassPlan μ ν Θ' →
    ∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ ≤ ∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ'

/-- Irreducibility of a pair of laws: `μ` lives on an interval on which the potential function of
`μ` is strictly below that of `ν`. This is meant for laws with first moments. The source takes for
`I` the set `{z | ∫ |x - z| ∂μ < ∫ |x - z| ∂ν}` itself; for laws in convex order with first moments
this is the same condition. -/
def IsIrreduciblePair (μ ν : Measure ℝ) : Prop :=
  ∃ I : Set ℝ, I.OrdConnected ∧ μ Iᶜ = 0 ∧ ∀ z ∈ I, ∫ x, |x - z| ∂μ < ∫ x, |x - z| ∂ν

variable {μ ν : Measure ℝ} {Θ Θ' : Measure (ℝ × ℝ × ℝ)}

/-- The weight `1 + y²`. -/
private def sqWeight : C(ℝ, ℝ) := ⟨fun y ↦ 1 + y ^ 2, by fun_prop⟩

private lemma one_le_sqWeight (y : ℝ) : 1 ≤ sqWeight y :=
  le_add_of_nonneg_right (sq_nonneg y)

/-- The squared distance. -/
private noncomputable def sqCost (y z : ℝ) : ℝ≥0∞ := ‖y - z‖ₑ ^ 2

private lemma continuous_sqCost : Continuous (Function.uncurry sqCost) := by
  unfold sqCost Function.uncurry
  exact (ENNReal.continuous_pow 2).comp (by fun_prop)

private lemma sqCost_eq (y z : ℝ) : sqCost y z = ENNReal.ofReal ((y - z) ^ 2) := by
  rw [sqCost, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The least squared distance of a coupling of `p` with the standard normal law. -/
private noncomputable def gaussCost (p : Measure ℝ) : ℝ≥0∞ :=
  transportCost sqCost p (gaussianReal 0 1)

private lemma lowerSemicontinuous_gaussCost :
    LowerSemicontinuous fun p : ProbabilityMeasure ℝ ↦ gaussCost p := by
  have h : ∀ p : ProbabilityMeasure ℝ, (gaussCost p : EReal) =
      ⨆ (ψ : ℝ →ᵇ ℝ) (_ : ∀ y, 0 ≤ ψ y),
        ((∫⁻ z, ⨅ y, (sqCost y z + ENNReal.ofReal (ψ y)) ∂gaussianReal 0 1 : ℝ≥0∞) : EReal) -
          ((∫ y, ψ y ∂(p : Measure ℝ) : ℝ) : EReal) := fun p ↦ by
    rw [gaussCost, transportCost_comm]
    exact coe_transportCost_eq_iSup
      (show Measurable (Function.uncurry fun z y ↦ sqCost y z) from
        (continuous_sqCost.comp continuous_swap).measurable)
      (fun z ↦ (continuous_sqCost.comp
        (continuous_id.prodMk continuous_const)).lowerSemicontinuous) _
  have hl : LowerSemicontinuous fun p : ProbabilityMeasure ℝ ↦ (gaussCost p : EReal) := by
    simp only [h]
    refine lowerSemicontinuous_iSup fun ψ ↦ lowerSemicontinuous_iSup fun _ ↦ ?_
    refine Continuous.lowerSemicontinuous ?_
    have hI := ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ
    exact continuous_iff_continuousAt.2 fun p ↦
      (EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))).comp
        (f := fun p : ProbabilityMeasure ℝ ↦
          (_, -((∫ y, ψ y ∂(p : Measure ℝ) : ℝ) : EReal)))
        (continuousAt_const.prodMk (continuous_coe_real_ereal.comp hI).continuousAt.neg)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ ?_
  have := hl.isClosed_preimage (c : EReal)
  simpa only [preimage, mem_Iic, EReal.coe_ennreal_le_coe_ennreal_iff] using this

private lemma gaussCost_convex {p q r : Measure ℝ} {a b : ℝ≥0} (hab : a + b = 1)
    (h : r = a • p + b • q) : gaussCost r ≤ a * gaussCost p + b * gaussCost q := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add] at hab
    simp [h, hab]
  by_cases hb : b = 0
  · subst hb
    simp only [add_zero] at hab
    simp [h, hab]
  simp only [gaussCost, transportCost, iInf_subtype']
  have hne : ∀ s : Measure ℝ, IsProbabilityMeasure s →
      Nonempty {π : Measure (ℝ × ℝ) // π.fst = s ∧ π.snd = gaussianReal 0 1} := fun s _ ↦
    ⟨⟨s.prod (gaussianReal 0 1), Measure.fst_prod, Measure.snd_prod⟩⟩
  rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 ha) ENNReal.coe_ne_top,
    ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hb) ENNReal.coe_ne_top]
  refine ENNReal.le_iInf_add_iInf fun π π' ↦ ?_
  have hmix : (a • π.1 + b • π'.1).fst = r ∧ (a • π.1 + b • π'.1).snd = gaussianReal 0 1 := by
    have h1 := π.2.1
    have h2 := π.2.2
    have h1' := π'.2.1
    have h2' := π'.2.2
    simp only [Measure.fst, Measure.snd] at h1 h2 h1' h2' ⊢
    rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_snd,
      Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_smul, h1, h2, h1', h2',
      ← add_smul, hab, one_smul]
    exacts [⟨h.symm, rfl⟩, by fun_prop, by fun_prop, by fun_prop, by fun_prop]
  refine iInf_le_of_le ⟨a • π.1 + b • π'.1, hmix⟩ (le_of_eq ?_)
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  rfl

private noncomputable def mean (p : WeightedLaw sqWeight) : ℝ := ∫ y, y ∂p.toMeasure

private lemma abs_le_sqWeight (y : ℝ) : |y| ≤ 1 * sqWeight y := by
  change |y| ≤ 1 * (1 + y ^ 2)
  nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]

private lemma continuous_mean_sqWeight : Continuous mean :=
  WeightedLaw.continuous_integral (w := sqWeight) (φ := .id ℝ) (a := 1) abs_le_sqWeight

private lemma memLp_toMeasure (p : WeightedLaw sqWeight) : MemLp id 2 p.toMeasure := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  have h : Integrable sqWeight p.toMeasure := p.2
  refine (h.sub (integrable_const 1)).congr (ae_of_all _ fun y ↦ ?_)
  simp [sqWeight]

private noncomputable def bassCost (x : ℝ) (p : WeightedLaw sqWeight) : ℝ≥0∞ :=
  if mean p = x then gaussCost p.toMeasure else ⊤

private lemma measurable_gaussCost :
    Measurable fun p : WeightedLaw sqWeight ↦ gaussCost p.toMeasure :=
  (lowerSemicontinuous_gaussCost.comp WeightedLaw.continuous_val).measurable

private lemma measurable_bassCost : Measurable (Function.uncurry bassCost) :=
  Measurable.ite (measurableSet_eq_fun
      (continuous_mean_sqWeight.measurable.comp measurable_snd) measurable_fst)
    (measurable_gaussCost.comp measurable_snd) measurable_const

private lemma lowerSemicontinuous_bassCost (x : ℝ) : LowerSemicontinuous (bassCost x) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  have : bassCost x ⁻¹' Iic c =
      mean ⁻¹' {x} ∩ (fun p : WeightedLaw sqWeight ↦ gaussCost p.toMeasure) ⁻¹' Iic c := by
    ext p
    by_cases h : mean p = x <;> simp [bassCost, h, hc]
  rw [this]
  exact (isClosed_singleton.preimage continuous_mean_sqWeight).inter
    ((lowerSemicontinuous_gaussCost.comp WeightedLaw.continuous_val).isClosed_preimage c)

/-- A Bass plan of a probability law is a probability measure. -/
lemma IsBassPlan.isProbabilityMeasure [IsProbabilityMeasure μ] (h : IsBassPlan μ ν Θ) :
    IsProbabilityMeasure Θ :=
  have : IsProbabilityMeasure (Θ.map fun p ↦ p.1) := by rw [h.map_fst]; infer_instance
  Measure.isProbabilityMeasure_of_map (measurable_fst (α := ℝ) (β := ℝ × ℝ)).aemeasurable

/-- The source of a Bass plan has the second moment of `μ`. -/
lemma IsBassPlan.memLp_fst (h : IsBassPlan μ ν Θ) (hμ : MemLp id 2 μ) :
    MemLp (fun p ↦ p.1) 2 Θ := by
  rw [← h.map_fst] at hμ
  exact hμ.comp_of_map measurable_fst.aemeasurable

/-- The target of a Bass plan has the second moment of `ν`. -/
lemma IsBassPlan.memLp_target (h : IsBassPlan μ ν Θ) (hν : MemLp id 2 ν) :
    MemLp (fun p ↦ p.2.1) 2 Θ := by
  rw [← h.map_snd] at hν
  exact hν.comp_of_map (by fun_prop)

private lemma IsBassPlan.map_third [IsProbabilityMeasure μ] (h : IsBassPlan μ ν Θ) :
    Θ.map (fun p ↦ p.2.2) = gaussianReal 0 1 := by
  have := congrArg (Measure.map Prod.snd) h.map_noise
  rw [Measure.map_map measurable_snd (by fun_prop), ← Measure.snd, Measure.snd_prod] at this
  exact this

private lemma IsBassPlan.memLp_noise [IsProbabilityMeasure μ] (h : IsBassPlan μ ν Θ) :
    MemLp (fun p ↦ p.2.2) 2 Θ := by
  have hγ : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  rw [← h.map_third] at hγ
  exact hγ.comp_of_map (by fun_prop)

/-- The squared distance between target and noise is integrable. -/
lemma IsBassPlan.integrable_sq_sub [IsProbabilityMeasure μ] (h : IsBassPlan μ ν Θ)
    (hν : MemLp id 2 ν) : Integrable (fun p ↦ (p.2.1 - p.2.2) ^ 2) Θ :=
  ((h.memLp_target hν).sub h.memLp_noise).integrable_sq

private lemma IsBassPlan.lintegral_sqCost [IsProbabilityMeasure μ] (h : IsBassPlan μ ν Θ)
    (hν : MemLp id 2 ν) :
    ∫⁻ p, sqCost p.2.1 p.2.2 ∂Θ = ENNReal.ofReal (∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ) := by
  simp_rw [sqCost_eq]
  exact (ofReal_integral_eq_lintegral_ofReal (h.integrable_sq_sub hν)
    (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

/-- The martingale property of a Bass plan on the sets of the source. -/
lemma IsBassPlan.setIntegral_eq [IsProbabilityMeasure μ] (h : IsBassPlan μ ν Θ)
    (hν : MemLp id 2 ν) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ p in Prod.fst ⁻¹' s, p.2.1 ∂Θ = ∫ p in Prod.fst ⁻¹' s, p.1 ∂Θ := by
  have := h.isProbabilityMeasure
  have hm : MeasurableSpace.comap (Prod.fst : ℝ × ℝ × ℝ → ℝ) inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ℝ × ℝ)) := measurable_fst.comap_le
  rw [← setIntegral_condExp hm ((h.memLp_target hν).integrable one_le_two) ⟨s, hs, rfl⟩]
  exact integral_congr_ae (ae_restrict_of_ae h.condExp_eq)

/-- A law with the three marginals and the martingale property on the sets of the source is a
Bass plan. -/
lemma isBassPlan_of_setIntegral [IsProbabilityMeasure Θ] (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (h₁ : Θ.map (fun p ↦ p.1) = μ) (h₂ : Θ.map (fun p ↦ p.2.1) = ν)
    (h₃ : Θ.map (fun p ↦ (p.1, p.2.2)) = μ.prod (gaussianReal 0 1))
    (h₄ : ∀ s, MeasurableSet s →
      ∫ p in Prod.fst ⁻¹' s, p.2.1 ∂Θ = ∫ p in Prod.fst ⁻¹' s, p.1 ∂Θ) :
    IsBassPlan μ ν Θ := by
  refine ⟨h₁, h₂, h₃, ?_⟩
  have hm : MeasurableSpace.comap (Prod.fst : ℝ × ℝ × ℝ → ℝ) inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ℝ × ℝ)) := measurable_fst.comap_le
  have hx : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.1) Θ := by
    rw [← h₁] at hμ
    exact (hμ.comp_of_map measurable_fst.aemeasurable).integrable one_le_two
  have hy : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) Θ := by
    rw [← h₂] at hν
    exact (hν.comp_of_map (by fun_prop)).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hy (fun _ _ _ ↦ hx.integrableOn) ?_ ?_).symm
  · rintro _ ⟨s, hs, rfl⟩ _
    exact (h₄ s hs).symm
  · exact (comap_measurable (Prod.fst : ℝ × ℝ × ℝ → ℝ)).stronglyMeasurable.aestronglyMeasurable

/-- Given the source, the noise is standard normal and the target has mean the source. -/
lemma IsBassPlan.ae_condKernel [IsProbabilityMeasure μ] [IsFiniteMeasure Θ]
    (h : IsBassPlan μ ν Θ) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∀ᵐ x ∂μ, (Θ.condKernel x).map Prod.snd = gaussianReal 0 1 ∧
      MemLp (fun r ↦ r.1) 2 (Θ.condKernel x) ∧ ∫ r, r.1 ∂Θ.condKernel x = x := by
  set κ := Θ.condKernel
  have hfst : Θ.fst = μ := h.map_fst
  have hdis : μ ⊗ₘ κ = Θ := hfst ▸ Θ.disintegrate κ
  have hnoise : κ.map Prod.snd =ᵐ[μ] Kernel.const ℝ (gaussianReal 0 1) := by
    have : IsMarkovKernel (κ.map Prod.snd) := Kernel.IsMarkovKernel.map _ measurable_snd
    refine Kernel.ae_eq_of_compProd_eq (μ := μ) ?_
    rw [Measure.compProd_map measurable_snd, hdis, Measure.compProd_const]
    exact h.map_noise
  have hx : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (μ ⊗ₘ κ) := by
    rw [hdis]; exact (h.memLp_target hν).integrable one_le_two
  have hx2 : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ 2) (μ ⊗ₘ κ) := by
    rw [hdis]; exact (h.memLp_target hν).integrable_sq
  have hmean : ∀ᵐ x ∂μ, ∫ r, r.1 ∂κ x = x := by
    have hi : Integrable (fun x ↦ ∫ r, r.1 ∂κ x) μ := hx.integral_compProd
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi (hμ.integrable one_le_two)
      fun s hs _ ↦ ?_
    have e := h.setIntegral_eq hν hs
    have hs' : Prod.fst ⁻¹' s = s ×ˢ (univ : Set (ℝ × ℝ)) := prod_univ.symm
    rw [← hdis, hs', Measure.setIntegral_compProd hs MeasurableSet.univ hx.integrableOn,
      Measure.setIntegral_compProd hs MeasurableSet.univ] at e
    · simpa using e
    · refine Integrable.integrableOn ?_
      rw [hdis]; exact (h.memLp_fst hμ).integrable one_le_two
  filter_upwards [hnoise, hmean, ((Measure.integrable_compProd_iff hx2.1).1 hx2).1]
    with x h1 h2 h3
  rw [Kernel.map_apply _ measurable_snd, Kernel.const_apply] at h1
  exact ⟨h1, (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).2 h3, h2⟩

/-- A Bass plan gives a transport plan of no greater cost. -/
private lemma IsBassPlan.exists_isTransportPlan [IsProbabilityMeasure μ]
    (h : IsBassPlan μ ν Θ) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (ν' : WeightedLaw sqWeight) (hν' : ν'.toMeasure = ν) :
    ∃ q, IsTransportPlan μ ν' q ∧ ∫⁻ x, bassCost x (q x) ∂μ ≤ ∫⁻ p, sqCost p.2.1 p.2.2 ∂Θ := by
  have := h.isProbabilityMeasure
  set κ := Θ.condKernel
  have hfst : Θ.fst = μ := h.map_fst
  have hdis : μ ⊗ₘ κ = Θ := hfst ▸ Θ.disintegrate κ
  set π : Measure (ℝ × ℝ) := μ ⊗ₘ κ.map Prod.fst with hπ
  have hπ' : π = Θ.map (Prod.map id Prod.fst) := by
    rw [hπ, Measure.compProd_map measurable_fst, hdis]
  have h1 : π.fst = μ := by
    have : IsMarkovKernel (κ.map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
    exact Measure.fst_compProd _ _
  have h2 : π.snd = ν'.toMeasure := by
    rw [hπ', Measure.snd, Measure.map_map measurable_snd (by fun_prop), hν', ← h.map_snd]
    rfl
  obtain ⟨q, hq, hqπ⟩ := exists_isTransportPlan_compProd_eq h1 h2
  refine ⟨q, hq, ?_⟩
  have : IsMarkovKernel (κ.map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  have hae := Kernel.ae_eq_of_compProd_eq hqπ
  calc ∫⁻ x, bassCost x (q x) ∂μ ≤ ∫⁻ x, ∫⁻ r, sqCost r.1 r.2 ∂κ x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae, h.ae_condKernel hμ hν] with x h1 h2
        have h1' : (q x).toMeasure = (κ x).map Prod.fst :=
          h1.trans (Kernel.map_apply _ measurable_fst _)
        have hm : mean (q x) = x := by
          rw [mean, h1', integral_map measurable_fst.aemeasurable (by fun_prop)]
          exact h2.2.2
        rw [bassCost, ite_eq_left hm]
        exact transportCost_le h1'.symm h2.1
    _ = ∫⁻ p, sqCost p.2.1 p.2.2 ∂Θ := by
        conv_rhs => rw [← hdis]
        rw [Measure.lintegral_compProd]
        exact (continuous_sqCost.comp continuous_snd).measurable

/-- Optimal couplings with the normal law can be chosen measurably. -/
private lemma exists_measurable_optimal_coupling {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {q : X → ProbabilityMeasure ℝ} (hq : Measurable q) :
    ∃ ρ : X → ProbabilityMeasure (ℝ × ℝ), Measurable ρ ∧ ∀ᵐ x ∂μ,
      (ρ x : Measure (ℝ × ℝ)).fst = q x ∧ (ρ x : Measure (ℝ × ℝ)).snd = gaussianReal 0 1 ∧
        ∫⁻ r, sqCost r.1 r.2 ∂(ρ x : Measure (ℝ × ℝ)) = gaussCost (q x) := by
  have hne : Nonempty (ProbabilityMeasure (ℝ × ℝ)) :=
    ⟨⟨(gaussianReal 0 1).prod (gaussianReal 0 1), inferInstance⟩⟩
  let m₁ (r : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure ℝ := r.map Prod.fst
  let m₂ (r : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure ℝ := r.map Prod.snd
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hm₁ : Measurable m₁ := (ProbabilityMeasure.continuous_map continuous_fst).measurable
  have hm₂ : Measurable m₂ := (ProbabilityMeasure.continuous_map continuous_snd).measurable
  have hc : Measurable fun r : ProbabilityMeasure (ℝ × ℝ) ↦
      ∫⁻ z, sqCost z.1 z.2 ∂(r : Measure (ℝ × ℝ)) :=
    (lowerSemicontinuous_lintegral_probabilityMeasure
      (show LowerSemicontinuous fun z : ℝ × ℝ ↦ sqCost z.1 z.2 from
        continuous_sqCost.lowerSemicontinuous)).measurable
  have hg : Measurable fun p : ProbabilityMeasure ℝ ↦ gaussCost p :=
    lowerSemicontinuous_gaussCost.measurable
  set A : Set (X × ProbabilityMeasure (ℝ × ℝ)) :=
    {z | m₁ z.2 = q z.1} ∩ {z | m₂ z.2 = γ} ∩
      {z | ∫⁻ r, sqCost r.1 r.2 ∂(z.2 : Measure (ℝ × ℝ)) ≤ gaussCost (q z.1)}
  have hA : MeasurableSet A :=
    ((measurableSet_eq_fun (hm₁.comp measurable_snd) (hq.comp measurable_fst)).inter
      (measurableSet_eq_fun (hm₂.comp measurable_snd) measurable_const)).inter
      (measurableSet_le (hc.comp measurable_snd) (hg.comp (hq.comp measurable_fst)))
  obtain ⟨g, hg', hgA⟩ := hA.isMeasurableAnalytic.exists_selection
  have hgm : AEMeasurable g μ := measurable_universalCompletion_iff.1 hg' μ inferInstance
  refine ⟨hgm.mk g, hgm.measurable_mk, ?_⟩
  filter_upwards [hgm.ae_eq_mk] with x hx
  obtain ⟨π, h₁, h₂, hπ⟩ := exists_lintegral_eq_transportCost (μ := (q x : Measure ℝ))
    (ν := gaussianReal 0 1) continuous_sqCost.measurable
    fun y ↦ (continuous_sqCost.comp (continuous_const.prodMk continuous_id)).lowerSemicontinuous
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
  have hmem : x ∈ Prod.fst '' A := ⟨(x, ⟨π, this⟩), ⟨⟨Subtype.ext h₁, Subtype.ext h₂⟩, hπ.le⟩, rfl⟩
  obtain ⟨⟨e₁, e₂⟩, e₃⟩ := hgA x hmem
  rw [← hx]
  have f₁ : (g x : Measure (ℝ × ℝ)).fst = q x := congrArg Subtype.val e₁
  have f₂ : (g x : Measure (ℝ × ℝ)).snd = gaussianReal 0 1 := congrArg Subtype.val e₂
  exact ⟨f₁, f₂, le_antisymm e₃ (transportCost_le f₁ f₂)⟩

/-- A transport plan of finite cost gives a Bass plan of the same cost. -/
private lemma exists_isBassPlan_of_isTransportPlan [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {ν' : WeightedLaw sqWeight} (hν' : ν'.toMeasure = ν) {q : ℝ → WeightedLaw sqWeight}
    (hq : IsTransportPlan μ ν' q) (hfin : ∫⁻ x, bassCost x (q x) ∂μ ≠ ⊤) :
    ∃ Θ, IsBassPlan μ ν Θ ∧ ∫⁻ p, sqCost p.2.1 p.2.2 ∂Θ = ∫⁻ x, bassCost x (q x) ∂μ := by
  have hcm : Measurable fun x ↦ bassCost x (q x) :=
    measurable_bassCost.comp (measurable_id.prodMk hq.measurable)
  have hmean : ∀ᵐ x ∂μ, mean (q x) = x ∧ bassCost x (q x) = gaussCost (q x).toMeasure := by
    filter_upwards [ae_lt_top hcm hfin] with x hx
    by_cases h : mean (q x) = x
    · exact ⟨h, ite_eq_left h⟩
    · simp [bassCost, h] at hx
  obtain ⟨ρ, hρ, hρx⟩ := exists_measurable_optimal_coupling μ
    (q := fun x ↦ (q x).1) (WeightedLaw.continuous_val.measurable.comp hq.measurable)
  let κ : Kernel ℝ (ℝ × ℝ) := ⟨fun x ↦ (ρ x : Measure (ℝ × ℝ)), hρ.subtype_val⟩
  have : IsMarkovKernel κ := ⟨fun x ↦ (ρ x).2⟩
  have h₁ : (μ ⊗ₘ κ).map (fun p ↦ p.1) = μ := Measure.fst_compProd _ _
  have h₂ : (μ ⊗ₘ κ).map (fun p ↦ p.2.1) = ν := by
    have hb : (μ ⊗ₘ κ).snd = κ ∘ₘ μ := Measure.snd_compProd _ _
    rw [show (fun p : ℝ × ℝ × ℝ ↦ p.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hb,
      Measure.map_comp _ _ measurable_fst, ← hν', ← hq.bind_eq]
    refine Measure.bind_congr_right (hρx.mono fun x hx ↦ ?_)
    rw [Kernel.map_apply _ measurable_fst]
    exact hx.1
  have h₃ : (μ ⊗ₘ κ).map (fun p ↦ (p.1, p.2.2)) = μ.prod (gaussianReal 0 1) := by
    have : IsMarkovKernel (κ.map Prod.snd) := Kernel.IsMarkovKernel.map _ measurable_snd
    have e : μ ⊗ₘ κ.map Prod.snd = μ ⊗ₘ Kernel.const ℝ (gaussianReal 0 1) := by
      refine Measure.compProd_congr (hρx.mono fun x hx ↦ ?_)
      rw [Kernel.map_apply _ measurable_snd, Kernel.const_apply]
      exact hx.2.1
    rw [Measure.compProd_map measurable_snd, Measure.compProd_const] at e
    exact e
  have hy : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.2.1) (μ ⊗ₘ κ) := by
    have := hν.integrable one_le_two
    rw [← h₂] at this
    exact this.comp_measurable (by fun_prop)
  have hx : Integrable (fun p : ℝ × ℝ × ℝ ↦ p.1) (μ ⊗ₘ κ) := by
    have := hμ.integrable one_le_two
    rw [← h₁] at this
    exact this.comp_measurable measurable_fst
  refine ⟨μ ⊗ₘ κ, isBassPlan_of_setIntegral hμ hν h₁ h₂ h₃ fun s hs ↦ ?_, ?_⟩
  · have hs' : Prod.fst ⁻¹' s = s ×ˢ (univ : Set (ℝ × ℝ)) := prod_univ.symm
    rw [hs', Measure.setIntegral_compProd hs MeasurableSet.univ hy.integrableOn,
      Measure.setIntegral_compProd hs MeasurableSet.univ hx.integrableOn]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hρx, hmean] with x h h'
    have h3 : (q x).toMeasure = (ρ x : Measure (ℝ × ℝ)).map Prod.fst := h.1.symm
    have h4 := h'.1
    rw [mean, h3, integral_map measurable_fst.aemeasurable (by fun_prop)] at h4
    simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul]
    exact h4
  · rw [Measure.lintegral_compProd (f := fun p : ℝ × ℝ × ℝ ↦ sqCost p.2.1 p.2.2)
      (continuous_sqCost.comp continuous_snd).measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hρx, hmean] with x h h'
    exact h.2.2.trans h'.2.symm

private lemma gaussCost_le_of_coupling {p : Measure ℝ} (π : Measure (ℝ × ℝ)) (h₁ : π.fst = p)
    (h₂ : π.snd = gaussianReal 0 1) (hi : Integrable (fun r ↦ (r.1 - r.2) ^ 2) π) :
    gaussCost p ≤ ENNReal.ofReal (∫ r, (r.1 - r.2) ^ 2 ∂π) := by
  refine (transportCost_le h₁ h₂).trans_eq ?_
  simp_rw [sqCost_eq]
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

private lemma gaussCost_le {p : Measure ℝ} [IsProbabilityMeasure p] (hp : MemLp id 2 p) :
    gaussCost p ≤ ENNReal.ofReal (∫ y, y ^ 2 ∂p + 1) := by
  have hγ : ∫ z, z ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hγ2 : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by simp [integral_sq_gaussianReal]
  have hi : Integrable (fun r : ℝ × ℝ ↦ (r.1 - r.2) ^ 2) (p.prod (gaussianReal 0 1)) :=
    ((hp.comp_fst _).sub ((memLp_id_gaussianReal 2).comp_snd _)).integrable_sq
  have hi1 : Integrable (fun y ↦ y ^ 2) p := hp.integrable_sq
  have hi2 : Integrable (fun z ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have e : ∫ r, (r.1 - r.2) ^ 2 ∂p.prod (gaussianReal 0 1) = ∫ y, y ^ 2 ∂p + 1 := by
    rw [integral_prod _ hi]
    have h (y : ℝ) : ∫ z, (y - z) ^ 2 ∂gaussianReal 0 1 = y ^ 2 + 1 := by
      have hz : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      simp_rw [sub_sq]
      have h1 : Integrable (fun z : ℝ ↦ y ^ 2 - 2 * y * z) (gaussianReal 0 1) :=
        (integrable_const _).sub (hz.const_mul _)
      rw [integral_add h1 hi2, integral_sub (integrable_const _) (hz.const_mul _),
        integral_const_mul, hγ, hγ2]
      simp
    simp_rw [h]
    rw [integral_add hi1 (integrable_const _)]
    simp
  exact e ▸ gaussCost_le_of_coupling _ Measure.fst_prod Measure.snd_prod hi

private lemma gaussCost_ne_top (p : WeightedLaw sqWeight) : gaussCost p.toMeasure ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (gaussCost_le (memLp_toMeasure p))

private lemma mean_mix {p q r : WeightedLaw sqWeight} {a b : ℝ≥0}
    (h : r.toMeasure = a • p.toMeasure + b • q.toMeasure) :
    mean r = a * mean p + b * mean q := by
  have hp : Integrable (fun y ↦ y) p.toMeasure := (memLp_toMeasure p).integrable one_le_two
  have hq : Integrable (fun y ↦ y) q.toMeasure := (memLp_toMeasure q).integrable one_le_two
  rw [mean, h, integral_add_measure hp.smul_measure_nnreal hq.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

private lemma bassCost_convex (x : ℝ) {p q r : WeightedLaw sqWeight} {a b : ℝ≥0}
    (hab : a + b = 1) (h : r.toMeasure = a • p.toMeasure + b • q.toMeasure) :
    bassCost x r ≤ a * bassCost x p + b * bassCost x q := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add] at hab
    have : r = q := WeightedLaw.ext (by simp [h, hab])
    simp [this, hab]
  by_cases hb : b = 0
  · subst hb
    simp only [add_zero] at hab
    have : r = p := WeightedLaw.ext (by simp [h, hab])
    simp [this, hab]
  by_cases hp : mean p = x
  swap
  · simp [bassCost, hp, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha)]
  by_cases hq : mean q = x
  swap
  · simp [bassCost, hq, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hb)]
  have hr : mean r = x := by
    have hab' : (a : ℝ) + b = 1 := mod_cast hab
    rw [mean_mix h, hp, hq, ← add_mul, hab', one_mul]
  rw [bassCost, bassCost, bassCost, ite_eq_left hr, ite_eq_left hp, ite_eq_left hq]
  exact gaussCost_convex hab h

/-- The transform of a test function: the least value of `∫ ψ dp + W(p)` over the laws `p` with
mean `x`. -/
private noncomputable def bassTransform (ψ : C(ℝ, ℝ)) (x : ℝ) : ℝ :=
  ⨅ p : {p : WeightedLaw sqWeight // mean p = x},
    ∫ y, ψ y ∂p.1.toMeasure + (gaussCost p.1.toMeasure).toReal

/-- A law with a second moment, as a weighted law. -/
private def lawOfMemLp (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h : MemLp id 2 ρ) :
    WeightedLaw sqWeight :=
  ⟨⟨ρ, inferInstance⟩,
    show Integrable sqWeight ρ from (integrable_const 1).add h.integrable_sq⟩

private noncomputable def diracLaw (x : ℝ) : WeightedLaw sqWeight :=
  ⟨⟨Measure.dirac x, inferInstance⟩, (integrable_dirac eNorm_lt_top :
    Integrable sqWeight (Measure.dirac x))⟩

private lemma mean_diracLaw (x : ℝ) : mean (diracLaw x) = x := integral_dirac _ _

private instance (x : ℝ) : Nonempty {p : WeightedLaw sqWeight // mean p = x} :=
  ⟨⟨diracLaw x, mean_diracLaw x⟩⟩

private lemma le_integral_of_le {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) (p : WeightedLaw sqWeight) :
    Integrable ψ p.toMeasure ∧ m ≤ ∫ y, ψ y ∂p.toMeasure := by
  have hi : Integrable ψ p.toMeasure := by
    refine WeightedLaw.integrable_of_abs_le (a := |a| + |m|) (fun y ↦ ?_) p
    have hw := one_le_sqWeight y
    have h1 : a * sqWeight y ≤ |a| * sqWeight y :=
      mul_le_mul_of_nonneg_right (le_abs_self a) (zero_le_one.trans hw)
    have h2 := le_mul_of_one_le_right (abs_nonneg m) hw
    have h3 := neg_le_abs m
    have h4 := mul_nonneg (abs_nonneg a) (zero_le_one.trans hw)
    have h5 := mul_nonneg (abs_nonneg m) (zero_le_one.trans hw)
    rw [add_mul, abs_le]
    constructor <;> linarith [ha y, hm y]
  refine ⟨hi, ?_⟩
  simpa using integral_mono (integrable_const m) hi hm

private lemma bddBelow_bassTransform {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) (x : ℝ) :
    BddBelow (range fun p : {p : WeightedLaw sqWeight // mean p = x} ↦
      ∫ y, ψ y ∂p.1.toMeasure + (gaussCost p.1.toMeasure).toReal) :=
  ⟨m, forall_mem_range.2 fun p ↦
    le_add_of_le_of_nonneg (le_integral_of_le hm ha p.1).2 ENNReal.toReal_nonneg⟩

private lemma bassTransform_le {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) (p : WeightedLaw sqWeight) :
    bassTransform ψ (mean p) ≤ ∫ y, ψ y ∂p.toMeasure + (gaussCost p.toMeasure).toReal :=
  ciInf_le (bddBelow_bassTransform hm ha _) ⟨p, rfl⟩

private lemma le_bassTransform {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) (x : ℝ) : m ≤ bassTransform ψ x :=
  le_ciInf fun p ↦ le_add_of_le_of_nonneg (le_integral_of_le hm ha p.1).2 ENNReal.toReal_nonneg

private lemma bassTransform_le_dirac {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) (x : ℝ) : bassTransform ψ x ≤ ψ x + (x ^ 2 + 1) := by
  have h := bassTransform_le hm ha (diracLaw x)
  rw [mean_diracLaw] at h
  refine h.trans (add_le_add (integral_dirac _ _).le ?_)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (gaussCost_le (memLp_toMeasure (diracLaw x))).trans_eq ?_
  congr 2
  exact integral_dirac _ _

private lemma iInf_add_bassCost {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) (x : ℝ) :
    ⨅ p : WeightedLaw sqWeight, ((∫ y, ψ y ∂p.toMeasure : ℝ) : EReal) + (bassCost x p : EReal) =
      (bassTransform ψ x : EReal) := by
  have h (p : WeightedLaw sqWeight) (hp : mean p = x) :
      ((∫ y, ψ y ∂p.toMeasure : ℝ) : EReal) + (bassCost x p : EReal) =
        ((∫ y, ψ y ∂p.toMeasure + (gaussCost p.toMeasure).toReal : ℝ) : EReal) := by
    rw [bassCost, ite_eq_left hp, EReal.coe_add,
      EReal.coe_ennreal_toReal (gaussCost_ne_top p)]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_) (le_iInf fun p ↦ ?_)
  · induction c using EReal.rec with
    | bot => exact absurd hc not_lt_bot
    | top => exact le_top
    | coe c =>
      obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (EReal.coe_lt_coe_iff.1 hc)
      exact iInf_le_of_le p.1 ((h p.1 p.2).trans_le (EReal.coe_le_coe_iff.2 hp.le))
  · by_cases hp : mean p = x
    · rw [h p hp, EReal.coe_le_coe_iff, ← hp]
      exact bassTransform_le hm ha p
    · rw [bassCost, ite_eq_right hp, EReal.coe_ennreal_top, EReal.coe_add_top]
      exact le_top

private lemma erealIntegral_coe_ennreal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    erealIntegral μ (fun x ↦ (g x : EReal)) = ((∫⁻ x, g x ∂μ : ℝ≥0∞) : EReal) := by
  simpa using erealIntegral_const_add_coe_ennreal (μ := μ) 0 hg

/-- An optimal transport plan for the Bass cost, with the dual problem. -/
private lemma exists_optimal_plan [IsProbabilityMeasure μ] (ν' : WeightedLaw sqWeight) :
    ∃ q, IsTransportPlan μ ν' q ∧
      (∀ q', IsTransportPlan μ ν' q' → ∫⁻ x, bassCost x (q x) ∂μ ≤ ∫⁻ x, bassCost x (q' x) ∂μ) ∧
      ((∫⁻ x, bassCost x (q x) ∂μ : ℝ≥0∞) : EReal) =
        ⨆ (ψ : C(ℝ, ℝ)) (_ : (∃ m, ∀ y, m ≤ ψ y) ∧ ∃ a, ∀ y, ψ y ≤ a * sqWeight y),
          erealIntegral μ (fun x ↦ ⨅ p : WeightedLaw sqWeight,
              ((∫ y, ψ y ∂p.toMeasure : ℝ) : EReal) + (bassCost x p : EReal))
            - ((∫ y, ψ y ∂ν'.toMeasure : ℝ) : EReal) := by
  have hm (q : ℝ → WeightedLaw sqWeight) (hq : IsTransportPlan μ ν' q) :
      erealIntegral μ (fun x ↦ (bassCost x (q x) : EReal)) =
        ((∫⁻ x, bassCost x (q x) ∂μ : ℝ≥0∞) : EReal) :=
    erealIntegral_coe_ennreal μ
      (measurable_bassCost.comp (measurable_id.prodMk hq.measurable)).aemeasurable
  obtain ⟨⟨q, hq, hval⟩, hle⟩ := isLeast_erealIntegral_isTransportPlan (μ := μ) (w := sqWeight)
    one_le_sqWeight (C := fun x p ↦ (bassCost x p : EReal))
    (measurable_coe_ennreal_ereal.comp measurable_bassCost)
    (fun x ↦ continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_bassCost x) fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h)
    (ℓ := 0) (fun _ _ ↦ EReal.coe_ennreal_nonneg _)
    (fun x p q r a b hab h ↦ by
      have := EReal.coe_ennreal_le_coe_ennreal_iff.2 (bassCost_convex x hab h)
      rwa [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul] at this)
    ν'
  dsimp only at hval hle
  rw [hm q hq] at hval
  refine ⟨q, hq, fun q' hq' ↦ ?_, hval⟩
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← hm q' hq', hval]
  exact hle ⟨q', hq', rfl⟩

private lemma convexOn_bassTransform {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) : ConvexOn ℝ univ (bassTransform ψ) := by
  refine ⟨convex_univ, fun x _ z _ s t hs ht hst ↦ ?_⟩
  lift s to ℝ≥0 using hs
  lift t to ℝ≥0 using ht
  have hst' : ∑ i, ![s, t] i = 1 := by
    rw [Fin.sum_univ_two]; exact_mod_cast hst
  simp only [smul_eq_mul]
  have key (p : {p : WeightedLaw sqWeight // mean p = x})
      (q : {p : WeightedLaw sqWeight // mean p = z}) :
      bassTransform ψ (s * x + t * z) ≤
        s * (∫ y, ψ y ∂p.1.toMeasure + (gaussCost p.1.toMeasure).toReal) +
          t * (∫ y, ψ y ∂q.1.toMeasure + (gaussCost q.1.toMeasure).toReal) := by
    set r := WeightedLaw.mix Finset.univ ![s, t] hst' ![p.1, q.1]
    have hr : r.toMeasure = s • p.1.toMeasure + t • q.1.toMeasure := by
      simp [r, WeightedLaw.toMeasure_mix, Fin.sum_univ_two]
    have hmr : mean r = s * x + t * z := by rw [mean_mix hr, p.2, q.2]
    have hp := (le_integral_of_le hm ha p.1).1
    have hq := (le_integral_of_le hm ha q.1).1
    have hI : ∫ y, ψ y ∂r.toMeasure =
        s * ∫ y, ψ y ∂p.1.toMeasure + t * ∫ y, ψ y ∂q.1.toMeasure := by
      rw [hr, integral_add_measure hp.smul_measure_nnreal hq.smul_measure_nnreal,
        integral_smul_nnreal_measure, integral_smul_nnreal_measure]
      rfl
    have hW : (gaussCost r.toMeasure).toReal ≤
        s * (gaussCost p.1.toMeasure).toReal + t * (gaussCost q.1.toMeasure).toReal := by
      have h1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := s)) (gaussCost_ne_top p.1)
      have h2 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := t)) (gaussCost_ne_top q.1)
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
        (gaussCost_convex (by exact_mod_cast hst) hr)
      rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul] at this
    rw [← hmr]
    refine (bassTransform_le hm ha r).trans ?_
    rw [hI]
    linarith
  rcases (NNReal.coe_nonneg s).eq_or_lt with h0 | h0
  · have ht1 : (t : ℝ) = 1 := by rw [← h0, zero_add] at hst; exact hst
    simp [← h0, ht1]
  rcases (NNReal.coe_nonneg t).eq_or_lt with h1 | h1
  · have hs1 : (s : ℝ) = 1 := by rw [← h1, add_zero] at hst; exact hst
    simp [← h1, hs1]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' h1]
  refine le_ciInf fun q ↦ ?_
  rw [div_le_iff₀' h1, sub_le_comm, ← div_le_iff₀' h0]
  refine le_ciInf fun p ↦ ?_
  rw [div_le_iff₀' h0]
  linarith [key p q]

private lemma integrable_bassTransform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) : Integrable (bassTransform ψ) μ := by
  have hψ : Integrable ψ μ := (le_integral_of_le hm ha (lawOfMemLp μ hμ)).1
  have hc : Continuous (bassTransform ψ) :=
    continuousOn_univ.1 ((convexOn_bassTransform hm ha).continuousOn isOpen_univ)
  have h2 : Integrable (fun x ↦ ψ x + (x ^ 2 + 1)) μ :=
    hψ.add (hμ.integrable_sq.add (integrable_const 1))
  exact integrable_of_le_of_le (g₁ := fun _ ↦ m) hc.aestronglyMeasurable
    (ae_of_all _ (le_bassTransform hm ha)) (ae_of_all _ (bassTransform_le_dirac hm ha))
    (integrable_const m) h2

/-- Test functions that nearly attain the value of an optimal Bass plan. -/
private lemma exists_dual_test [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hΘ : IsOptimalBassPlan μ ν Θ) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (ψ : C(ℝ, ℝ)) (m a : ℝ), (∀ y, m ≤ ψ y) ∧ (∀ y, ψ y ≤ a * sqWeight y) ∧
      ∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ - ε ≤ ∫ x, bassTransform ψ x ∂μ - ∫ y, ψ y ∂ν := by
  let ν' := lawOfMemLp ν hν
  obtain ⟨q, hq, hmin, hdual⟩ := exists_optimal_plan (μ := μ) ν'
  obtain ⟨q', hq', hle⟩ := hΘ.1.exists_isTransportPlan hμ hν ν' rfl
  rw [hΘ.1.lintegral_sqCost hν] at hle
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hmin q' hq').trans hle)
  obtain ⟨Θ₀, hΘ₀, hcost⟩ := exists_isBassPlan_of_isTransportPlan hμ hν (ν' := ν') rfl hq hfin
  have hV : ∫⁻ x, bassCost x (q x) ∂μ = ENNReal.ofReal (∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ) := by
    refine le_antisymm ((hmin q' hq').trans hle) ?_
    rw [← hcost, hΘ₀.lintegral_sqCost hν]
    exact ENNReal.ofReal_le_ofReal (hΘ.2 _ hΘ₀)
  have h0 : 0 ≤ ∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ := integral_nonneg fun _ ↦ sq_nonneg _
  have hlt : ((∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ - ε : ℝ) : EReal) <
      ((∫⁻ x, bassCost x (q x) ∂μ : ℝ≥0∞) : EReal) := by
    rw [hV, EReal.coe_ennreal_ofReal, max_eq_left h0, EReal.coe_lt_coe_iff]
    linarith
  rw [hdual] at hlt
  obtain ⟨ψ, hψ⟩ := lt_iSup_iff.1 hlt
  obtain ⟨⟨⟨m, hm⟩, a, ha⟩, hψ⟩ := lt_iSup_iff.1 hψ
  refine ⟨ψ, m, a, hm, ha, ?_⟩
  simp only [iInf_add_bassCost hm ha] at hψ
  rw [erealIntegral_coe (integrable_bassTransform hμ hm ha), ← EReal.coe_sub,
    EReal.coe_lt_coe_iff] at hψ
  exact hψ.le

/-- The convex function `u ↦ sup_y (2uy - y² - ψ y)`. -/
private noncomputable def bassDual (ψ : C(ℝ, ℝ)) (u : ℝ) : ℝ :=
  ⨆ y, 2 * u * y - y ^ 2 - ψ y

private lemma le_bassDual {ψ : C(ℝ, ℝ)} {m : ℝ} (hm : ∀ y, m ≤ ψ y) (u y : ℝ) :
    2 * u * y - y ^ 2 - ψ y ≤ bassDual ψ u := by
  refine le_ciSup (f := fun y ↦ 2 * u * y - y ^ 2 - ψ y) ⟨u ^ 2 - m, ?_⟩ y
  refine forall_mem_range.2 fun z ↦ ?_
  nlinarith [sq_nonneg (z - u), hm z]

private lemma bassDual_le {ψ : C(ℝ, ℝ)} {m : ℝ} (hm : ∀ y, m ≤ ψ y) (u : ℝ) :
    bassDual ψ u ≤ u ^ 2 - m :=
  ciSup_le fun z ↦ by nlinarith [sq_nonneg (z - u), hm z]

private lemma convexOn_bassDual {ψ : C(ℝ, ℝ)} {m : ℝ} (hm : ∀ y, m ≤ ψ y) :
    ConvexOn ℝ univ (bassDual ψ) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ciSup_le fun y ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (le_bassDual hm u y) hs
  have h2 := mul_le_mul_of_nonneg_left (le_bassDual hm v y) ht
  obtain rfl : t = 1 - s := by linarith
  simp only [smul_eq_mul]
  nlinarith

private lemma continuous_bassDual {ψ : C(ℝ, ℝ)} {m : ℝ} (hm : ∀ y, m ≤ ψ y) :
    Continuous (bassDual ψ) :=
  continuousOn_univ.1 ((convexOn_bassDual hm).continuousOn isOpen_univ)

private lemma integrable_bassDual_add {ψ : C(ℝ, ℝ)} {m : ℝ} (hm : ∀ y, m ≤ ψ y) (k : ℝ) :
    Integrable (fun z ↦ bassDual ψ (z + k)) (gaussianReal 0 1) := by
  have h2 : MemLp (fun z : ℝ ↦ z + k) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).add (memLp_const k)
  refine integrable_of_le_of_le
    (g₁ := fun z ↦ 2 * (z + k) * 0 - 0 ^ 2 - ψ 0) (g₂ := fun z ↦ (z + k) ^ 2 - m)
    ((continuous_bassDual hm).comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ le_bassDual hm _ _) (ae_of_all _ fun z ↦ bassDual_le hm _) ?_
    (h2.integrable_sq.sub (integrable_const m))
  simp

private lemma bassTransform_le_bassDual {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) {x k : ℝ}
    (hsub : ∀ x', bassTransform ψ x + 2 * k * (x' - x) ≤ bassTransform ψ x') :
    bassTransform ψ x ≤ 1 - ∫ z, bassDual ψ (z + k) ∂gaussianReal 0 1 + 2 * k * x := by
  set γ := gaussianReal 0 1 with hγ
  set d := TopologicalSpace.denseSeq ℝ
  set φ : ℝ → ℝ → ℝ := fun z y ↦ 2 * (z + k) * y - y ^ 2 - ψ y with hφ
  set yN : ℕ → ℝ → ℝ := Nat.rec (fun _ ↦ d 0)
    (fun N g z ↦ if φ z (g z) ≤ φ z (d (N + 1)) then d (N + 1) else g z) with hyN
  have hs (N z) : yN (N + 1) z =
      if φ z (yN N z) ≤ φ z (d (N + 1)) then d (N + 1) else yN N z := rfl
  have hφm {g : ℝ → ℝ} (hg : Measurable g) : Measurable fun z ↦ φ z (g z) := by
    have := ψ.continuous.measurable.comp hg
    simp only [hφ]
    fun_prop
  have hym (N) : Measurable (yN N) := by
    induction N with
    | zero => exact measurable_const
    | succ N ih =>
      have e : yN (N + 1) = fun z ↦
          if φ z (yN N z) ≤ φ z (d (N + 1)) then d (N + 1) else yN N z := rfl
      rw [e]
      exact Measurable.ite (measurableSet_le (hφm ih) (hφm measurable_const)) measurable_const ih
  have hyb (N) : ∃ C, ∀ z, |yN N z| ≤ C := by
    induction N with
    | zero => exact ⟨|d 0|, fun _ ↦ le_rfl⟩
    | succ N ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨max C |d (N + 1)|, fun z ↦ ?_⟩
      rw [hs]
      split_ifs
      exacts [le_max_right _ _, (hC z).trans (le_max_left _ _)]
  have hmono (z) : Monotone fun N ↦ φ z (yN N z) := by
    refine monotone_nat_of_le_succ fun N ↦ ?_
    rw [hs]
    split_ifs with h
    exacts [h, le_rfl]
  have hge (z N) : φ z (d N) ≤ φ z (yN N z) := by
    cases N with
    | zero => exact le_rfl
    | succ N =>
      rw [hs]
      split_ifs with h
      exacts [le_rfl, (not_le.1 h).le]
  have hlim (z) : Tendsto (fun N ↦ φ z (yN N z)) atTop (𝓝 (bassDual ψ (z + k))) := by
    have hb : ∀ y, φ z y ≤ bassDual ψ (z + k) := le_bassDual hm (z + k)
    have hsup : ⨆ N, φ z (yN N z) = bassDual ψ (z + k) := by
      have hbdd : BddAbove (range fun N ↦ φ z (yN N z)) :=
        ⟨_, forall_mem_range.2 fun _ ↦ hb _⟩
      refine le_antisymm (ciSup_le fun _ ↦ hb _) (ciSup_le fun y ↦ ?_)
      have hc : Continuous (φ z) := by simp only [hφ]; fun_prop
      refine (TopologicalSpace.denseRange_denseSeq ℝ).induction_on y
        (isClosed_le hc continuous_const) fun N ↦ ?_
      exact (hge z N).trans (le_ciSup hbdd N)
    exact hsup ▸ tendsto_atTop_ciSup (hmono z) ⟨_, forall_mem_range.2 fun _ ↦ hb _⟩
  have hyL (N) : MemLp (yN N) 2 γ := by
    obtain ⟨C, hC⟩ := hyb N
    exact MemLp.of_bound (hym N).aestronglyMeasurable C (ae_of_all _ hC)
  have hzL : MemLp (fun z : ℝ ↦ z) 2 γ := memLp_id_gaussianReal 2
  have hψi (N) : Integrable (fun z ↦ ψ (yN N z)) γ := by
    obtain ⟨C, hC⟩ := hyb N
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
    exact Integrable.of_bound (ψ.continuous.comp_aestronglyMeasurable (hym N).aestronglyMeasurable)
      D (ae_of_all _ fun z ↦ hD _ (abs_le.1 (hC z)))
  have hφi (N) : Integrable (fun z ↦ φ z (yN N z)) γ := by
    have h1 : Integrable (fun z ↦ (z + k) * yN N z) γ :=
      (hzL.add (memLp_const k)).integrable_mul (hyL N)
    have h2 := ((h1.const_mul 2).sub (hyL N).integrable_sq).sub (hψi N)
    refine h2.congr (ae_of_all _ fun z ↦ ?_)
    simp only [hφ, Pi.sub_apply]
    ring
  have hN (N) : bassTransform ψ x ≤ 1 - ∫ z, φ z (yN N z) ∂γ + 2 * k * x := by
    set ρ := γ.map (yN N) with hρ
    have : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff (hym N).aemeasurable).2 inferInstance
    have hρL : MemLp id 2 ρ :=
      (memLp_map_measure_iff aestronglyMeasurable_id (hym N).aemeasurable).2 (hyL N)
    let p := lawOfMemLp ρ hρL
    have hmean : mean p = ∫ z, yN N z ∂γ :=
      integral_map (hym N).aemeasurable aestronglyMeasurable_id
    have hI : ∫ y, ψ y ∂p.toMeasure = ∫ z, ψ (yN N z) ∂γ :=
      integral_map (hym N).aemeasurable ψ.continuous.aestronglyMeasurable
    have hsq : Integrable (fun z ↦ (yN N z - z) ^ 2) γ := ((hyL N).sub hzL).integrable_sq
    have hW : (gaussCost p.toMeasure).toReal ≤ ∫ z, (yN N z - z) ^ 2 ∂γ := by
      refine ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ sq_nonneg _) ?_
      have hpair : AEMeasurable (fun z ↦ (yN N z, z)) γ :=
        ((hym N).prodMk measurable_id).aemeasurable
      have hsqm : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ (r.1 - r.2) ^ 2)
          (γ.map fun z ↦ (yN N z, z)) := by fun_prop
      refine (gaussCost_le_of_coupling (γ.map fun z ↦ (yN N z, z))
        (Measure.fst_map_prodMk (hym N) measurable_id)
        ((Measure.snd_map_prodMk (hym N) measurable_id).trans Measure.map_id)
        ((integrable_map_measure hsqm hpair).2 hsq)).trans_eq ?_
      rw [integral_map hpair hsqm]
    have h1 := (hsub (mean p)).trans (bassTransform_le hm ha p)
    rw [hI, hmean] at h1
    have hz2 : ∫ z, z ^ 2 ∂γ = 1 := by simp [hγ, integral_sq_gaussianReal]
    have hyi : Integrable (yN N) γ := (hyL N).integrable one_le_two
    have e : ∫ z, (yN N z - z) ^ 2 ∂γ =
        1 - ∫ z, φ z (yN N z) ∂γ - ∫ z, ψ (yN N z) ∂γ + 2 * k * ∫ z, yN N z ∂γ := by
      have h1 : Integrable (fun z ↦ z ^ 2 - φ z (yN N z)) γ := hzL.integrable_sq.sub (hφi N)
      have h2 : Integrable (fun z ↦ z ^ 2 - φ z (yN N z) - ψ (yN N z)) γ := h1.sub (hψi N)
      have h3 : ∫ z, (yN N z - z) ^ 2 ∂γ =
          ∫ z, z ^ 2 - φ z (yN N z) - ψ (yN N z) + 2 * k * yN N z ∂γ := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [hφ]
        ring
      rw [h3, integral_add h2 (hyi.const_mul _), integral_sub h1 (hψi N),
        integral_sub hzL.integrable_sq (hφi N), integral_const_mul, hz2]
    linear_combination h1 + hW + e
  have hF : Integrable (fun z ↦ bassDual ψ (z + k)) γ := integrable_bassDual_add hm k
  have ht := integral_tendsto_of_tendsto_of_monotone hφi hF (ae_of_all _ hmono)
    (ae_of_all _ hlim)
  exact ge_of_tendsto' ((ht.const_sub 1).add_const (2 * k * x)) hN

/-- The gap in the inequality `2uy - y² - ψ y ≤ bassDual ψ u` at `u = z + k`. -/
private noncomputable def bassGap (ψ : C(ℝ, ℝ)) (k : ℝ) (r : ℝ × ℝ) : ℝ :=
  bassDual ψ (r.2 + k) - (2 * (r.2 + k) * r.1 - r.1 ^ 2 - ψ r.1)

private lemma integral_bassGap_le {ψ : C(ℝ, ℝ)} {m a : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) {x k : ℝ}
    (hsub : ∀ x', bassTransform ψ x + 2 * k * (x' - x) ≤ bassTransform ψ x')
    {ρ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ρ] (h₁ : ρ.map Prod.snd = gaussianReal 0 1)
    (h₂ : MemLp (fun r ↦ r.1) 2 ρ) (h₃ : ∫ r, r.1 ∂ρ = x) :
    ∫⁻ r, ENNReal.ofReal (bassGap ψ k r) ∂ρ ≤ ENNReal.ofReal
        (∫ r, ψ r.1 ∂ρ + ∫ r, (r.1 - r.2) ^ 2 ∂ρ - bassTransform ψ x) ∧
      0 ≤ ∫ r, ψ r.1 ∂ρ + ∫ r, (r.1 - r.2) ^ 2 ∂ρ - bassTransform ψ x := by
  have hz : MemLp (fun r : ℝ × ℝ ↦ r.2) 2 ρ := by
    have hγ : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    rw [← h₁] at hγ
    exact hγ.comp_of_map measurable_snd.aemeasurable
  have hz2 : ∫ r, r.2 ^ 2 ∂ρ = 1 := by
    have e : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by simp [integral_sq_gaussianReal]
    rw [← h₁, integral_map measurable_snd.aemeasurable (by fun_prop)] at e
    exact e
  have hF : Integrable (fun r : ℝ × ℝ ↦ bassDual ψ (r.2 + k)) ρ := by
    have := integrable_bassDual_add hm k
    rw [← h₁] at this
    exact this.comp_measurable measurable_snd
  have hFe : ∫ r, bassDual ψ (r.2 + k) ∂ρ =
      ∫ z, bassDual ψ (z + k) ∂gaussianReal 0 1 := by
    rw [← h₁, integral_map measurable_snd.aemeasurable]
    exact ((continuous_bassDual hm).comp
      (continuous_id.add continuous_const)).aestronglyMeasurable
  have hy : Integrable (fun r : ℝ × ℝ ↦ r.1) ρ := h₂.integrable one_le_two
  have hzy : Integrable (fun r : ℝ × ℝ ↦ r.2 * r.1) ρ := hz.integrable_mul h₂
  have hψ : Integrable (fun r : ℝ × ℝ ↦ ψ r.1) ρ := by
    have h2 : Integrable (fun r : ℝ × ℝ ↦ |a| * (1 + r.1 ^ 2) + |m|) ρ :=
      (((integrable_const 1).add h₂.integrable_sq).const_mul _).add (integrable_const _)
    refine integrable_of_le_of_le (g₁ := fun _ ↦ m)
      (ψ.continuous.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun r ↦ hm _)
      (ae_of_all _ fun r ↦ ?_) (integrable_const m) h2
    have h1 : a * (1 + r.1 ^ 2) ≤ |a| * (1 + r.1 ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
    exact (ha r.1).trans (h1.trans (le_add_of_nonneg_right (abs_nonneg m)))
  have h1 : Integrable (fun r : ℝ × ℝ ↦ bassDual ψ (r.2 + k) - 2 * (r.2 * r.1)) ρ :=
    hF.sub (hzy.const_mul 2)
  have h2 : Integrable
      (fun r : ℝ × ℝ ↦ bassDual ψ (r.2 + k) - 2 * (r.2 * r.1) - 2 * k * r.1) ρ :=
    h1.sub (hy.const_mul (2 * k))
  have h3 : Integrable
      (fun r : ℝ × ℝ ↦ bassDual ψ (r.2 + k) - 2 * (r.2 * r.1) - 2 * k * r.1 + r.1 ^ 2) ρ :=
    h2.add h₂.integrable_sq
  have hge : (fun r ↦ bassGap ψ k r) = fun r ↦
      bassDual ψ (r.2 + k) - 2 * (r.2 * r.1) - 2 * k * r.1 + r.1 ^ 2 + ψ r.1 := by
    funext r; rw [bassGap]; ring
  have hg : Integrable (fun r ↦ bassGap ψ k r) ρ := by rw [hge]; exact h3.add hψ
  have hg0 : ∀ r, 0 ≤ bassGap ψ k r := fun r ↦ sub_nonneg.2 (le_bassDual hm _ _)
  have eg : ∫ r, bassGap ψ k r ∂ρ =
      ∫ z, bassDual ψ (z + k) ∂gaussianReal 0 1 - 2 * ∫ r, r.2 * r.1 ∂ρ - 2 * k * x
        + ∫ r, r.1 ^ 2 ∂ρ + ∫ r, ψ r.1 ∂ρ := by
    rw [hge, integral_add h3 hψ, integral_add h2 h₂.integrable_sq,
      integral_sub h1 (hy.const_mul (2 * k)), integral_sub hF (hzy.const_mul 2), integral_const_mul,
      integral_const_mul, hFe, h₃]
  have es : ∫ r, (r.1 - r.2) ^ 2 ∂ρ = ∫ r, r.1 ^ 2 ∂ρ - 2 * ∫ r, r.2 * r.1 ∂ρ + 1 := by
    have h4 : Integrable (fun r : ℝ × ℝ ↦ r.1 ^ 2 - 2 * (r.2 * r.1)) ρ :=
      h₂.integrable_sq.sub (hzy.const_mul 2)
    have h5 : ∫ r, (r.1 - r.2) ^ 2 ∂ρ = ∫ r, r.1 ^ 2 - 2 * (r.2 * r.1) + r.2 ^ 2 ∂ρ :=
      integral_congr_ae (ae_of_all _ fun r ↦ by ring)
    rw [h5, integral_add h4 hz.integrable_sq,
      integral_sub h₂.integrable_sq (hzy.const_mul 2), integral_const_mul, hz2]
  have hle : ∫ r, bassGap ψ k r ∂ρ ≤
      ∫ r, ψ r.1 ∂ρ + ∫ r, (r.1 - r.2) ^ 2 ∂ρ - bassTransform ψ x := by
    linarith [bassTransform_le_bassDual hm ha hsub]
  rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0)]
  exact ⟨ENNReal.ofReal_le_ofReal hle, (integral_nonneg hg0).trans hle⟩

private lemma measurable_bassGap {ψ : C(ℝ, ℝ)} {m : ℝ} (hm : ∀ y, m ≤ ψ y) {k : ℝ → ℝ}
    (hk : Measurable k) : Measurable fun p : ℝ × ℝ × ℝ ↦ bassGap ψ (k p.1) p.2 := by
  have h1 : Measurable fun p : ℝ × ℝ × ℝ ↦ bassDual ψ (p.2.2 + k p.1) :=
    (continuous_bassDual hm).measurable.comp (by fun_prop)
  have h2 : Measurable fun p : ℝ × ℝ × ℝ ↦ ψ p.2.1 := ψ.continuous.measurable.comp (by fun_prop)
  exact h1.sub ((by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦
    2 * (p.2.2 + k p.1) * p.2.1 - p.2.1 ^ 2).sub h2)

/-- The gap of a Bass plan is small in mean when the test function nearly attains its value. -/
private lemma IsBassPlan.lintegral_bassGap_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hΘ : IsBassPlan μ ν Θ)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {ψ : C(ℝ, ℝ)} {m a ε : ℝ} (hm : ∀ y, m ≤ ψ y)
    (ha : ∀ y, ψ y ≤ a * sqWeight y) {k : ℝ → ℝ} (hk : Measurable k)
    (hsub : ∀ x x', bassTransform ψ x + 2 * k x * (x' - x) ≤ bassTransform ψ x')
    (hdual : ∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ - ε ≤ ∫ x, bassTransform ψ x ∂μ - ∫ y, ψ y ∂ν) :
    ∫⁻ p, ENNReal.ofReal (bassGap ψ (k p.1) p.2) ∂Θ ≤ ENNReal.ofReal ε := by
  have := hΘ.isProbabilityMeasure
  set κ := Θ.condKernel
  have hfst : Θ.fst = μ := hΘ.map_fst
  have hdis : μ ⊗ₘ κ = Θ := hfst ▸ Θ.disintegrate κ
  have hi : Integrable (fun p : ℝ × ℝ × ℝ ↦ ψ p.2.1) (μ ⊗ₘ κ) := by
    have : Integrable ψ ν := (le_integral_of_le hm ha (lawOfMemLp ν hν)).1
    rw [hdis]
    rw [← hΘ.map_snd] at this
    exact this.comp_measurable (by fun_prop)
  have hq : Integrable (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 - p.2.2) ^ 2) (μ ⊗ₘ κ) := by
    rw [hdis]; exact hΘ.integrable_sq_sub hν
  have hsum : Integrable (fun p : ℝ × ℝ × ℝ ↦ ψ p.2.1 + (p.2.1 - p.2.2) ^ 2) (μ ⊗ₘ κ) :=
    hi.add hq
  have hrI : Integrable (bassTransform ψ) μ := integrable_bassTransform hμ hm ha
  set B : ℝ → ℝ := fun x ↦ ∫ s, ψ s.1 + (s.1 - s.2) ^ 2 ∂κ x - bassTransform ψ x
  have hBI : Integrable B μ := hsum.integral_compProd.sub hrI
  have hB : ∫ x, B x ∂μ ≤ ε := by
    have e : ∫ x, ∫ s, ψ s.1 + (s.1 - s.2) ^ 2 ∂κ x ∂μ =
        ∫ y, ψ y ∂ν + ∫ p, (p.2.1 - p.2.2) ^ 2 ∂Θ := by
      rw [← Measure.integral_compProd hsum, integral_add hi hq, hdis, ← hΘ.map_snd,
        integral_map (by fun_prop) ψ.continuous.aestronglyMeasurable]
    have h : ∫ x, B x ∂μ =
        ∫ x, ∫ s, ψ s.1 + (s.1 - s.2) ^ 2 ∂κ x ∂μ - ∫ x, bassTransform ψ x ∂μ :=
      integral_sub hsum.integral_compProd hrI
    linarith
  have hae : ∀ᵐ x ∂μ, ∫⁻ s, ENNReal.ofReal (bassGap ψ (k x) s) ∂κ x ≤ ENNReal.ofReal (B x) ∧
      0 ≤ B x := by
    filter_upwards [hΘ.ae_condKernel hμ hν, ((Measure.integrable_compProd_iff hi.1).1 hi).1,
      ((Measure.integrable_compProd_iff hq.1).1 hq).1] with x hx h1 h2
    have e : B x = ∫ s, ψ s.1 ∂κ x + ∫ s, (s.1 - s.2) ^ 2 ∂κ x - bassTransform ψ x :=
      congrArg (· - bassTransform ψ x) (integral_add h1 h2)
    rw [e]
    exact integral_bassGap_le hm ha (hsub x) hx.1 hx.2.1 hx.2.2
  conv_lhs => rw [← hdis]
  rw [Measure.lintegral_compProd (by exact (measurable_bassGap hm hk).ennreal_ofReal)]
  refine (lintegral_mono_ae (hae.mono fun x hx ↦ hx.1)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hBI (hae.mono fun x hx ↦ hx.2)]
  exact ENNReal.ofReal_le_ofReal hB

/-- **Near potentials** of an optimal Bass plan: convex functions `F n` and shifts `k n` of the
noise such that `2 y` is a subgradient of `F n` at `z + k n x` up to an error `g n` that tends to
zero almost everywhere. -/
lemma IsOptimalBassPlan.exists_near_potentials [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hΘ : IsOptimalBassPlan μ ν Θ) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) :
    ∃ (F k : ℕ → ℝ → ℝ) (g : ℕ → ℝ × ℝ × ℝ → ℝ), (∀ n, ConvexOn ℝ univ (F n)) ∧
      (∀ n, Measurable (k n)) ∧
      (∀ n x (s : ℝ × ℝ) z,
        F n (s.2 + k n x) + 2 * s.1 * (z - s.2) - g n (x, s) ≤ F n (z + k n x)) ∧
      ∀ᵐ p ∂Θ, Tendsto (fun n ↦ g n p) atTop (𝓝 0) := by
  choose ψ m b hm hb hdual using fun n : ℕ ↦
    exists_dual_test hΘ hμ hν (ε := (1 / 2) ^ n) (by positivity)
  set r : ℕ → ℝ → ℝ := fun n ↦ bassTransform (ψ n)
  set k : ℕ → ℝ → ℝ := fun n x ↦ derivWithin (r n) (Ioi x) x / 2
  have hrc (n) : ConvexOn ℝ univ (r n) := convexOn_bassTransform (hm n) (hb n)
  have hkm (n) : Measurable (k n) :=
    (monotoneOn_univ.1 (by simpa using (hrc n).monotoneOn_rightDeriv)).measurable.div_const 2
  have hsub (n x x') : r n x + 2 * k n x * (x' - x) ≤ r n x' := by
    have hx : x ∈ interior (univ : Set ℝ) := by simp
    have e : 2 * k n x = derivWithin (r n) (Ioi x) x := mul_div_cancel₀ _ two_ne_zero
    rw [e]
    rcases lt_trichotomy x x' with hlt | rfl | hlt
    · have := (hrc n).rightDeriv_le_slope_of_mem_interior hx (mem_univ x') hlt
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at this
      linarith
    · simp
    · have := ((hrc n).slope_le_leftDeriv_of_mem_interior (mem_univ x') hx hlt).trans
        ((hrc n).leftDeriv_le_rightDeriv_of_mem_interior hx)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at this
      linarith
  set g : ℕ → ℝ × ℝ × ℝ → ℝ := fun n p ↦ bassGap (ψ n) (k n p.1) p.2
  have hg0 (n p) : 0 ≤ g n p := sub_nonneg.2 (le_bassDual (hm n) _ _)
  have hgm (n) : Measurable fun p ↦ ENNReal.ofReal (g n p) :=
    (measurable_bassGap (hm n) (hkm n)).ennreal_ofReal
  have hbound (n) : ∫⁻ p, ENNReal.ofReal (g n p) ∂Θ ≤ ENNReal.ofReal ((1 / 2) ^ n) :=
    hΘ.1.lintegral_bassGap_le hμ hν (hm n) (hb n) (hkm n) (hsub n) (hdual n)
  refine ⟨fun n ↦ bassDual (ψ n), k, g, fun n ↦ convexOn_bassDual (hm n), hkm,
    fun n x s z ↦ ?_, ?_⟩
  · have := le_bassDual (hm n) (z + k n x) s.1
    simp only [g, bassGap]
    linarith
  have hsum : ∫⁻ p, ∑' n, ENNReal.ofReal (g n p) ∂Θ ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (hgm n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (Summable.tsum_le_tsum hbound (by simp) (by simp))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hgm) hsum] with p hp
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hp.ne)
  simpa [Function.comp_def, ENNReal.toReal_ofReal (hg0 _ _)] using this

/-- **An optimal Bass plan exists** between laws with a second moment in convex order. -/
theorem exists_isOptimalBassPlan [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (h : ConvexOrder μ ν) :
    ∃ Θ, IsOptimalBassPlan μ ν Θ := by
  let ν' := lawOfMemLp ν hν
  obtain ⟨q, hq, hmin, -⟩ := exists_optimal_plan (μ := μ) ν'
  obtain ⟨κ, _, hκν, hκ⟩ := h.exists_martingaleKernel (hμ.integrable one_le_two)
    (hν.integrable one_le_two)
  have h₂ : (μ ⊗ₘ κ).snd = ν'.toMeasure := (Measure.snd_compProd _ _).trans hκν
  obtain ⟨q₁, hq₁, hqκ⟩ := exists_isTransportPlan_compProd_eq (Measure.fst_compProd _ _) h₂
  have hfin : ∫⁻ x, bassCost x (q x) ∂μ ≠ ⊤ := by
    have hw' : Measurable fun y : ℝ ↦ ENNReal.ofReal (y ^ 2 + 1) := by fun_prop
    have hi : Integrable (fun y : ℝ ↦ y ^ 2 + 1) ν := hν.integrable_sq.add (integrable_const 1)
    refine ne_top_of_le_ne_top (b := ∫⁻ y, ENNReal.ofReal (y ^ 2 + 1) ∂ν) ?_
      ((hmin q₁ hq₁).trans ?_)
    · rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y ↦ by positivity)]
      exact ENNReal.ofReal_ne_top
    refine le_of_le_of_eq (lintegral_mono_ae ?_) (hq₁.lintegral_eq (μ := μ) hw').symm
    filter_upwards [Kernel.ae_eq_of_compProd_eq hqκ, hκ] with x hx hx'
    have hx₁ : (q₁ x).toMeasure = κ x := hx
    have hm : mean (q₁ x) = x := by rw [mean, hx₁]; exact hx'.2
    have h2 := memLp_toMeasure (q₁ x)
    have h3 : Integrable (fun y : ℝ ↦ y ^ 2) (q₁ x).toMeasure := h2.integrable_sq
    rw [bassCost, ite_eq_left hm]
    refine (gaussCost_le h2).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (h3.fun_add (integrable_const 1))
      (ae_of_all _ fun y ↦ by positivity), integral_add h3 (integrable_const _)]
    simp
  obtain ⟨Θ, hΘ, hcost⟩ := exists_isBassPlan_of_isTransportPlan hμ hν (ν' := ν') rfl hq hfin
  refine ⟨Θ, hΘ, fun Θ' hΘ' ↦ ?_⟩
  obtain ⟨q', hq', hle⟩ := hΘ'.exists_isTransportPlan hμ hν ν' rfl
  have := (hcost.le.trans (hmin q' hq')).trans hle
  rw [hΘ.lintegral_sqCost hν, hΘ'.lintegral_sqCost hν] at this
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 this

/-- Two laws with second moments have a Bass plan exactly when they are in convex order. -/
theorem exists_isBassPlan_iff_convexOrder [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) : (∃ Θ, IsBassPlan μ ν Θ) ↔ ConvexOrder μ ν := by
  refine ⟨fun ⟨Θ, h⟩ ↦ ?_, fun h ↦ (exists_isOptimalBassPlan hμ hν h).imp fun _ h ↦ h.1⟩
  have := h.isProbabilityMeasure
  have : IsMarkovKernel (Θ.condKernel.map Prod.fst) :=
    Kernel.IsMarkovKernel.map _ measurable_fst
  have hdis : μ ⊗ₘ Θ.condKernel = Θ := (show Θ.fst = μ from h.map_fst) ▸ Θ.disintegrate _
  have hν' : Θ.condKernel.map Prod.fst ∘ₘ μ = ν := by
    rw [← Measure.snd_compProd, Measure.compProd_map measurable_fst, hdis, Measure.snd,
      Measure.map_map measurable_snd (by fun_prop), ← h.map_snd]
    rfl
  refine hν' ▸ ConvexOrder.of_martingaleKernel ?_
  filter_upwards [h.ae_condKernel hμ hν] with x hx
  rw [Kernel.map_apply _ measurable_fst]
  refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).2 hx.2.1
    |>.integrable one_le_two, ?_⟩
  rw [integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact hx.2.2

end MathFinLib
