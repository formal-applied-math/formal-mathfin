/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.CyclicMonotonicity
public import MathFinLib.Probability.Laws.ConvexOrder
public import MathFinLib.Probability.Analysis.Pythagoras
public import MathFinLib.Probability.Laws.WeakTransport.Monotonicity
import MathFinLib.Probability.Laws.Strassen
import MathFinLib.Probability.Laws.WeakTransport.Coupling
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# The Brenier-Strassen theorem

The weak transport problem whose cost is the squared distance from the source `x` to the mean of
the conditional law of the target, on a space of finite dimension, from a law `μ` with a second
moment to a law `ν` with a first moment. Its value is the squared distance from `μ` to the laws
below `ν` in convex order, the closest such law is unique, and it is the image of `μ` under the
gradient of a convex function, which is nonexpansive. The gradient comes from the cost monotonicity
of an optimal plan and the proximal map of a convex function; Brenier's theorem is not used.

## Main definitions

* `MathFinLib.normWeight`: the weight `1 + ‖y‖`.
* `MathFinLib.barycentreCost`: the squared distance to the mean.

## Main results

* `MathFinLib.weakTransportCost_barycentreCost_eq_iInf`: the value of the problem.
* `MathFinLib.exists_gradient_map_convexOrder`: the Brenier-Strassen theorem.

## References

* [J. Backhoff-Veraguas, M. Beiglböck and G. Pammer, *Existence, duality, and cyclical monotonicity
  for weak transport costs*][BackhoffBeiglbockPammer2019], Theorem 1.4, with Lemma 6.1 for the
  squared distance. The closest law and the formula for the value were first proved by Gozlan,
  Roberto, Samson, Shu and Tetali in dimension one and by Alfonsi, Corbetta and Jourdain in any
  dimension (see the source). The other statements are due to Gozlan and Juillet for compactly
  supported laws, who removed compactness in a later version; the source did this independently.
* [N. Gozlan and N. Juillet, *On a mixture of Brenier and Strassen theorems*][GozlanJuillet2020].

## Tags

optimal transport, weak transport, convex order, Brenier theorem, Strassen theorem
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MathFinLib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The weight `1 + ‖y‖`: its weighted laws are the laws with a first moment. -/
def normWeight (E : Type*) [NormedAddCommGroup E] : C(E, ℝ) := ⟨fun y ↦ 1 + ‖y‖, by fun_prop⟩

/-- The squared distance from the source to the mean of the conditional law of the target. -/
noncomputable def barycentreCost (x : E) (p : WeightedLaw (normWeight E)) : ℝ≥0∞ :=
  ‖x - ∫ y, y ∂p.toMeasure‖ₑ ^ 2

private lemma integrable_id_toMeasure (p : WeightedLaw (normWeight E)) :
    Integrable id p.toMeasure := by
  refine Integrable.mono' (g := normWeight E) p.2 aestronglyMeasurable_id (.of_forall fun y ↦ ?_)
  simp [normWeight]

private lemma continuous_mean :
    Continuous fun p : WeightedLaw (normWeight E) ↦ ∫ y, y ∂p.toMeasure := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := stdOrthonormalBasis ℝ E
  have h (p : WeightedLaw (normWeight E)) :
      ∫ y, y ∂p.toMeasure = ∑ i, (∫ y, inner ℝ (b i) y ∂p.toMeasure) • b i := by
    conv_lhs => rw [← b.sum_repr' (∫ y, y ∂p.toMeasure)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_inner (show Integrable (fun y ↦ y) p.toMeasure from integrable_id_toMeasure p)]
  simp_rw [h]
  refine continuous_finsetSum _ fun i _ ↦ Continuous.smul ?_ continuous_const
  refine WeightedLaw.continuous_integral (w := normWeight E)
    (φ := ⟨fun y ↦ inner ℝ (b i) y, by fun_prop⟩) (a := 1) fun y ↦ ?_
  have := abs_real_inner_le_norm (b i) y
  rw [b.norm_eq_one, one_mul] at this
  simp only [ContinuousMap.coe_mk, normWeight, one_mul]
  linarith

private lemma measurable_uncurry_barycentreCost :
    Measurable (Function.uncurry (barycentreCost (E := E))) := by
  have : Continuous (Function.uncurry (barycentreCost (E := E))) :=
    (ENNReal.continuous_pow 2).comp
      (continuous_fst.sub (continuous_mean.comp continuous_snd)).eNorm
  exact this.measurable

private lemma continuous_barycentreCost (x : E) : Continuous (barycentreCost x) :=
  (ENNReal.continuous_pow 2).comp (continuous_const.sub continuous_mean).eNorm

private lemma integral_of_toMeasure_eq {p q r : WeightedLaw (normWeight E)} {a b : ℝ≥0}
    (h : r.toMeasure = a • p.toMeasure + b • q.toMeasure) :
    ∫ y, y ∂r.toMeasure = (a : ℝ) • ∫ y, y ∂p.toMeasure + (b : ℝ) • ∫ y, y ∂q.toMeasure := by
  have hp : Integrable (fun y ↦ y) p.toMeasure := integrable_id_toMeasure p
  have hq : Integrable (fun y ↦ y) q.toMeasure := integrable_id_toMeasure q
  rw [h, integral_add_measure hp.smul_measure_nnreal hq.smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

private lemma isConvex_barycentreCost (x : E) : WeightedLaw.IsConvex (barycentreCost x) := by
  intro p q r a b hab h
  have hab' : (a : ℝ) + b = 1 := mod_cast hab
  have hx : x - ∫ y, y ∂r.toMeasure =
      (a : ℝ) • (x - ∫ y, y ∂p.toMeasure) + (b : ℝ) • (x - ∫ y, y ∂q.toMeasure) := by
    have hx1 : (a : ℝ) • x + (b : ℝ) • x = x := by rw [← add_smul, hab', one_smul]
    rw [integral_of_toMeasure_eq h, smul_sub, smul_sub, sub_add_sub_comm, hx1]
  have key := ((convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2).2
    (mem_univ (x - ∫ y, y ∂p.toMeasure)) (mem_univ (x - ∫ y, y ∂q.toMeasure))
    a.coe_nonneg b.coe_nonneg hab'
  simp only [Pi.pow_apply, smul_eq_mul] at key
  simp only [barycentreCost, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hx]
  refine (ENNReal.ofReal_le_ofReal key).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (sq_nonneg _))
    (mul_nonneg b.coe_nonneg (sq_nonneg _)), ENNReal.ofReal_mul a.coe_nonneg,
    ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- The means of a plan form a law below the target in convex order, at no greater cost. -/
private lemma IsTransportPlan.map_mean {μ : Measure E} [IsProbabilityMeasure μ]
    {ν : WeightedLaw (normWeight E)} {q : E → WeightedLaw (normWeight E)}
    (hq : IsTransportPlan μ ν q) {T : E → E} (hT : T = fun x ↦ ∫ y, y ∂(q x).toMeasure) :
    (IsProbabilityMeasure (μ.map T) ∧ Integrable id (μ.map T) ∧
        ConvexOrder (μ.map T) ν.toMeasure) ∧
      transportCost (fun x z ↦ ‖x - z‖ₑ ^ 2) μ (μ.map T) ≤ ∫⁻ x, barycentreCost x (q x) ∂μ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hTm : Measurable T := hT ▸ (continuous_mean.measurable.comp hq.measurable)
  have hsnd : (μ ⊗ₘ hq.kernel).snd = ν.toMeasure := hq.compProd_kernel.2
  have key {f : E → ℝ} (hf : Integrable f ν.toMeasure) :
      (∀ᵐ x ∂μ, Integrable f (q x).toMeasure) ∧
        Integrable (fun x ↦ ∫ y, f y ∂(q x).toMeasure) μ ∧
        ∫ y, f y ∂ν.toMeasure = ∫ x, ∫ y, f y ∂(q x).toMeasure ∂μ := by
    rw [← hsnd] at hf ⊢
    have hF : Integrable (fun z : E × E ↦ f z.2) (μ ⊗ₘ hq.kernel) :=
      hf.comp_measurable measurable_snd
    refine ⟨((Measure.integrable_compProd_iff hF.1).1 hF).1, hF.integral_compProd, ?_⟩
    rw [Measure.snd, integral_map measurable_snd.aemeasurable hf.1, Measure.integral_compProd hF]
    rfl
  have hν : Integrable (fun y ↦ ‖y‖) ν.toMeasure := (integrable_id_toMeasure ν).norm
  have hint : Integrable id (μ.map T) := by
    rw [integrable_map_measure aestronglyMeasurable_id hTm.aemeasurable]
    refine (key hν).2.1.mono' hTm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simpa [hT] using norm_integral_le_integral_norm (μ := (q x).toMeasure) fun y ↦ y
  refine ⟨⟨inferInstance, hint, fun φ hφ hφη hφν ↦ ?_⟩, ?_⟩
  · rw [integral_map hTm.aemeasurable hφη.1]
    refine (integral_mono_ae (hφη.comp_measurable hTm) (key hφν).2.1 ?_).trans_eq (key hφν).2.2.symm
    filter_upwards [(key hφν).1] with x hx
    have := ConvexOrder.dirac_integral_le (q x).toMeasure (integrable_id_toMeasure _) hφ
      (integrable_dirac (by simp)) hx
    simpa [hT] using this
  · have hpair : Measurable fun x ↦ (x, T x) := measurable_id.prodMk hTm
    refine iInf₂_le_of_le (μ.map fun x ↦ (x, T x)) ⟨?_, ?_⟩ ?_
    · exact (Measure.fst_map_prodMk measurable_id hTm).trans Measure.map_id
    · exact Measure.snd_map_prodMk measurable_id hTm
    · rw [lintegral_map (by fun_prop) hpair]
      simp [barycentreCost, hT]

/-- Gluing a coupling of `μ` and `η` to a martingale kernel from `η` to `ν` gives a plan whose
means are those of the coupling. -/
private lemma exists_isTransportPlan_mean_eq {μ η : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] {ν : WeightedLaw (normWeight E)} (hη : Integrable id η)
    (h : ConvexOrder η ν.toMeasure) {π : Measure (E × E)} [IsFiniteMeasure π] (h₁ : π.fst = μ)
    (h₂ : π.snd = η) :
    ∃ q, IsTransportPlan μ ν q ∧ ∀ᵐ x ∂μ, Integrable id (π.condKernel x) ∧
      ∫ y, y ∂(q x).toMeasure = ∫ z, z ∂(π.condKernel x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨κ, _, hκν, hκ⟩ := h.exists_martingaleKernel hη (integrable_id_toMeasure ν)
  have hdis : μ ⊗ₘ π.condKernel = π := h₁ ▸ π.disintegrate π.condKernel
  have hη' : π.condKernel ∘ₘ μ = η := by rw [← Measure.snd_compProd, hdis, h₂]
  have hρ₁ : (μ ⊗ₘ (κ ∘ₖ π.condKernel)).fst = μ := Measure.fst_compProd _ _
  have hρ₂ : (μ ⊗ₘ (κ ∘ₖ π.condKernel)).snd = ν.toMeasure := by
    rw [Measure.snd_compProd, ← Measure.comp_assoc, hη', hκν]
  obtain ⟨q, hq, hqρ⟩ := exists_isTransportPlan_compProd_eq hρ₁ hρ₂
  refine ⟨q, hq, ?_⟩
  have hae := Kernel.ae_eq_of_compProd_eq hqρ
  have hint : Integrable (fun z : E × E ↦ z.2) (μ ⊗ₘ π.condKernel) := by
    have : Integrable id (μ ⊗ₘ π.condKernel).snd := by rwa [Measure.snd_compProd, hη']
    exact this.comp_measurable measurable_snd
  filter_upwards [hae, ((Measure.integrable_compProd_iff hint.1).1 hint).1,
    Measure.ae_ae_of_ae_comp (hη'.symm ▸ hκ)] with x hx hxi hxκ
  have hx' : (q x).toMeasure = (κ ∘ₖ π.condKernel) x := hx
  refine ⟨hxi, ?_⟩
  have hi : Integrable (fun y ↦ y) ((κ ∘ₖ π.condKernel) x) := hx' ▸ integrable_id_toMeasure (q x)
  rw [hx', Kernel.integral_comp hi]
  exact integral_congr_ae (hxκ.mono fun z hz ↦ hz.2)

/-- The least cost is the least squared distance to a law below the target in convex order. -/
theorem weakTransportCost_barycentreCost_eq_iInf {μ : Measure E} [IsProbabilityMeasure μ]
    (ν : WeightedLaw (normWeight E)) :
    weakTransportCost μ barycentreCost ν = ⨅ (η : Measure E) (_ : IsProbabilityMeasure η ∧
      Integrable id η ∧ ConvexOrder η ν.toMeasure), transportCost (fun x z ↦ ‖x - z‖ₑ ^ 2) μ η := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine le_antisymm (le_iInf₂ fun η ⟨_, hη, h⟩ ↦ le_iInf₂ fun π ⟨h₁, h₂⟩ ↦ ?_)
    (le_iInf₂ fun q hq ↦ ?_)
  · have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
    obtain ⟨q, hq, hae⟩ := exists_isTransportPlan_mean_eq hη h h₁ h₂
    have hdis : μ ⊗ₘ π.condKernel = π := h₁ ▸ π.disintegrate π.condKernel
    refine (weakTransportCost_le hq).trans ?_
    conv_rhs => rw [← hdis]
    rw [Measure.lintegral_compProd (by fun_prop)]
    refine lintegral_mono_ae (hae.mono fun x hx ↦ ?_)
    rw [lintegral_enorm_sub_sq_eq _ hx.1, barycentreCost, hx.2]
    exact le_self_add
  · exact iInf₂_le_of_le _ (hq.map_mean rfl).1 (hq.map_mean rfl).2

/-- **The Brenier-Strassen theorem.** Let the space have finite dimension, `μ` a second and `ν` a
first moment. Among the laws below `ν` in convex order exactly one is closest to `μ` in the squared
distance. It is the image of `μ` under a nonexpansive map `P` that is the gradient of a convex
function, and a plan from `μ` to `ν` is optimal if and only if its conditional law at `x` has mean
`P x` for almost every `x`. -/
theorem exists_gradient_map_convexOrder {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (ν : WeightedLaw (normWeight E)) :
    ∃ (φ : E → ℝ) (P : E → E), ConvexOn ℝ univ φ ∧ LipschitzWith 1 P ∧
      (∀ x, HasFDerivAt φ (innerSL ℝ (P x)) x) ∧ Integrable id (μ.map P) ∧
      ConvexOrder (μ.map P) ν.toMeasure ∧
      transportCost (fun x z ↦ ‖x - z‖ₑ ^ 2) μ (μ.map P) =
        weakTransportCost μ barycentreCost ν ∧
      (∀ η : Measure E, IsProbabilityMeasure η → Integrable id η → ConvexOrder η ν.toMeasure →
        transportCost (fun x z ↦ ‖x - z‖ₑ ^ 2) μ η = weakTransportCost μ barycentreCost ν →
          η = μ.map P) ∧
      ∀ q, IsTransportPlan μ ν q →
        (∫⁻ x, barycentreCost x (q x) ∂μ = weakTransportCost μ barycentreCost ν ↔
          ∀ᵐ x ∂μ, ∫ y, y ∂(q x).toMeasure = P x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hw : ∀ y, 1 ≤ normWeight E y := fun y ↦ le_add_of_nonneg_right (norm_nonneg y)
  have hCm := measurable_uncurry_barycentreCost (E := E)
  have hC (x : E) := (continuous_barycentreCost x).lowerSemicontinuous
  have hmeas {q : E → WeightedLaw (normWeight E)} (hq : IsTransportPlan μ ν q) :
      Measurable fun x ↦ barycentreCost x (q x) :=
    hCm.comp (measurable_id.prodMk hq.measurable)
  set V := weakTransportCost μ barycentreCost ν with hV
  have hVtop : V ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (weakTransportCost_le (isTransportPlan_const μ ν))
    have h := (hμ.sub (memLp_const (∫ y, y ∂ν.toMeasure))).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (f := id - fun _ ↦ ∫ y, y ∂ν.toMeasure)
      (aestronglyMeasurable_id.sub aestronglyMeasurable_const)] at h
    exact (show ∫⁻ x, barycentreCost x ν ∂μ < ∞ by simpa [barycentreCost] using h).ne
  obtain ⟨q₀, hq₀, hopt⟩ := exists_isTransportPlan_lintegral_eq (μ := μ) hw hCm hC
    isConvex_barycentreCost ν
  set T : E → E := fun x ↦ ∫ y, y ∂(q₀ x).toMeasure with hT
  obtain ⟨Γ, -, hΓ0, hmono⟩ := isCostMonotone_of_lintegral_eq hw hCm hC isConvex_barycentreCost
    hq₀ hopt hVtop
  have hcyc (N : ℕ) (x : Fin N → E) (σ : Equiv.Perm (Fin N)) (hx : ∀ i, x i ∈ Γ) :
      0 ≤ ∑ i, inner ℝ (x i - T (x i)) (T (x i) - T (x (σ i))) := by
    set S := ∑ i, inner ℝ (x i - T (x i)) (T (x i) - T (x (σ i))) with hS
    set D := ∑ i, ‖T (x i) - T (x (σ i))‖ ^ 2 with hD
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have key (t : ℝ≥0) (ht : t ≤ 1) : 0 ≤ 2 * (t : ℝ) * S + (t : ℝ) ^ 2 * D := by
      have ha : ∑ j, ![1 - t, t] j = 1 := by simp [Fin.sum_univ_two, tsub_add_cancel_of_le ht]
      let m i := WeightedLaw.mix Finset.univ ![1 - t, t] ha ![q₀ (x i), q₀ (x (σ i))]
      have hm i : (m i).toMeasure =
          (1 - t) • (q₀ (x i)).toMeasure + t • (q₀ (x (σ i))).toMeasure := by
        simp [m, WeightedLaw.toMeasure_mix, Fin.sum_univ_two]
      have hsum : ∑ i, (m i).toMeasure = ∑ i, (q₀ (x i)).toMeasure := by
        simp_rw [hm]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
          Equiv.sum_comp σ fun i ↦ (q₀ (x i)).toMeasure, ← add_smul, tsub_add_cancel_of_le ht,
          one_smul]
      have hmean i : x i - ∫ y, y ∂(m i).toMeasure =
          (x i - T (x i)) + (t : ℝ) • (T (x i) - T (x (σ i))) := by
        rw [integral_of_toMeasure_eq (hm i), NNReal.coe_sub ht, NNReal.coe_one]
        simp only [hT]
        module
      have h := hmono N x m hx hsum
      simp only [barycentreCost, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hmean] at h
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
        ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
      simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, Finset.sum_add_distrib, ← Finset.mul_sum] at h
      change ∑ i, ‖x i - T (x i)‖ ^ 2 ≤
        ∑ i, ‖x i - T (x i)‖ ^ 2 + 2 * ((t : ℝ) * S) + (t : ℝ) ^ 2 * D at h
      linarith
    by_contra! hSneg
    have hD1 : 0 < D + 1 := by linarith
    set t : ℝ := min 1 (-S / (D + 1)) with ht
    have ht0 : 0 < t := lt_min one_pos (div_pos (neg_pos.2 hSneg) hD1)
    have h := key ⟨t, ht0.le⟩ (min_le_left _ _)
    change 0 ≤ 2 * t * S + t ^ 2 * D at h
    have h1 : t * (D + 1) ≤ -S := (le_div_iff₀ hD1).1 (min_le_right _ _)
    nlinarith [mul_neg_of_pos_of_neg ht0 hSneg, mul_le_mul_of_nonneg_left h1 ht0.le, sq_nonneg t]
  obtain ⟨φ, P, hφ, hP, hder, hPT⟩ := exists_convexOn_gradient_eq hcyc
  have hPae : ∀ᵐ x ∂μ, P x = T x := Filter.Eventually.mono (show Γ ∈ ae μ from hΓ0) hPT
  have hmap : μ.map P = μ.map T := Measure.map_congr hPae
  have hbelow := hq₀.map_mean hT
  have hcost {q : E → WeightedLaw (normWeight E)}
      (h : ∀ᵐ x ∂μ, ∫ y, y ∂(q x).toMeasure = P x) : ∫⁻ x, barycentreCost x (q x) ∂μ = V := by
    refine (lintegral_congr_ae ?_).trans hopt
    filter_upwards [h, hPae] with x hx hx'
    simp only [barycentreCost, hx, hx', hT]
  have huniq {q : E → WeightedLaw (normWeight E)} (hq : IsTransportPlan μ ν q)
      (hqV : ∫⁻ x, barycentreCost x (q x) ∂μ = V) :
      ∀ᵐ x ∂μ, ∫ y, y ∂(q x).toMeasure = P x := by
    have ha : ∑ j : Fin 2, ![(2 : ℝ≥0)⁻¹, 2⁻¹] j = 1 := by
      simp [Fin.sum_univ_two, ← two_mul]
    let r x := WeightedLaw.mix Finset.univ ![(2 : ℝ≥0)⁻¹, 2⁻¹] ha ![q x, q₀ x]
    have hmix : WeightedLaw.mix Finset.univ ![(2 : ℝ≥0)⁻¹, 2⁻¹] ha ![ν, ν] = ν := by
      refine WeightedLaw.ext ?_
      rw [WeightedLaw.toMeasure_mix]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← add_smul]
      rw [← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]
    have hr : IsTransportPlan μ ν r := by
      have h := isTransportPlan_mix (μ := μ) (s := Finset.univ) ha (ν := ![ν, ν]) (q := ![q, q₀])
        (Fin.forall_fin_two.2 ⟨hq, hq₀⟩)
      rw [hmix] at h
      convert h using 3 with x
      ext j : 1
      fin_cases j <;> rfl
    have hpar x : barycentreCost x (r x)
        + ‖(2 : ℝ)⁻¹ • (∫ y, y ∂(q x).toMeasure - T x)‖ₑ ^ 2
        = 2⁻¹ * barycentreCost x (q x) + 2⁻¹ * barycentreCost x (q₀ x) := by
      have hr' : (r x).toMeasure =
          (2 : ℝ≥0)⁻¹ • (q x).toMeasure + (2 : ℝ≥0)⁻¹ • (q₀ x).toMeasure := by
        simp [r, WeightedLaw.toMeasure_mix, Fin.sum_univ_two]
      have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      simp only [barycentreCost, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        integral_of_toMeasure_eq hr', h2, hT]
      set u := ∫ y, y ∂(q x).toMeasure
      set v := ∫ y, y ∂(q₀ x).toMeasure
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have h := parallelogram_law_with_norm ℝ ((2 : ℝ)⁻¹ • (x - u)) ((2 : ℝ)⁻¹ • (x - v))
      have h1 : (2 : ℝ)⁻¹ • (x - u) + (2 : ℝ)⁻¹ • (x - v) =
          x - (((2 : ℝ≥0)⁻¹ : ℝ) • u + ((2 : ℝ≥0)⁻¹ : ℝ) • v) := by
        push_cast
        module
      have h3 : (2 : ℝ)⁻¹ • (x - u) - (2 : ℝ)⁻¹ • (x - v) = -((2 : ℝ)⁻¹ • (u - v)) := by module
      rw [h1, h3, norm_neg, norm_smul ((2 : ℝ)⁻¹) (x - u), norm_smul ((2 : ℝ)⁻¹) (x - v),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at h
      push_cast at h ⊢
      linear_combination h
    have hsum := lintegral_congr (μ := μ) hpar
    rw [lintegral_add_left (hmeas hr), lintegral_add_left ((hmeas hq).const_mul _),
      lintegral_const_mul _ (hmeas hq), lintegral_const_mul _ (hmeas hq₀), hqV, hopt, ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul] at hsum
    have h0 : ∫⁻ x, ‖(2 : ℝ)⁻¹ • (∫ y, y ∂(q x).toMeasure - T x)‖ₑ ^ 2 ∂μ = 0 := by
      refine nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hVtop).1 ?_)
      rw [add_zero]
      exact le_of_le_of_eq (add_le_add_left (weakTransportCost_le hr) _) hsum
    have hm : Measurable fun x ↦ ‖(2 : ℝ)⁻¹ • (∫ y, y ∂(q x).toMeasure - T x)‖ₑ ^ 2 :=
      ((((continuous_mean.measurable.comp hq.measurable).sub
        (continuous_mean.measurable.comp hq₀.measurable)).const_smul _).eNorm).pow_const 2
    filter_upwards [(lintegral_eq_zero_iff hm).1 h0, hPae] with x hx hx'
    rw [hx']
    simpa [sub_eq_zero] using hx
  have hPcost : transportCost (fun x z ↦ ‖x - z‖ₑ ^ 2) μ (μ.map P) = V := by
    rw [hmap]
    refine le_antisymm (hbelow.2.trans_eq hopt) ?_
    rw [hV, weakTransportCost_barycentreCost_eq_iInf]
    exact iInf₂_le (μ.map T) hbelow.1
  refine ⟨φ, P, hφ, hP, hder, hmap ▸ hbelow.1.2.1, hmap ▸ hbelow.1.2.2, hPcost,
    fun η _ hη h hηV ↦ ?_, fun q hq ↦ ⟨huniq hq, hcost⟩⟩
  have hc : Measurable (Function.uncurry fun x z : E ↦ ‖x - z‖ₑ ^ 2) := by
    simp only [Function.uncurry_def]
    fun_prop
  obtain ⟨π, h₁, h₂, hπ⟩ := exists_lintegral_eq_transportCost (μ := μ) (ν := η) hc
    fun x ↦ ((ENNReal.continuous_pow 2).comp
      (continuous_const.sub continuous_id).eNorm).lowerSemicontinuous
  have : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, h₁, measure_univ]⟩
  have hπV : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π ≤ V := (hπ.trans hηV).le
  obtain ⟨q, hq, hae⟩ := exists_isTransportPlan_mean_eq hη h h₁ h₂
  have hdis : μ ⊗ₘ π.condKernel = π := h₁ ▸ π.disintegrate π.condKernel
  set g : E → ℝ≥0∞ := fun x ↦ ∫⁻ z, ‖z - ∫ y, y ∂(q x).toMeasure‖ₑ ^ 2 ∂π.condKernel x with hg
  have hgm : Measurable g := by
    have hm : Measurable fun x ↦ ∫ y, y ∂(q x).toMeasure :=
      continuous_mean.measurable.comp hq.measurable
    exact Measurable.lintegral_kernel_prod_right'
      (f := fun z : E × E ↦ ‖z.2 - ∫ y, y ∂(q z.1).toMeasure‖ₑ ^ 2)
      ((measurable_snd.sub (hm.comp measurable_fst)).eNorm.pow_const 2)
  have hsplit : ∫⁻ z, ‖z.1 - z.2‖ₑ ^ 2 ∂π =
      (∫⁻ x, barycentreCost x (q x) ∂μ) + ∫⁻ x, g x ∂μ := by
    conv_lhs => rw [← hdis]
    rw [Measure.lintegral_compProd (by fun_prop), ← lintegral_add_left (hmeas hq)]
    refine lintegral_congr_ae (hae.mono fun x hx ↦ ?_)
    simp only [hg, barycentreCost, hx.2]
    exact lintegral_enorm_sub_sq_eq _ hx.1 x
  rw [hsplit] at hπV
  have hqV : ∫⁻ x, barycentreCost x (q x) ∂μ = V :=
    le_antisymm (le_self_add.trans hπV) (weakTransportCost_le hq)
  have hg0 : ∫⁻ x, g x ∂μ = 0 := by
    rw [hqV] at hπV
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hVtop).1 (by rwa [add_zero]))
  have hdirac : ∀ᵐ x ∂μ, π.condKernel x = Measure.dirac (P x) := by
    filter_upwards [(lintegral_eq_zero_iff hgm).1 hg0, huniq hq hqV] with x hx hx'
    have h0 : ∀ᵐ z ∂π.condKernel x, z = P x := by
      have := (lintegral_eq_zero_iff (by fun_prop)).1 hx
      filter_upwards [this] with z hz
      simpa [hx', sub_eq_zero] using hz
    calc π.condKernel x = (π.condKernel x).map id := Measure.map_id.symm
      _ = (π.condKernel x).map fun _ ↦ P x := Measure.map_congr h0
      _ = Measure.dirac (P x) := by simp
  rw [← h₂]
  conv_lhs => rw [← hdis]
  rw [Measure.snd_compProd, Measure.bind_congr_right hdirac,
    Measure.bind_dirac_eq_map _ hP.continuous.measurable]

end MathFinLib
