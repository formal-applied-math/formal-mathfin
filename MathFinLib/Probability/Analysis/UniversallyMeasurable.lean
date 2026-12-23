/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import MathFinLib.Probability.Analysis.UniversalCompletion
public import Mathlib.Probability.Kernel.Basic
import BrownianMotion.Choquet.AnalyticSetPolish
import BrownianMotion.Choquet.Capacity
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Universally measurable sections and kernels

Robust models in discrete time build the laws on a path space from transition kernels that are only
universally measurable. This file proves the facts about such kernels that the robust binomial model
of `Models/Binomial/RobustDuality.lean` needs.

## Main results

* `exists_universallyMeasurable_section`: a measurable map from a nonempty standard Borel space to a
  standard Borel space has a universally measurable right inverse on its range (Jankov and von
  Neumann).
* `exists_measure_prod_eq_lintegral`: an s-finite measure and a universally measurable s-finite
  kernel have a composition on the product σ-algebra.

## References

* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995], Theorems 18.1 and 21.10

## Tags

analytic set, universally measurable set, measurable selection, kernel, MSC 28A35, MSC 28B20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology PiNat
open scoped ENNReal

namespace MathFinLib

/-! ### Sections -/

/-- Let `Y` be a measurable map from a nonempty Polish space `X` to a Polish space. The Baire space
maps onto `X` by a measurable `φ` with `Y ∘ φ` continuous. -/
theorem exists_measurable_surjective_continuous_comp {X Z : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Nonempty X] {Y : X → Z} (hY : Measurable Y) :
    ∃ φ : (ℕ → ℕ) → X, Measurable φ ∧ Function.Surjective φ ∧ Continuous (Y ∘ φ) := by
  have hm : ∀ φ : (ℕ → ℕ) → X, Continuous φ → Measurable φ := fun _ h ↦ h.measurable
  obtain ⟨t', ht', hYt, hpol⟩ := hY.exists_continuous
  obtain ⟨φ, hφ, hφs⟩ := @PolishSpace.exists_nat_nat_continuous_surjective X t' hpol _
  exact ⟨φ, hm φ (continuous_le_rng ht' hφ), hφs, @Continuous.comp _ _ _ _ t' _ _ _ hYt hφ⟩

/-- **Jankov–von Neumann section.** A measurable map `Y` from a nonempty standard Borel space to a
standard Borel space has a right inverse on its range that is measurable from the universally
measurable sets. -/
theorem exists_universallyMeasurable_section {X Z : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty X]
    {Y : X → Z} (hY : Measurable Y) :
    ∃ g : Z → X, Measurable[universalCompletion Z] g ∧ ∀ z ∈ range Y, Y (g z) = z := by
  classical
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Z
  obtain ⟨φ, hφm, hφs, hF⟩ := exists_measurable_surjective_continuous_comp hY
  let F : (ℕ → ℕ) → Z := Y ∘ φ
  change Continuous F at hF
  let A : List ℕ → Set Z := fun l ↦ F '' {x | res x l.length = l}
  have hA : ∀ l, MeasurableSet[universalCompletion Z] (A l) := by
    refine fun l ↦ measurableSet_familyCompletion.2 fun P (_ : IsProbabilityMeasure P) ↦ ?_
    refine ((IsOpen.analyticSet_image ?_ hF).isPavingAnalytic_isClosed.mono
      fun _ ht ↦ IsClosed.measurableSet ht).nullMeasurableSet P
    refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
    refine mem_of_superset ((isOpen_cylinder _ x l.length).mem_nhds (self_mem_cylinder _ _)) ?_
    rw [cylinder_eq_res]
    exact fun y hy ↦ hy.trans hx
  have hAs : ∀ l z, z ∈ A l → ∃ n, z ∈ A (n :: l) := by
    rintro l _ ⟨x, hx, rfl⟩
    refine ⟨x l.length, x, ?_, rfl⟩
    rw [mem_ofPred_eq] at hx ⊢
    rw [List.length_cons, res_succ, hx]
  have hex : ∀ l z, ∃ n, (∃ k, z ∈ A (k :: l)) → z ∈ A (n :: l) := fun l z ↦ by
    by_cases h : ∃ k, z ∈ A (k :: l)
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  let H : List ℕ → Z → ℕ := fun l z ↦ Nat.find (hex l z)
  have hH : ∀ l, Measurable[universalCompletion Z] (H l) := by
    intro l
    refine @measurable_find Z (universalCompletion Z) _ _ (hex l) fun k ↦ ?_
    have h1 : {z | (∃ k, z ∈ A (k :: l)) → z ∈ A (k :: l)} = (⋃ k, A (k :: l))ᶜ ∪ A (k :: l) := by
      ext z
      simp [imp_iff_not_or]
    rw [h1]
    exact (MeasurableSet.iUnion fun k ↦ hA _).compl.union (hA _)
  let p : Z → ℕ → List ℕ := fun z k ↦ Nat.rec [] (fun _ l ↦ H l z :: l) k
  have hps : ∀ z k, p z (k + 1) = H (p z k) z :: p z k := fun _ _ ↦ rfl
  let b : Z → ℕ → ℕ := fun z k ↦ H (p z k) z
  have hpb : ∀ z k, p z k = res (b z) k := by
    intro z k
    induction k with
    | zero => rfl
    | succ k ih => rw [hps, res_succ, ← ih]
  have hpm : ∀ k, Measurable[universalCompletion Z, ⊤] fun z ↦ p z k := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      let := universalCompletion Z
      let : MeasurableSpace (List ℕ) := ⊤
      have h1 : Measurable fun q : List ℕ × Z ↦ H q.1 q.2 :=
        measurable_from_prod_countable_right hH
      have h2 : Measurable fun q : ℕ × List ℕ ↦ q.1 :: q.2 := measurable_of_countable _
      exact h2.comp ((h1.comp (ih.prodMk measurable_id)).prodMk ih)
  have hbm : Measurable[universalCompletion Z] b := by
    let := universalCompletion Z
    let : MeasurableSpace (List ℕ) := ⊤
    have h1 : Measurable fun q : List ℕ × Z ↦ H q.1 q.2 :=
      measurable_from_prod_countable_right hH
    exact Measurable.of_eval fun k ↦ h1.comp ((hpm k).prodMk measurable_id)
  refine ⟨φ ∘ b, hφm.comp hbm, ?_⟩
  rintro z ⟨x₀, hx₀⟩
  have hz : ∀ k, z ∈ A (res (b z) k) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨x, hx⟩ := hφs x₀
      exact ⟨x, rfl, by simp [F, hx, hx₀]⟩
    | succ k ih =>
      have := Nat.find_spec (hex (p z k) z) (by rw [hpb]; exact hAs _ _ ih)
      rw [← hpb, hps]
      exact this
  choose x hx hxz using hz
  have hlim : Tendsto x atTop (𝓝 (b z)) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with k hk
    have h1 := hx k
    rw [mem_ofPred_eq, res_length] at h1
    exact (res_eq_res.1 h1 hk).symm
  have h2 : Tendsto (F ∘ x) atTop (𝓝 (F (b z))) := (hF.tendsto _).comp hlim
  exact tendsto_nhds_unique h2 (by simp [Function.comp_def, hxz])

/-! ### Kernels that are measurable from the universally measurable sets -/

section Kernels

variable {Ω β : Type*} {m' m : MeasurableSpace Ω} {mβ : MeasurableSpace β}

/-- The mass that a universally measurable s-finite kernel gives to the sections of a measurable set
is almost everywhere measurable for every s-finite measure. -/
theorem aemeasurable_kernel_prodMk (P : Measure Ω) [SFinite P]
    (κ : Kernel[universalCompletion Ω] Ω β) [IsSFiniteKernel κ] {S : Set (Ω × β)}
    (hS : MeasurableSet S) : AEMeasurable (fun ω ↦ κ ω (Prod.mk ω ⁻¹' S)) P := by
  have hle : m.prod mβ ≤ (universalCompletion Ω).prod mβ :=
    sup_le_sup_right (MeasurableSpace.comap_mono le_universalCompletion) _
  refine aemeasurable_of_nullMeasurableSet (m' := universalCompletion Ω)
    (fun _ ↦ nullMeasurableSet_of_universalCompletion) ?_
  let := universalCompletion Ω
  exact Kernel.measurable_kernel_prodMk_left (hle _ hS)

/-- An s-finite measure `P` and a universally measurable s-finite kernel `κ` have a composition on
the product σ-algebra, with `R S = ∫ κ ω (S_ω) P(dω)`. Mathlib's `Measure.compProd` needs a kernel
that is measurable from the σ-algebra of `P`. -/
theorem exists_measure_prod_eq_lintegral (P : Measure Ω) [SFinite P]
    (κ : Kernel[universalCompletion Ω] Ω β) [IsSFiniteKernel κ] :
    ∃ R : Measure (Ω × β), ∀ S, MeasurableSet S → R S = ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' S) ∂P :=
  ⟨.ofMeasurable (fun S _ ↦ ∫⁻ ω, κ ω (Prod.mk ω ⁻¹' S) ∂P) (by simp) fun S hS hd ↦ by
    rw [← lintegral_tsum fun i ↦ aemeasurable_kernel_prodMk P κ (hS i)]
    refine lintegral_congr fun ω ↦ ?_
    rw [preimage_iUnion]
    exact measure_iUnion (fun i j hij ↦ (hd hij).preimage _) fun i ↦ measurable_prodMk_left (hS i),
    fun _ hS ↦ Measure.ofMeasurable_apply _ hS⟩

/-- A mixture of two measurable families of measures with measurable weights is measurable. -/
theorem measurable_smul_add_smul {f g : Ω → ℝ≥0∞} {μ ν : Ω → Measure β} (hf : Measurable f)
    (hg : Measurable g) (hμ : Measurable μ) (hν : Measurable ν) :
    Measurable fun ω ↦ f ω • μ ω + g ω • ν ω := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact (hf.mul ((Measure.measurable_coe hs).comp hμ)).add
    (hg.mul ((Measure.measurable_coe hs).comp hν))

end Kernels

end MathFinLib
