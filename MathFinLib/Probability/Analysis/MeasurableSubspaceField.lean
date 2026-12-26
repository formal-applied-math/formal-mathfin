/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

import BrownianMotion.StochasticIntegral.Komlos
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Closed modules of measurable functions with values in `ℝ^ι`

Let `ν` be a finite measure and `ι` a finite type. A set of measurable functions `f : α → ι → ℝ` is
a **closed module** if it contains `0`, the sums of its elements and their products with all
measurable scalar functions, and if it is closed under limits almost everywhere. Such a set is
described pointwise: there is a measurable field `x ↦ p x` of orthogonal projections of `ℝ^ι` such
that `f` belongs to the set exactly if `p x (f x) = f x` for almost all `x`
(`isClosedMeasurableModule_iff_exists_projection`).

For the proof, the square integrable elements form a closed subspace of `L²`. The orthogonal
projection on it commutes with bounded scalar functions, because the subspace is stable under them.
So it is given by the projections of the constant unit vectors.

The second result is the form of the theorems of Mazur and Komlós for functions with a common bound:
convex combinations of the tails converge almost everywhere.

## Main definitions

* `IsClosedMeasurableModule`: closed modules of measurable functions.

## Main results

* `inner_lpSMul_left_eq_right`: multiplication by a bounded function is symmetric on `L²`.
* `isClosedMeasurableModule_iff_exists_projection`: they are the sections of the measurable fields
  of subspaces.
* `exists_convexCombination_ae_tendsto_of_norm_le`: convex combinations of the tails of a bounded
  sequence of functions that converge almost everywhere.
* `exists_convexCombination_ae_tendsto_of_countable_abs_le_one`: common convex combinations for
  countably many bounded sequences.
* `tendsto_sum_mul_of_forall_le`: convex combinations of later terms keep the limit.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], for the use of convex combinations

## Tags

measurable field of subspaces, orthogonal projection, L⁰-module, convex combinations, Mazur's
lemma, Komlós theorem, MSC 46E30, MSC 28B05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology Matrix InnerProductSpace

variable {α ι : Type*} {m : MeasurableSpace α} {ν : Measure α}

/-- Multiplication by a bounded real function is symmetric on `L²`. -/
theorem inner_lpSMul_left_eq_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : Lp ℝ ∞ ν) (F G : Lp E 2 ν) :
    ⟪(φ • F : Lp E 2 ν), G⟫_ℝ = ⟪F, (φ • G : Lp E 2 ν)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) φ F, Lp.coeFn_lpSMul (r := 2) φ G] with x h1 h2
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply', real_inner_smul_left, real_inner_smul_right]

/-- A set `C` of measurable functions with values in `ℝ^ι` is a **closed module** over the
measurable real functions: it contains `0`, sums, products with measurable real functions, and the
measurable limits almost everywhere of its sequences. -/
structure IsClosedMeasurableModule (ν : Measure α) (C : Set (α → ι → ℝ)) : Prop where
  measurable : ∀ f ∈ C, Measurable f
  zero_mem : 0 ∈ C
  add_mem : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C
  smul_mem : ∀ φ : α → ℝ, Measurable φ → ∀ f ∈ C, (fun x ↦ φ x • f x) ∈ C
  mem_of_ae_tendsto : ∀ (fn : ℕ → α → ι → ℝ) (f : α → ι → ℝ), (∀ n, fn n ∈ C) → Measurable f →
    (∀ᵐ x ∂ν, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x))) → f ∈ C

namespace IsClosedMeasurableModule

variable {C : Set (α → ι → ℝ)}

theorem congr_ae (hC : IsClosedMeasurableModule ν C) {f g : α → ι → ℝ} (hf : f ∈ C)
    (hg : Measurable g) (h : f =ᵐ[ν] g) : g ∈ C :=
  hC.mem_of_ae_tendsto (fun _ ↦ f) g (fun _ ↦ hf) hg <| h.mono fun x hx ↦ by
    rw [hx]
    exact tendsto_const_nhds

theorem sum_mem (hC : IsClosedMeasurableModule ν C) {κ : Type*} (s : Finset κ)
    {f : κ → α → ι → ℝ} (hf : ∀ k ∈ s, f k ∈ C) : ∑ k ∈ s, f k ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC.zero_mem
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact hC.add_mem _ (hf k (Finset.mem_insert_self k s)) _
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

variable [Fintype ι]

/-- The square integrable elements of a closed module, as a subspace of `L²`. -/
private def toL2 (hC : IsClosedMeasurableModule ν C) :
    Submodule ℝ (Lp (EuclideanSpace ℝ ι) 2 ν) where
  carrier := {F | ∃ f ∈ C, ∀ᵐ x ∂ν, F x = WithLp.toLp 2 (f x)}
  zero_mem' := ⟨0, hC.zero_mem, (Lp.coeFn_zero _ _ _).mono fun x hx ↦ by rw [hx]; rfl⟩
  add_mem' := by
    rintro F G ⟨f, hf, hF⟩ ⟨g, hg, hG⟩
    refine ⟨f + g, hC.add_mem f hf g hg, ?_⟩
    filter_upwards [hF, hG, Lp.coeFn_add F G] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
    rfl
  smul_mem' := by
    rintro a F ⟨f, hf, hF⟩
    refine ⟨fun x ↦ a • f x, hC.smul_mem (fun _ ↦ a) measurable_const f hf, ?_⟩
    filter_upwards [hF, Lp.coeFn_smul a F] with x h1 h2
    rw [h2, Pi.smul_apply, h1]
    rfl

private theorem mem_toL2 (hC : IsClosedMeasurableModule ν C) {F : Lp (EuclideanSpace ℝ ι) 2 ν} :
    F ∈ hC.toL2 ↔ (fun x ↦ WithLp.ofLp (F x)) ∈ C := by
  have hm : Measurable fun x ↦ WithLp.ofLp (F x) :=
    (WithLp.measurable_ofLp 2 (ι → ℝ)).comp (Lp.stronglyMeasurable F).measurable
  refine ⟨fun ⟨f, hf, hF⟩ ↦ hC.congr_ae hf hm (hF.mono fun x hx ↦ ?_), fun h ↦
    ⟨_, h, .of_forall fun x ↦ rfl⟩⟩
  beta_reduce
  rw [hx]

private theorem isClosed_toL2 (hC : IsClosedMeasurableModule ν C) :
    IsClosed (hC.toL2 : Set (Lp (EuclideanSpace ℝ ι) 2 ν)) := by
  refine IsSeqClosed.isClosed fun Fn F hFn hF ↦ ?_
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  refine hC.mem_toL2.2 (hC.mem_of_ae_tendsto (fun n x ↦ WithLp.ofLp (Fn (ns n) x)) _
    (fun n ↦ hC.mem_toL2.1 (hFn (ns n)))
    ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp (Lp.stronglyMeasurable F).measurable)
    (hns.mono fun x hx ↦ ?_))
  exact ((PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ).tendsto _).comp hx

private theorem smul_mem_toL2 (hC : IsClosedMeasurableModule ν C) (φ : Lp ℝ ∞ ν)
    {F : Lp (EuclideanSpace ℝ ι) 2 ν} (hF : F ∈ hC.toL2) :
    (φ • F : Lp (EuclideanSpace ℝ ι) 2 ν) ∈ hC.toL2 := by
  refine ⟨_, hC.smul_mem φ (Lp.stronglyMeasurable φ).measurable _ (hC.mem_toL2.1 hF), ?_⟩
  filter_upwards [Lp.coeFn_lpSMul (r := 2) φ F] with x hx
  rw [hx]
  rfl

private theorem hasOrthogonalProjection (hC : IsClosedMeasurableModule ν C) :
    hC.toL2.HasOrthogonalProjection :=
  have : CompleteSpace hC.toL2 := hC.isClosed_toL2.completeSpace_coe
  inferInstance

/-- The projection on a closed module commutes with bounded functions. -/
private theorem starProjection_lpSMul (hC : IsClosedMeasurableModule ν C)
    [hC.toL2.HasOrthogonalProjection] (φ : Lp ℝ ∞ ν) (F : Lp (EuclideanSpace ℝ ι) 2 ν) :
    hC.toL2.starProjection (φ • F : Lp (EuclideanSpace ℝ ι) 2 ν)
      = φ • hC.toL2.starProjection F := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hC.smul_mem_toL2 φ (Submodule.starProjection_apply_mem _ F)) fun w hw ↦ ?_
  rw [inner_sub_left, inner_lpSMul_left_eq_right, inner_lpSMul_left_eq_right, ← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero F _ (hC.smul_mem_toL2 φ hw)

/-- The field of matrices of the projection on a closed module. -/
private theorem exists_matrix [IsFiniteMeasure ν] (hC : IsClosedMeasurableModule ν C) :
    ∃ p : α → Matrix ι ι ℝ, Measurable p ∧ (∀ᵐ x ∂ν, (p x).IsSymm) ∧
      (∀ f, Measurable f → (fun x ↦ p x *ᵥ f x) ∈ C) ∧ ∀ f ∈ C, ∀ᵐ x ∂ν, p x *ᵥ f x = f x := by
  classical
  have := hC.hasOrthogonalProjection
  let e (i : ι) : Lp (EuclideanSpace ℝ ι) 2 ν := Lp.const 2 ν (EuclideanSpace.single i (1 : ℝ))
  let P (i : ι) : Lp (EuclideanSpace ℝ ι) 2 ν := hC.toL2.starProjection (e i)
  let p (x : α) : Matrix ι ι ℝ := Matrix.of fun j i ↦ (P i x) j
  have hPC (i : ι) : (fun x ↦ WithLp.ofLp (P i x)) ∈ C :=
    hC.mem_toL2.1 (Submodule.starProjection_apply_mem _ _)
  have hPm (i j : ι) : Measurable fun x ↦ (P i x) j :=
    (measurable_pi_apply j).comp (hC.measurable _ (hPC i))
  have hp (x : α) (v : ι → ℝ) : p x *ᵥ v = ∑ i, v i • WithLp.ofLp (P i x) := by
    ext j
    simp [p, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨p, .of_eval_matrix _ fun j i ↦ hPm i j, ?_, ?_, ?_⟩
  · have hint (i j : ι) : Integrable (fun x ↦ (P i x) j) ν :=
      (memLp_piLp_iff.1 (Lp.memLp (P i)) j).integrable one_le_two
    have key (i j : ι) : (fun x ↦ (P i x) j) =ᵐ[ν] fun x ↦ (P j x) i := by
      refine (hint i j).ae_eq_of_forall_setIntegral_eq _ _ (hint j i) fun s hs hνs ↦ ?_
      have h1 (i j : ι) : ∫ x in s, (P i x) j ∂ν
          = ⟪((indicatorConstLp ∞ hs hνs.ne (1 : ℝ)) • e j : Lp (EuclideanSpace ℝ ι) 2 ν),
            P i⟫_ℝ := by
        have h2 : ((indicatorConstLp ∞ hs hνs.ne (1 : ℝ)) • e j : Lp (EuclideanSpace ℝ ι) 2 ν)
            = indicatorConstLp 2 hs hνs.ne (EuclideanSpace.single j (1 : ℝ)) := by
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_lpSMul (r := 2) (indicatorConstLp ∞ hs hνs.ne (1 : ℝ)) (e j),
            indicatorConstLp_coeFn (p := ∞) (hs := hs) (hμs := hνs.ne) (c := (1 : ℝ)),
            indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hνs.ne)
              (c := EuclideanSpace.single j (1 : ℝ)),
            Lp.coeFn_const 2 ν (EuclideanSpace.single j (1 : ℝ))] with x h3 h4 h5 h6
          rw [h3, h5, Pi.smul_apply', h4, h6]
          by_cases hx : x ∈ s <;> simp [hx]
        rw [h2, L2.inner_indicatorConstLp_eq_setIntegral_inner]
        refine setIntegral_congr_fun hs fun x _ ↦ ?_
        simp [EuclideanSpace.inner_single_left]
      rw [h1 i j, h1 j i, ← Submodule.inner_starProjection_left_eq_right,
        hC.starProjection_lpSMul, inner_lpSMul_left_eq_right, real_inner_comm]
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ key i j] with x hx
    exact Matrix.IsSymm.ext fun i j ↦ hx i j
  · intro f hf
    have h1 := hC.sum_mem Finset.univ (f := fun i x ↦ f x i • WithLp.ofLp (P i x)) fun i _ ↦
      hC.smul_mem (fun x ↦ f x i) ((measurable_pi_apply i).comp hf) _ (hPC i)
    convert h1 using 1
    ext x : 1
    rw [hp, Finset.sum_apply]
  · -- first for bounded functions
    have key (f : α → ι → ℝ) (hf : f ∈ C) (c : ℝ) (hc : ∀ x, ‖f x‖ ≤ c) :
        ∀ᵐ x ∂ν, p x *ᵥ f x = f x := by
      have hφ (i : ι) : MemLp (fun x ↦ f x i) ∞ ν :=
        memLp_top_of_bound ((measurable_pi_apply i).comp (hC.measurable f hf)).aestronglyMeasurable
          c (.of_forall fun x ↦ (norm_le_pi_norm (f x) i).trans (hc x))
      let F : Lp (EuclideanSpace ℝ ι) 2 ν := ∑ i, (hφ i).toLp • e i
      have hF : ∀ᵐ x ∂ν, F x = WithLp.toLp 2 (f x) := by
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ (hφ i).toLp • e i,
          ae_all_iff.2 fun i ↦ Lp.coeFn_lpSMul (r := 2) (hφ i).toLp (e i),
          ae_all_iff.2 fun i ↦ (hφ i).coeFn_toLp,
          ae_all_iff.2 fun i : ι ↦ Lp.coeFn_const 2 ν (EuclideanSpace.single i (1 : ℝ))]
          with x h1 h2 h3 h4
        have h5 (i : ι) : ((hφ i).toLp • e i : Lp (EuclideanSpace ℝ ι) 2 ν) x
            = f x i • EuclideanSpace.single i (1 : ℝ) := by
          rw [h2 i, Pi.smul_apply', h3 i, h4 i, Function.const_apply]
        rw [h1]
        ext j
        simp [h5, Finset.sum_apply, Pi.single_apply]
      have hπ : F = ∑ i, (hφ i).toLp • P i := by
        rw [← Submodule.starProjection_eq_self_iff.2 (show F ∈ hC.toL2 from ⟨f, hf, hF⟩), map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hC.starProjection_lpSMul _ _
      filter_upwards [hF, Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ (hφ i).toLp • P i,
        ae_all_iff.2 fun i ↦ Lp.coeFn_lpSMul (r := 2) (hφ i).toLp (P i),
        ae_all_iff.2 fun i ↦ (hφ i).coeFn_toLp] with x h1 h2 h3 h4
      rw [hπ, h2] at h1
      rw [hp]
      refine Eq.trans ?_ (congrArg WithLp.ofLp h1)
      rw [WithLp.ofLp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h3, Pi.smul_apply', h4]
      rfl
    intro f hf
    have hm (n : ℕ) : MeasurableSet {x | ‖f x‖ ≤ n} :=
      measurableSet_le (hC.measurable f hf).norm measurable_const
    have h1 (n : ℕ) := key _ (hC.smul_mem ({x | ‖f x‖ ≤ n}.indicator 1)
      (measurable_one.indicator (hm n)) f hf) n fun x ↦ by
        by_cases hx : x ∈ {x | ‖f x‖ ≤ n}
        · rw [indicator_of_mem hx, Pi.one_apply, one_smul]
          exact hx
        · rw [indicator_of_notMem hx, zero_smul, norm_zero]
          exact n.cast_nonneg
    filter_upwards [ae_all_iff.2 h1] with x hx
    obtain ⟨n, hn⟩ := exists_nat_ge ‖f x‖
    have h2 := hx n
    rwa [indicator_of_mem (show x ∈ {x | ‖f x‖ ≤ n} from hn), Pi.one_apply, one_smul] at h2

end IsClosedMeasurableModule

/-- **Closed modules of measurable functions are described pointwise.** For a finite measure `ν` and
a finite type `ι`, a set of functions with values in `ℝ^ι` is a closed module over the measurable
real functions exactly if there is a measurable field `x ↦ p x` of orthogonal projections of `ℝ^ι`
such that the set consists of the measurable `f` with `p x (f x) = f x` for almost all `x`. -/
theorem isClosedMeasurableModule_iff_exists_projection [Fintype ι] [IsFiniteMeasure ν]
    {C : Set (α → ι → ℝ)} : IsClosedMeasurableModule ν C ↔ ∃ p : α → Matrix ι ι ℝ,
      Measurable p ∧ (∀ x, (p x).IsSymm ∧ IsIdempotentElem (p x)) ∧
        C = {f | Measurable f ∧ ∀ᵐ x ∂ν, p x *ᵥ f x = f x} := by
  classical
  refine ⟨fun hC ↦ ?_, ?_⟩
  · obtain ⟨p, hpm, hps, hpC, hCp⟩ := hC.exists_matrix
    have hid : ∀ᵐ x ∂ν, IsIdempotentElem (p x) := by
      filter_upwards [ae_all_iff.2 fun i ↦ hCp _ (hpC (fun _ ↦ Pi.single i 1) measurable_const)]
        with x hx
      refine Matrix.ext_of_mulVec_single fun i ↦ ?_
      rw [← Matrix.mulVec_mulVec]
      exact hx i
    -- outside of a null set the matrices are orthogonal projections
    obtain ⟨t, ht, htm, hνt⟩ := exists_measurable_superset_of_null (ae_iff.1 (hps.and hid))
    have hpt : ∀ᵐ x ∂ν, tᶜ.indicator p x = p x := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνt] with x hx
      exact indicator_of_mem (mem_compl hx) p
    refine ⟨tᶜ.indicator p, hpm.indicator htm.compl, fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ t
      · rw [indicator_of_notMem (notMem_compl_iff.2 hx)]
        exact ⟨Matrix.isSymm_zero, .zero⟩
      · rw [indicator_of_mem (mem_compl hx)]
        exact not_not.1 fun h ↦ hx (ht h)
    · ext f
      refine ⟨fun hf ↦ ⟨hC.measurable f hf, ?_⟩, fun ⟨hfm, hf⟩ ↦ hC.congr_ae (hpC f hfm) hfm ?_⟩
      · filter_upwards [hpt, hCp f hf] with x h1 h2
        rw [h1, h2]
      · filter_upwards [hpt, hf] with x h1 h2
        rwa [h1] at h2
  · rintro ⟨p, hpm, -, rfl⟩
    refine ⟨fun f hf ↦ hf.1, ⟨measurable_const, .of_forall fun x ↦ Matrix.mulVec_zero _⟩,
      fun f hf g hg ↦ ⟨hf.1.add hg.1, ?_⟩, fun φ hφ f hf ↦ ⟨hφ.smul hf.1, ?_⟩,
      fun fn f hfn hf hlim ↦ ⟨hf, ?_⟩⟩
    · filter_upwards [hf.2, hg.2] with x h1 h2
      rw [Pi.add_apply, Matrix.mulVec_add, h1, h2]
    · filter_upwards [hf.2] with x h1
      rw [Matrix.mulVec_smul, h1]
    · filter_upwards [hlim, ae_all_iff.2 fun n ↦ (hfn n).2] with x h1 h2
      have h3 : Continuous (p x *ᵥ ·) := continuous_const.matrix_mulVec continuous_id
      exact tendsto_nhds_unique (((h3.tendsto (f x)).comp h1).congr h2) h1

/-- **Convex combinations of the tails of a bounded sequence converge.** Let `f n` be functions with
values in a Hilbert space and with a common bound, on a finite measure space. Then there are convex
combinations of finitely many of `f n, f (n + 1), …` that converge almost everywhere. -/
theorem exists_convexCombination_ae_tendsto_of_norm_le [IsFiniteMeasure ν] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℕ → α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) ν) {c : ℝ} (hc : ∀ n, ∀ᵐ x ∂ν, ‖f n x‖ ≤ c) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (g : α → E), (∀ n, ∀ k ∈ s n, n ≤ k ∧ 0 ≤ w n k) ∧
      (∀ n, ∑ k ∈ s n, w n k = 1) ∧ StronglyMeasurable g ∧
      ∀ᵐ x ∂ν, Tendsto (fun n ↦ ∑ k ∈ s n, w n k • f k x) atTop (𝓝 (g x)) := by
  have hf2 (n : ℕ) : MemLp (f n) 2 ν := .of_bound (hf n) c (hc n)
  have hbd : ∃ M : ℝ, ∀ n, ‖(hf2 n).toLp‖ ≤ M :=
    ⟨_, fun n ↦ Lp.norm_le_of_ae_bound (abs_nonneg c) (by
      filter_upwards [(hf2 n).coeFn_toLp, hc n] with x h1 h2
      rw [h1]
      exact h2.trans (le_abs_self c))⟩
  obtain ⟨F, hF, G, hG⟩ := komlos_norm hbd
  choose W hW hW0 using fun n ↦ exists_stdSimplex_of_mem_convexTail_reindexed
    (x := fun n ↦ (hf2 n).toLp) (g := F) hF n
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  refine ⟨fun n ↦ (W (ns n)).weights.support, fun n ↦ (W (ns n)).weights, G,
    fun n k hk ↦ ⟨?_, (W (ns n)).nonneg k⟩, fun n ↦ (W (ns n)).total, Lp.stronglyMeasurable G, ?_⟩
  · refine (hns.id_le n).trans (not_lt.1 fun h ↦ ?_)
    exact Finsupp.mem_support_iff.1 hk (hW0 _ k h)
  · filter_upwards [hlim, ae_all_iff.2 fun n ↦ (hf2 n).coeFn_toLp, ae_all_iff.2 fun n ↦
      Lp.coeFn_fun_finsetSum (W (ns n)).weights.support fun k ↦ (W (ns n)).weights k • (hf2 k).toLp,
      ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦
        Lp.coeFn_smul ((W (ns n)).weights k) (hf2 k).toLp] with x h1 h2 h3 h4
    refine h1.congr fun n ↦ ?_
    rw [hW, Finsupp.sum, h3]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h4, Pi.smul_apply, h2]

/-- Convex weights on ever later indices keep the limit of a sequence. -/
theorem tendsto_sum_mul_of_forall_le {u : ℕ → ℝ} {l : ℝ} (hu : Tendsto u atTop (𝓝 l))
    {s : ℕ → Finset ℕ} {a : ℕ → ℕ → ℝ} (hs : ∀ n, ∀ k ∈ s n, n ≤ k ∧ 0 ≤ a n k)
    (ha : ∀ n, ∑ k ∈ s n, a n k = 1) :
    Tendsto (fun n ↦ ∑ k ∈ s n, a n k * u k) atTop (𝓝 l) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu ε hε
  exact ⟨N, fun n hn ↦ (convex_ball l ε).sum_mem (fun k hk ↦ (hs n k hk).2) (ha n)
    fun k hk ↦ hN k (hn.trans (hs n k hk).1)⟩

/-- Countably many sequences of functions with values in `[-1, 1]` have common convex combinations
of later terms that converge almost everywhere. -/
theorem exists_convexCombination_ae_tendsto_of_countable_abs_le_one {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → ℕ → X → ℝ}
    (hf : ∀ j k, Measurable (f j k)) (hf1 : ∀ j k x, |f j k x| ≤ 1) :
    ∃ (s : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ), (∀ n, ∀ k ∈ s n, n ≤ k ∧ 0 ≤ a n k) ∧
      (∀ n, ∑ k ∈ s n, a n k = 1) ∧
      ∀ᵐ x ∂μ, ∀ j, ∃ l, Tendsto (fun n ↦ ∑ k ∈ s n, a n k * f j k x) atTop (𝓝 l) := by
  set c : ℕ → ℕ → X → ℝ := fun k j x ↦ (1 / 2) ^ j * f j k x
  have hc (k j x) : ‖c k j x‖ ≤ (1 / 2) ^ j := by
    have h : (0 : ℝ) ≤ (1 / 2) ^ j := pow_nonneg (by norm_num) j
    simpa [c, abs_mul] using mul_le_of_le_one_right h (hf1 j k x)
  have hsq : Summable fun j : ℕ ↦ ((1 / 2 : ℝ) ^ j) ^ (2 : ℝ≥0∞).toReal := by
    refine (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).congr
      fun j ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hmem (k x) : Memℓp (fun j ↦ c k j x) 2 :=
    memℓp_gen (hsq.of_nonneg_of_le (fun _ ↦ by positivity)
      fun j ↦ Real.rpow_le_rpow (norm_nonneg _) (hc k j x) ENNReal.toReal_nonneg)
  set F : ℕ → X → lp (fun _ : ℕ ↦ ℝ) 2 := fun k x ↦ ⟨_, hmem k x⟩
  have hF (k) : StronglyMeasurable (F k) := by
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun N x ↦ ∑ j ∈ Finset.range N, lp.single 2 j (c k j x)) (fun N ↦ ?_)
      (tendsto_pi_nhds.2 fun x ↦ (lp.hasSum_single (by simp) (F k x)).tendsto_sum_nat)
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (lp.isometry_single j).continuous.comp_stronglyMeasurable
        ((hf j k).const_mul _).stronglyMeasurable
  set e : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun j ↦ (1 / 2) ^ j, memℓp_gen (hsq.congr fun j ↦ by
    rw [Real.norm_of_nonneg (by positivity)])⟩
  have hFe (k x) : ‖F k x‖ ≤ ‖e‖ :=
    lp.norm_mono two_ne_zero fun j ↦
      (hc k j x).trans_eq (Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ j)).symm
  obtain ⟨s, a, g, hs, ha, -, hlim⟩ := exists_convexCombination_ae_tendsto_of_norm_le
    (ν := μ) (f := F) (c := ‖e‖) (fun k ↦ (hF k).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ (hFe k))
  refine ⟨s, a, hs, ha, ?_⟩
  filter_upwards [hlim] with x hx j
  refine ⟨2 ^ j * g x j, ?_⟩
  have h := ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j).continuous.tendsto _).comp hx
  refine (h.const_mul (2 ^ j)).congr fun n ↦ ?_
  simp only [Function.comp_apply, map_sum, map_smul, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change 2 ^ j * (a n k * ((1 / 2) ^ j * f j k x)) = a n k * f j k x
  rw [one_div, inv_pow]
  field_simp

end MathFinLib
