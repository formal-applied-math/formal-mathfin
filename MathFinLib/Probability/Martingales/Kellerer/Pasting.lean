/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Kellerer.Forecast
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Condexp

/-!
# Pasting two laws at a date

`paste r P Q` follows the law `P` up to the date `r` and the law `Q` after it, the two parts being
conditionally independent given the value at `r`. It exists as soon as `P` and `Q` have the same
marginal at `r`, and it is unique.

Everything rests on one product formula. If `U` depends on the dates up to `r` and `V` on the
dates from `r` on, both bounded, then the pasting gives `U * V` the expectation under `P` of
`U * k(ω r)`, where `k(ω r)` is the conditional expectation of `V` given `ω r` under `Q`; the same
holds with the two sides exchanged. For existence, the paths `T → E` need not form a standard
Borel space, so the disintegration is done on finitely many dates: the finite-dimensional laws of
the pasting are consistent and extend by Kolmogorov's theorem.

## Main definitions

* `ProcessLaw.IsPasting r P Q R`: `R` pastes `P` before `r` to `Q` after `r`.
* `ProcessLaw.paste r P Q`: the pasting, when there is one.

## Main results

* `ProcessLaw.isPasting_paste`, `ProcessLaw.IsPasting.unique`: existence and uniqueness.
* `ProcessLaw.IsPasting.integral_mul_eq_past`, `ProcessLaw.IsPasting.integral_mul_eq_future`: the
  product formula and its mirror image.
* `ProcessLaw.IsPasting.forecast_Iic`: after `r`, the past before `r` drops out of the forecast.
* `ProcessLaw.exists_price`: before `r`, forecasting a future payoff is forecasting its price
  at `r`.
* `ProcessLaw.continuousOn_paste_right`, `ProcessLaw.continuousOn_paste_left`: with the marginals
  fixed, pasting is continuous in each of the two laws.

## References

* [Z. Liu, *A multidimensional Kellerer theorem for the raw natural filtration*][Liu2026Kellerer]

## Tags

pasting of laws, conditional independence, Kolmogorov extension, disintegration, Markov property,
MSC 60G05, MSC 60J25
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ENNReal unitInterval

namespace MathFinLib

namespace ProcessLaw

section Defs

variable {T E : Type*} [LinearOrder T] [MeasurableSpace E]

/-- `R` pastes `P` before `r` to `Q` after `r`: it agrees with `P` on the past, with `Q` on the
future, and given the value at `r` the past does not help to predict the future. -/
structure IsPasting (r : T) (P Q R : ProcessLaw T E) : Prop where
  /-- The past has the law `P`. -/
  past : ∀ A, MeasurableSet[coordSigma E (Iic r)] A → R.toMeasure A = P.toMeasure A
  /-- The future has the law `Q`. -/
  future : ∀ A, MeasurableSet[coordSigma E (Ici r)] A → R.toMeasure A = Q.toMeasure A
  /-- The value at `r` predicts the future as well as the whole past. -/
  condExp_eq : ∀ V : (T → E) → ℝ, Measurable[coordSigma E (Ici r)] V → (∃ C, ∀ ω, |V ω| ≤ C) →
    (R.toMeasure)[V | coordSigma E (Iic r)] =ᵐ[R.toMeasure]
      (R.toMeasure)[V | coordSigma E {r}]

open Classical in
/-- The pasting of `P` and `Q` at `r`, or `P` if there is none. -/
noncomputable def paste (r : T) (P Q : ProcessLaw T E) : ProcessLaw T E :=
  if h : ∃ R, IsPasting r P Q R then h.choose else P

end Defs

section Boxes

variable {T E : Type*} [MeasurableSpace E]

/-- Two finite measures that agree on the boxes with finitely many sides, all at dates in `S`,
agree on the σ-algebra of `S`. -/
private lemma measure_eq_of_boxes {S : Set T} {μ ν : Measure (T → E)} [IsFiniteMeasure μ]
    (h : ∀ s : T → Set E, (∀ t, MeasurableSet (s t)) → {t | s t ≠ univ}.Finite →
      (∀ t ∉ S, s t = univ) → μ (univ.pi s) = ν (univ.pi s))
    {A : Set (T → E)} (hA : MeasurableSet[coordSigma E S] A) : μ A = ν A := by
  classical
  obtain ⟨B, hB, rfl⟩ := hA
  have hm : Measurable (S.domRestrict : (T → E) → S → E) := Set.measurable_restrict S
  rw [← Measure.map_apply hm hB, ← Measure.map_apply hm hB]
  congr 1
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp))
    ?_ ?_
  · rintro _ ⟨F, s, hs, rfl⟩
    have hs' : ∀ t, MeasurableSet (s t) := fun t ↦ hs t trivial
    rw [Measure.map_apply hm (.pi F.countable_toSet fun t _ ↦ hs' t),
      Measure.map_apply hm (.pi F.countable_toSet fun t _ ↦ hs' t)]
    have key : S.domRestrict ⁻¹' ((F : Set S).pi s) =
        univ.pi fun t ↦ if ht : ∃ h : t ∈ S, (⟨t, h⟩ : S) ∈ F then s ⟨t, ht.1⟩ else univ := by
      ext ω
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Set.domRestrict_apply, Subtype.forall,
        mem_univ, true_imp_iff]
      refine forall_congr' fun t ↦ ⟨fun H ↦ ?_, fun H ht hF ↦ ?_⟩
      · split_ifs with ht
        · exact H ht.1 ht.2
        · trivial
      · rwa [dite_eq_left ⟨ht, hF⟩] at H
    rw [key]
    refine h _ (fun t ↦ ?_) ((F.image Subtype.val).finite_toSet.subset fun t ht ↦ ?_)
      fun t ht ↦ dite_eq_right fun H ↦ ht H.1
    · split_ifs
      exacts [hs' _, .univ]
    · by_contra hF
      refine ht (dite_eq_right fun H ↦ hF ?_)
      simpa using ⟨H.1, H.2⟩
  · rw [Measure.map_apply hm .univ, Measure.map_apply hm .univ]
    simpa using h (fun _ ↦ univ) (fun _ ↦ .univ) (by simp) fun _ _ ↦ rfl

/-- A box with finitely many sides, all at dates in `S`, belongs to the σ-algebra of `S`. -/
private lemma measurableSet_box {S D : Set T} {s : T → Set E} (hs : ∀ t, MeasurableSet (s t))
    (hf : {t | s t ≠ univ}.Finite) (h : ∀ t ∈ D, t ∉ S → s t = univ) :
    MeasurableSet[coordSigma E S] (D.pi s) := by
  have : D.pi s = ⋂ t ∈ {t | s t ≠ univ} ∩ D, (fun ω : T → E ↦ ω t) ⁻¹' s t := by
    ext ω
    simp only [Set.mem_pi, mem_iInter, mem_preimage]
    refine forall_congr' fun t ↦ ⟨fun h ht ↦ h ht.2, fun h hD ↦ ?_⟩
    by_cases ht : s t = univ
    · simp [ht]
    · exact h ⟨ht, hD⟩
  rw [this]
  exact .biInter (hf.inter_of_left _).countable fun t ht ↦
    measurable_eval_coordSigma (not_not.1 fun hS ↦ ht.1 (h t ht.2 hS)) (hs t)

/-- A box is the intersection of a past box and a future box. -/
private lemma exists_split_box [LinearOrder T] {S : Set T} (r : T) {s : T → Set E}
    (hs : ∀ t, MeasurableSet (s t)) (hf : {t | s t ≠ univ}.Finite) (h : ∀ t ∉ S, s t = univ) :
    ∃ A B, MeasurableSet[coordSigma E (S ∩ Iic r)] A ∧ MeasurableSet[coordSigma E (S ∩ Ici r)] B ∧
      univ.pi s = A ∩ B :=
  ⟨(Iic r).pi s, (Ici r).pi s, measurableSet_box hs hf fun t ht hS ↦ h t fun h ↦ hS ⟨h, ht⟩,
    measurableSet_box hs hf fun t ht hS ↦ h t fun h ↦ hS ⟨h, ht⟩, by
      rw [← union_pi, Iic_union_Ici]⟩

end Boxes

section Existence

open ProbabilityTheory

variable {T E : Type*} [MeasurableSpace E]

variable [LinearOrder T]

/-- Take the coordinates up to `r` from the first path, the others from the second. -/
private def splice (r : T) (F : Finset T) (p : (F → E) × (F → E)) : F → E :=
  fun t ↦ if (t : T) ≤ r then p.1 t else p.2 t

private lemma measurable_splice (r : T) (F : Finset T) :
    Measurable (splice (E := E) r F) := by
  refine Measurable.of_eval fun t ↦ ?_
  unfold splice
  split_ifs <;> fun_prop

variable [StandardBorelSpace E] [Nonempty E]

/-- The finite-dimensional laws of the pasting: draw the value at `r`, then the past from `P` and
the future from `Q`, independently. -/
private noncomputable def fdPaste (r : T) (P Q : Measure (T → E)) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (F : Finset T) : Measure (F → E) :=
  ((P.map fun ω ↦ ω r).bind (condDistrib F.restrict (fun ω ↦ ω r) P ×ₖ
    condDistrib F.restrict (fun ω ↦ ω r) Q)).map (splice r F)

variable {r : T} {P Q : Measure (T → E)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private instance (F : Finset T) : IsProbabilityMeasure (fdPaste r P Q F) := by
  unfold fdPaste
  infer_instance

private lemma isProjectiveMeasureFamily_fdPaste
    (h : P.map (fun ω ↦ ω r) = Q.map fun ω ↦ ω r) :
    IsProjectiveMeasureFamily (α := fun _ : T ↦ E) (fdPaste r P Q) := by
  intro F G hGF
  let g : (F → E) → G → E := Finset.restrict₂ (π := fun _ ↦ E) hGF
  have hr : Measurable fun ω : T → E ↦ ω r := measurable_pi_apply r
  have hg : Measurable g := Finset.measurable_restrict₂ hGF
  have hP := condDistrib_comp (μ := P) hr.aemeasurable
    (Y := (F.restrict : (T → E) → F → E)) (by fun_prop) hg
  have hQ := condDistrib_comp (μ := Q) hr.aemeasurable
    (Y := (F.restrict : (T → E) → F → E)) (by fun_prop) hg
  rw [← h] at hQ
  have hc : g ∘ splice r F = splice r G ∘ Prod.map g g := rfl
  change fdPaste r P Q G = (fdPaste r P Q F).map g
  rw [fdPaste, fdPaste, Measure.map_map hg (measurable_splice r F), hc,
    ← Measure.map_map (measurable_splice r G) (hg.prodMap hg), Measure.map_comp _ _ (hg.prodMap hg),
    ← Kernel.map_prod_map _ _ hg hg]
  congr 1
  refine Measure.bind_congr_right ?_
  filter_upwards [hP, hQ] with x hx hx'
  rw [Kernel.prod_apply, Kernel.prod_apply, ← hx, ← hx']
  rfl

/-- The finite-dimensional law of the pasting on a box. -/
private lemma fdPaste_box (r : T) (F : Finset T) {s s' : T → Set E}
    (hs : ∀ t, MeasurableSet (s t)) (hs' : ∀ t, MeasurableSet (s' t))
    (h : ∀ t, r < t → s t = univ) (h' : ∀ t ≤ r, s' t = univ) :
    fdPaste r P Q F (univ.pi fun t : F ↦ s t ∩ s' t) =
      ∫⁻ x, condDistrib F.restrict (fun ω ↦ ω r) P x (univ.pi fun t : F ↦ s t) *
        condDistrib F.restrict (fun ω ↦ ω r) Q x (univ.pi fun t : F ↦ s' t)
          ∂(P.map fun ω ↦ ω r) := by
  have hb : splice r F ⁻¹' (univ.pi fun t : F ↦ s t ∩ s' t) =
      (univ.pi fun t : F ↦ s t) ×ˢ (univ.pi fun t : F ↦ s' t) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, mem_prod, ← forall_and]
    refine forall_congr' fun t ↦ ?_
    by_cases ht : (t : T) ≤ r
    · simp [splice, ht, h' t ht]
    · simp [splice, ht, h t (not_le.1 ht)]
  have hm : MeasurableSet (univ.pi fun t : F ↦ s t) := .univ_pi fun t ↦ hs t
  have hm' : MeasurableSet (univ.pi fun t : F ↦ s' t) := .univ_pi fun t ↦ hs' t
  rw [fdPaste, Measure.map_apply (measurable_splice r F) (.univ_pi fun t ↦ (hs t).inter (hs' t)),
    hb, Measure.bind_apply (hm.prod hm') (Kernel.aemeasurable _)]
  simp only [Kernel.prod_apply_prod]

/-- The projective limit of the finite-dimensional pastings has the right mass on an intersection
of a past box and a future box. -/
private lemma projectiveLimit_box {R : Measure (T → E)}
    (hR : IsProjectiveLimit (α := fun _ : T ↦ E) R (fdPaste r P Q))
    (hPQ : P.map (fun ω ↦ ω r) = Q.map fun ω ↦ ω r)
    {s s' : T → Set E} (hs : ∀ t, MeasurableSet (s t)) (hs' : ∀ t, MeasurableSet (s' t))
    (hsf : {t | s t ≠ univ}.Finite) (hsf' : {t | s' t ≠ univ}.Finite)
    (h : ∀ t ∉ Iic r, s t = univ) (h' : ∀ t ∉ Ici r, s' t = univ) {a : E → ℝ≥0∞}
    (ha : Measurable a) (haA : ∀ f : E → ℝ≥0∞, Measurable f →
      ∫⁻ ω in univ.pi s, f (ω r) ∂P = ∫⁻ x, a x * f x ∂(P.map fun ω ↦ ω r)) :
    R (univ.pi s ∩ univ.pi s') = ∫⁻ ω in univ.pi s', a (ω r) ∂Q := by
  classical
  let F : Finset T := hsf.toFinset ∪ hsf'.toFinset
  have hF : ∀ t ∉ F, s t = univ ∧ s' t = univ := fun t ht ↦ by simpa [F, not_or] using ht
  have hFs : ∀ s : T → Set E, (∀ t ∉ F, s t = univ) →
      F.restrict ⁻¹' (univ.pi fun t : F ↦ s t) = univ.pi s := fun s h ↦ by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, Finset.restrict, Subtype.forall]
    exact forall_congr' fun t ↦ by by_cases ht : t ∈ F <;> simp [ht, h t]
  -- the constraint at `r` moves from the future box to the past box
  let s₁ : T → Set E := fun t ↦ (if t ∈ ({r} : Set T) then s' t else univ) ∩ s t
  let s₂ : T → Set E := fun t ↦ if t ∈ ({r}ᶜ : Set T) then s' t else univ
  have hm₁ : ∀ t, MeasurableSet (s₁ t) := fun t ↦ (by split_ifs; exacts [hs' t, .univ] :
    MeasurableSet (if t ∈ ({r} : Set T) then s' t else univ)).inter (hs t)
  have hm₂ : ∀ t, MeasurableSet (s₂ t) := fun t ↦ by
    dsimp only [s₂]; split_ifs; exacts [hs' t, .univ]
  have hr : Measurable fun ω : T → E ↦ ω r := measurable_pi_apply r
  have hrC : MeasurableSet ((fun ω : T → E ↦ ω r) ⁻¹' s' r) := hr (hs' r)
  have e₁ : univ.pi s₁ = (fun ω : T → E ↦ ω r) ⁻¹' s' r ∩ univ.pi s := by
    rw [Set.pi_inter_distrib, univ_pi_ite, singleton_pi]
  have e₂ : univ.pi s' = (fun ω : T → E ↦ ω r) ⁻¹' s' r ∩ univ.pi s₂ := by
    rw [univ_pi_ite, ← union_compl_self {r}, union_pi, singleton_pi]
  have e₀ : univ.pi s ∩ univ.pi s' = univ.pi fun t ↦ s₁ t ∩ s₂ t := by
    rw [Set.pi_inter_distrib, e₁, e₂, inter_left_comm, inter_assoc]
  have h₁ : ∀ t, r < t → s₁ t = univ := fun t ht ↦ by simp [s₁, ht.ne', h t (not_le.2 ht)]
  have h₂ : ∀ t ≤ r, s₂ t = univ := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht
    exacts [by simp [s₂], by simp [s₂, h' t (not_le.2 ht)]]
  have hF₁ := hFs s₁ fun t ht ↦ by simp [s₁, hF t ht]
  have hF₂ := hFs s₂ fun t ht ↦ by simp [s₂, hF t ht]
  have hB₁ : MeasurableSet (univ.pi fun t : F ↦ s₁ t) := .univ_pi fun t ↦ hm₁ t
  have hB₂ : MeasurableSet (univ.pi fun t : F ↦ s₂ t) := .univ_pi fun t ↦ hm₂ t
  have hκ : Measurable fun x ↦ condDistrib F.restrict (fun ω ↦ ω r) Q x
      (univ.pi fun t : F ↦ s₂ t) := Kernel.measurable_coe _ hB₂
  have hF' : Measurable (F.restrict : (T → E) → F → E) := by fun_prop
  rw [e₀, ← hFs _ fun t ht ↦ by simp [s₁, s₂, hF t ht],
    ← Measure.map_apply hF' (.univ_pi fun t ↦ (hm₁ t).inter (hm₂ t)), hR F,
    fdPaste_box r F hm₁ hm₂ h₁ h₂,
    lintegral_condDistrib_mul P (measurable_pi_apply r) F.measurable_restrict hB₁ hκ, hF₁, e₁,
    ← Measure.restrict_restrict hrC, ← lintegral_indicator hrC]
  refine (haA _ (hκ.indicator (hs' r))).trans ?_
  rw [e₂, ← hF₂, ← Measure.restrict_restrict hrC, ← lintegral_indicator hrC, hPQ]
  refine Eq.trans ?_ (lintegral_condDistrib_mul Q (measurable_pi_apply r) F.measurable_restrict
    hB₂ (ha.indicator (hs' r)))
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s' r <;> simp [hx, mul_comm]

end Existence

section Bounded

variable {T E : Type*} [MeasurableSpace E]

private lemma measurable_indicator_coordSigma {S : Set T} {A : Set (T → E)}
    (hA : MeasurableSet[coordSigma E S] A) :
    Measurable[coordSigma E S] (A.indicator (1 : (T → E) → ℝ)) :=
  (@measurable_const _ _ _ (coordSigma E S) (1 : ℝ)).indicator hA

/-- The price at `r` of a bounded payoff, as a bounded Borel function of the value at `r`. -/
private lemma exists_bounded_price (Q : ProcessLaw T E) (r : T) {V : (T → E) → ℝ} {C : ℝ}
    (hC : ∀ ω, |V ω| ≤ C) : ∃ k : E → ℝ, Measurable k ∧ (∀ x, |k x| ≤ C) ∧
      (Q.toMeasure)[V | coordSigma E {r}] =ᵐ[Q.toMeasure] fun ω ↦ k (ω r) := by
  obtain ⟨W, hW, hWC, hVW⟩ := exists_bounded_condExp (m := coordSigma E {r}) Q.toMeasure hC
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure Q.toMeasure
  have h0 : -C ≤ C := by linarith [(abs_nonneg _).trans (hC ω₀)]
  rw [coordSigma_singleton] at hW
  obtain ⟨k, hk, rfl⟩ := Measurable.exists_eq_measurable_comp hW
  refine ⟨fun x ↦ max (-C) (min C (k x)), measurable_const.max (measurable_const.min hk),
    fun x ↦ abs_le.2 ⟨le_max_left _ _, max_le h0 (min_le_left _ _)⟩, hVW.trans (.of_forall ?_)⟩
  intro ω
  have := abs_le.1 (hWC ω)
  exact ((congrArg _ (min_eq_right this.2)).trans (max_eq_right this.1)).symm

/-- Two bounded functions with the same integrals over the boxes at dates in `S` have the same
integrals over all events of `S`. -/
private lemma setIntegral_eq_of_boxes {S : Set T} {μ : Measure (T → E)} [IsProbabilityMeasure μ]
    {V W : (T → E) → ℝ} (hV : Measurable V) (hW : Measurable W) {C : ℝ} (hVC : ∀ ω, |V ω| ≤ C)
    (hWC : ∀ ω, |W ω| ≤ C)
    (h : ∀ s : T → Set E, (∀ t, MeasurableSet (s t)) → {t | s t ≠ univ}.Finite →
      (∀ t ∉ S, s t = univ) → ∫ ω in univ.pi s, V ω ∂μ = ∫ ω in univ.pi s, W ω ∂μ)
    {A : Set (T → E)} (hA : MeasurableSet[coordSigma E S] A) :
    ∫ ω in A, V ω ∂μ = ∫ ω in A, W ω ∂μ := by
  have key : ∀ X : (T → E) → ℝ, Measurable X → (∀ ω, |X ω| ≤ C) → ∀ A, MeasurableSet A →
      μ.withDensity (fun ω ↦ ENNReal.ofReal (X ω + C)) A =
        ENNReal.ofReal (∫ ω in A, X ω ∂μ + μ.real A * C) ∧
      0 ≤ ∫ ω in A, X ω ∂μ + μ.real A * C := fun X hX hXC A hA ↦ by
    have i : Integrable X μ := .of_bound hX.aestronglyMeasurable C (.of_forall hXC)
    have e : ∫ ω in A, X ω ∂μ + μ.real A * C = ∫ ω in A, (X ω + C) ∂μ := by
      rw [integral_add i.integrableOn (integrable_const _)]
      simp
    have h0 : ∀ ω, 0 ≤ X ω + C := fun ω ↦ by linarith [(abs_le.1 (hXC ω)).1]
    rw [e, withDensity_apply _ hA]
    exact ⟨(ofReal_integral_eq_lintegral_ofReal (i.add (integrable_const _)).integrableOn
      (.of_forall h0)).symm, integral_nonneg h0⟩
  have hfin : IsFiniteMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (V ω + C)) :=
    ⟨by rw [(key V hV hVC univ .univ).1]; exact ENNReal.ofReal_lt_top⟩
  have hA' := coordSigma_le _ _ hA
  have := measure_eq_of_boxes (S := S) (μ := μ.withDensity fun ω ↦ ENNReal.ofReal (V ω + C))
    (ν := μ.withDensity fun ω ↦ ENNReal.ofReal (W ω + C)) (fun s hs hf hS ↦ ?_) hA
  · rw [(key V hV hVC A hA').1, (key W hW hWC A hA').1,
      ENNReal.ofReal_eq_ofReal_iff (key V hV hVC A hA').2 (key W hW hWC A hA').2] at this
    linarith
  · have hb : MeasurableSet (univ.pi s) :=
      coordSigma_le _ _ (measurableSet_box hs hf fun t _ ↦ hS t)
    rw [(key V hV hVC _ hb).1, (key W hW hWC _ hb).1, h s hs hf hS]

end Bounded

section Glue

variable {T E : Type*} [MeasurableSpace E]

private lemma measurable_comp_eval {S : Set T} {r : T} (hr : r ∈ S) {β : Type*}
    [MeasurableSpace β] {k : E → β} (hk : Measurable k) :
    Measurable[coordSigma E S] fun ω : T → E ↦ k (ω r) :=
  hk.comp (measurable_eval_coordSigma hr)

variable [LinearOrder T]

/-- Laws with the same marginal at `r` can be glued there: the mass of the intersection of a past
event `A` and a future event is given by the conditional probability of `A` at `r`. -/
private lemma exists_glue [StandardBorelSpace E] [Nonempty E] {r : T} {P Q : Measure (T → E)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P.map (fun ω ↦ ω r) = Q.map fun ω ↦ ω r) :
    ∃ R : Measure (T → E), IsProbabilityMeasure R ∧ ∀ A, MeasurableSet[coordSigma E (Iic r)] A →
      ∀ B, MeasurableSet[coordSigma E (Ici r)] B → ∀ a : E → ℝ≥0∞, Measurable a →
        (∀ f : E → ℝ≥0∞, Measurable f →
          ∫⁻ ω in A, f (ω r) ∂P = ∫⁻ x, a x * f x ∂(P.map fun ω ↦ ω r)) →
        R (A ∩ B) = ∫⁻ ω in B, a (ω r) ∂Q := by
  have hr : Measurable fun ω : T → E ↦ ω r := measurable_pi_apply r
  obtain ⟨R, hproj⟩ : ∃ R, IsProjectiveLimit (α := fun _ : T ↦ E) R (fdPaste r P Q) := by
    let := upgradeStandardBorel E
    exact ⟨_, isProjectiveLimit_projectiveLimit (isProjectiveMeasureFamily_fdPaste hPQ)⟩
  have hRp : IsProbabilityMeasure R := hproj.isProbabilityMeasure
  refine ⟨R, hRp, ?_⟩
  have hbox : ∀ s : T → Set E, (∀ t, MeasurableSet (s t)) → {t | s t ≠ univ}.Finite →
      MeasurableSet (univ.pi s) := fun s hs hf ↦
    coordSigma_le univ _ (measurableSet_box hs hf (by simp))
  -- first the future events, for a past box
  have h₁ : ∀ s : T → Set E, (∀ t, MeasurableSet (s t)) → {t | s t ≠ univ}.Finite →
      (∀ t ∉ Iic r, s t = univ) → ∀ a : E → ℝ≥0∞, Measurable a →
      (∀ f : E → ℝ≥0∞, Measurable f →
        ∫⁻ ω in univ.pi s, f (ω r) ∂P = ∫⁻ x, a x * f x ∂(P.map fun ω ↦ ω r)) →
      ∀ B, MeasurableSet[coordSigma E (Ici r)] B →
        R (univ.pi s ∩ B) = ∫⁻ ω in B, a (ω r) ∂Q := by
    intro s hs hsf h a ha haA B hB
    have hB' := coordSigma_le _ _ hB
    have := measure_eq_of_boxes (S := Ici r) (μ := R.restrict (univ.pi s))
      (ν := Q.withDensity fun ω ↦ a (ω r)) (fun s' hs' hsf' h' ↦ ?_) hB
    · rwa [Measure.restrict_apply hB', withDensity_apply _ hB', inter_comm] at this
    · rw [Measure.restrict_apply (hbox s' hs' hsf'), withDensity_apply _ (hbox s' hs' hsf'),
        inter_comm]
      exact projectiveLimit_box hproj hPQ hs hs' hsf hsf' h h' ha haA
  intro A hA B hB a ha haA
  have hA' := coordSigma_le _ _ hA
  have hB' := coordSigma_le _ _ hB
  obtain ⟨b, hb, hb1, hbB⟩ := exists_density Q (measurable_pi_apply r) B
  have := measure_eq_of_boxes (S := Iic r) (μ := R.restrict B)
    (ν := P.withDensity fun ω ↦ b (ω r)) (fun s hs hsf h ↦ ?_) hA
  · rw [Measure.restrict_apply hA', withDensity_apply _ hA'] at this
    rw [this, haA b hb, hbB a ha, hPQ]
    simp only [mul_comm]
  · rw [Measure.restrict_apply (hbox s hs hsf), withDensity_apply _ (hbox s hs hsf)]
    obtain ⟨a', ha', -, ha'A⟩ := exists_density P (measurable_pi_apply r) (univ.pi s)
    rw [h₁ s hs hsf h a' ha' ha'A B hB, ha'A b hb, hbB a' ha', hPQ]
    simp only [mul_comm]

/-- Two laws with the same marginal at `r` have a pasting. -/
private lemma exists_isPasting [StandardBorelSpace E] {r : T} {P Q : ProcessLaw T E}
    (h : P.marginal r = Q.marginal r) : ∃ R, IsPasting r P Q R := by
  have hr : Measurable fun ω : T → E ↦ ω r := measurable_pi_apply r
  have hPQ : P.toMeasure.map (fun ω ↦ ω r) = Q.toMeasure.map fun ω ↦ ω r :=
    congrArg Subtype.val h
  have : Nonempty E := (nonempty_of_isProbabilityMeasure P.toMeasure).map fun ω ↦ ω r
  obtain ⟨R, hRp, hR⟩ := exists_glue hPQ
  have hfut : ∀ B, MeasurableSet[coordSigma E (Ici r)] B → R B = Q.toMeasure B := fun B hB ↦ by
    simpa using hR univ .univ B hB 1 measurable_one fun f hf ↦ by
      simp [lintegral_map hf hr]
  refine ⟨⟨R⟩, fun A hA ↦ ?_, hfut, fun V hV ⟨C, hC⟩ ↦ ?_⟩
  · obtain ⟨a, ha, -, haA⟩ := exists_density P.toMeasure (measurable_pi_apply r) A
    have h₁ := hR A hA univ .univ a ha haA
    have h₂ := haA 1 measurable_one
    simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, mul_one] at h₂
    rw [h₂, hPQ, lintegral_map ha hr]
    simpa using h₁
  · have hs : coordSigma E {r} ≤ coordSigma E (Iic r) := coordSigma_mono (by simp)
    have hs' : coordSigma E {r} ≤ coordSigma E (Ici r) := coordSigma_mono (by simp)
    have iV : Integrable V R :=
      .of_bound (hV.mono (coordSigma_le _) le_rfl).aestronglyMeasurable C (.of_forall hC)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (coordSigma_le _) iV
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
      (stronglyMeasurable_condExp.mono hs).aestronglyMeasurable).symm
    obtain ⟨a, ha, ha1, haA⟩ := exists_density P.toMeasure (measurable_pi_apply r) A
    have key : ∀ W : (T → E) → ℝ, Measurable[coordSigma E (Ici r)] W →
        ∫ ω in A, W ω ∂R = ∫ ω, (a (ω r)).toReal * W ω ∂R := fun W hW ↦ by
      have hag : ∀ B, MeasurableSet[coordSigma E (Ici r)] B →
          R.restrict A B = (Q.toMeasure.withDensity fun ω ↦ a (ω r)) B := fun B hB ↦ by
        have hB' := coordSigma_le _ _ hB
        rw [Measure.restrict_apply hB', withDensity_apply _ hB', inter_comm,
          hR A hA B hB a ha haA]
      rw [integral_eq_of_agree (coordSigma_le _) hag hW,
        integral_withDensity_eq_integral_toReal_smul (f := fun ω : T → E ↦ a (ω r)) (ha.comp hr)
          (.of_forall fun ω ↦ (ha1 _).trans_lt ENNReal.one_lt_top)]
      simp only [smul_eq_mul]
      exact (integral_eq_of_agree (coordSigma_le _) hfut
        ((measurable_comp_eval self_mem_Ici ha.ennreal_toReal).mul hW)).symm
    rw [key V hV, key _ (stronglyMeasurable_condExp.measurable.mono hs' le_rfl)]
    refine integral_mul_condExp (C := 1) (coordSigma_le _) iV
      (measurable_comp_eval rfl ha.ennreal_toReal) fun ω ↦ ?_
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha1 _)

end Glue

section ProductFormula

variable {T E : Type*} [LinearOrder T] [MeasurableSpace E] {r : T} {P Q R : ProcessLaw T E}
  {U V : (T → E) → ℝ} {C D : ℝ} {k : E → ℝ}

/-- **Product formula**: under the pasting, a past factor times a future factor integrates like
the past factor times the price at `r` of the future one. -/
theorem IsPasting.integral_mul_eq_past (h : IsPasting r P Q R)
    (hU : Measurable[coordSigma E (Iic r)] U) (hUC : ∀ ω, |U ω| ≤ C)
    (hV : Measurable[coordSigma E (Ici r)] V) (hVD : ∀ ω, |V ω| ≤ D)
    (hk : Measurable k) (hkD : ∀ x, |k x| ≤ D)
    (hQ : (Q.toMeasure)[V | coordSigma E {r}] =ᵐ[Q.toMeasure] fun ω ↦ k (ω r)) :
    ∫ ω, U ω * V ω ∂R.toMeasure = ∫ ω, U ω * k (ω r) ∂P.toMeasure := by
  have hk' : (R.toMeasure)[V | coordSigma E {r}] =ᵐ[R.toMeasure] fun ω ↦ k (ω r) :=
    condExp_eq_of_agree (coordSigma_mono (by simp)) (coordSigma_le _) h.future hV hVD
      (measurable_comp_eval rfl hk) (fun _ ↦ hkD _) hQ
  rw [← integral_mul_condExp (coordSigma_le (Iic r)) (.of_bound
    (hV.mono (coordSigma_le _) le_rfl).aestronglyMeasurable D (.of_forall hVD)) hU hUC,
    ← integral_eq_of_agree (W := fun ω ↦ U ω * k (ω r)) (coordSigma_le _) h.past
      (hU.mul (measurable_comp_eval self_mem_Iic hk))]
  refine integral_congr_ae ?_
  filter_upwards [h.condExp_eq V hV ⟨D, hVD⟩, hk'] with ω h₁ h₂
  simp only [h₁, h₂]

/-- **Product formula, future side**: a past factor times a future factor integrates like the
conditional expectation at `r` of the past factor times the future one. -/
theorem IsPasting.integral_mul_eq_future (h : IsPasting r P Q R)
    (hU : Measurable[coordSigma E (Iic r)] U) (hUC : ∀ ω, |U ω| ≤ C)
    (hV : Measurable[coordSigma E (Ici r)] V) (hVD : ∀ ω, |V ω| ≤ D)
    (hk : Measurable k) (hkC : ∀ x, |k x| ≤ C)
    (hP : (P.toMeasure)[U | coordSigma E {r}] =ᵐ[P.toMeasure] fun ω ↦ k (ω r)) :
    ∫ ω, U ω * V ω ∂R.toMeasure = ∫ ω, k (ω r) * V ω ∂Q.toMeasure := by
  obtain ⟨l, hl, hlD, hQ⟩ := exists_bounded_price Q r hVD
  have hPQ : ∀ A, MeasurableSet[coordSigma E {r}] A → P.toMeasure A = Q.toMeasure A :=
    fun A hA ↦ (h.past A (coordSigma_mono (by simp) A hA)).symm.trans
      (h.future A (coordSigma_mono (by simp) A hA))
  rw [h.integral_mul_eq_past hU hUC hV hVD hl hlD hQ]
  have hk' : Measurable[coordSigma E {r}] fun ω : T → E ↦ k (ω r) := measurable_comp_eval rfl hk
  have hl' : Measurable[coordSigma E {r}] fun ω : T → E ↦ l (ω r) := measurable_comp_eval rfl hl
  calc ∫ ω, U ω * l (ω r) ∂P.toMeasure
      = ∫ ω, l (ω r) * U ω ∂P.toMeasure := by simp only [mul_comm]
    _ = ∫ ω, l (ω r) * ((P.toMeasure)[U | coordSigma E {r}]) ω ∂P.toMeasure :=
        (integral_mul_condExp (coordSigma_le _) (.of_bound
          (hU.mono (coordSigma_le _) le_rfl).aestronglyMeasurable C (.of_forall hUC)) hl'
          fun _ ↦ hlD _).symm
    _ = ∫ ω, k (ω r) * l (ω r) ∂P.toMeasure :=
        integral_congr_ae (hP.mono fun ω h ↦ by simp only [h, mul_comm])
    _ = ∫ ω, k (ω r) * l (ω r) ∂Q.toMeasure :=
        integral_eq_of_agree (coordSigma_le _) hPQ (hk'.mul hl')
    _ = ∫ ω, k (ω r) * ((Q.toMeasure)[V | coordSigma E {r}]) ω ∂Q.toMeasure :=
        integral_congr_ae (hQ.mono fun ω h ↦ by simp only [h])
    _ = ∫ ω, k (ω r) * V ω ∂Q.toMeasure :=
        integral_mul_condExp (coordSigma_le _) (.of_bound
          (hV.mono (coordSigma_le _) le_rfl).aestronglyMeasurable D (.of_forall hVD)) hk'
          fun _ ↦ hkC _

end ProductFormula

section Cylinders

variable {T E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A product of continuous functions of the values at dates of `S` is known at `S`. -/
lemma measurable_prod_coordSigma {S : Set T} {F : Finset T} (hF : ∀ t ∈ F, t ∈ S)
    (g : T → E →ᵇ ℝ) : Measurable[coordSigma E S] fun ω : T → E ↦ ∏ t ∈ F, g t (ω t) :=
  Finset.measurable_fun_prod _ fun t ht ↦
    measurable_comp_eval (hF t ht) (g t).continuous.measurable

end Cylinders

section Forecast

variable {T E : Type*} [LinearOrder T] [MeasurableSpace E] {r : T} {P Q R : ProcessLaw T E}

/-- A pasting is unique. -/
theorem IsPasting.unique {R' : ProcessLaw T E} (h : IsPasting r P Q R) (h' : IsPasting r P Q R') :
    R = R' := by
  have hpi : (MeasurableSpace.pi : MeasurableSpace (T → E)) ≤ coordSigma E univ :=
    iSup_le fun t ↦ (measurable_eval_coordSigma (mem_univ t)).comap_le
  ext A hA
  refine measure_eq_of_boxes (S := univ) (fun s hs hf hS ↦ ?_) (hpi A hA)
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_split_box r hs hf hS
  rw [univ_inter] at hA hB
  have hU : Measurable[coordSigma E (Iic r)] (A.indicator (1 : (T → E) → ℝ)) :=
    measurable_indicator_coordSigma hA
  have hV : Measurable[coordSigma E (Ici r)] (B.indicator (1 : (T → E) → ℝ)) :=
    measurable_indicator_coordSigma hB
  obtain ⟨k, hk, hk1, hQ⟩ := exists_bounded_price Q r (abs_indicator_one_le B)
  have e : ∀ S : ProcessLaw T E, IsPasting r P Q S → S.toMeasure.real (univ.pi s) =
      ∫ ω, A.indicator (1 : (T → E) → ℝ) ω * k (ω r) ∂P.toMeasure := fun S hS ↦ by
    rw [← hS.integral_mul_eq_past hU (abs_indicator_one_le A) hV (abs_indicator_one_le B) hk hk1
      hQ, hAB,
      ← integral_indicator_one ((coordSigma_le _ _ hA).inter (coordSigma_le _ _ hB))]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [inter_indicator_one])
  rw [← measureReal_eq_measureReal_iff, e R h, e R' h']

/-- After `r`, forecasts from the future are those of `Q`. -/
theorem IsPasting.forecast_future (h : IsPasting r P Q R) {S : Set T} (hS : S ⊆ Ici r)
    {Z : (T → E) → ℝ} (hZ : Measurable[coordSigma E (Ici r)] Z) (hb : ∀ ω, |Z ω| ≤ 1) :
    forecast R.toMeasure (coordSigma E S) Z = forecast Q.toMeasure (coordSigma E S) Z :=
  forecast_congr_measure (coordSigma_mono hS) (coordSigma_le _) h.future hZ hb

/-- Before `r`, forecasts of a past payoff are those of `P`. -/
theorem IsPasting.forecast_past (h : IsPasting r P Q R) {S : Set T} (hS : S ⊆ Iic r)
    {Z : (T → E) → ℝ} (hZ : Measurable[coordSigma E (Iic r)] Z) (hb : ∀ ω, |Z ω| ≤ 1) :
    forecast R.toMeasure (coordSigma E S) Z = forecast P.toMeasure (coordSigma E S) Z :=
  forecast_congr_measure (coordSigma_mono hS) (coordSigma_le _) h.past hZ hb

/-- After `r`, the past before `r` drops out of the forecast. -/
theorem IsPasting.forecast_Iic (h : IsPasting r P Q R) {u : T} (hu : r ≤ u) {Z : (T → E) → ℝ}
    (hZ : Measurable[coordSigma E (Ici r)] Z) (hb : ∀ ω, |Z ω| ≤ 1) :
    forecast R.toMeasure (coordSigma E (Iic u)) Z =
      forecast Q.toMeasure (coordSigma E (Icc r u)) Z := by
  rw [← h.forecast_future Icc_subset_Ici_self hZ hb]
  have hZ' : Measurable Z := hZ.mono (coordSigma_le _) le_rfl
  have iZ : Integrable Z R.toMeasure :=
    .of_bound hZ'.aestronglyMeasurable 1 (.of_forall hb)
  obtain ⟨W, hW, hWb, hZW⟩ := exists_bounded_condExp (m := coordSigma E (Icc r u)) R.toMeasure hb
  have hWr : Measurable[coordSigma E (Ici r)] W :=
    hW.mono (coordSigma_mono Icc_subset_Ici_self) le_rfl
  have hW' : Measurable W := hW.mono (coordSigma_le _) le_rfl
  suffices H : W =ᵐ[R.toMeasure] (R.toMeasure)[Z | coordSigma E (Iic u)] from
    integral_congr_ae ((H.symm.trans hZW.symm).mono fun ω h ↦ by simp only [h])
  refine ae_eq_condExp_of_forall_setIntegral_eq (coordSigma_le _) iZ
    (fun _ _ _ ↦ (Integrable.of_bound hW'.aestronglyMeasurable 1 (.of_forall hWb)).integrableOn)
    (fun A hA _ ↦ setIntegral_eq_of_boxes hW' hZ' hWb hb (fun s hs hf hS ↦ ?_) hA)
    (hW.mono (coordSigma_mono Icc_subset_Iic_self) le_rfl).aestronglyMeasurable
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_split_box r hs hf hS
  replace hA := coordSigma_mono inter_subset_right _ hA
  rw [inter_comm, Ici_inter_Iic] at hB
  have hBr := coordSigma_mono Icc_subset_Ici_self _ hB
  obtain ⟨a, ha, ha1, hP⟩ := exists_bounded_price P r (abs_indicator_one_le A)
  -- the past event only acts through its conditional probability at `r`
  have key : ∀ Y : (T → E) → ℝ, Measurable[coordSigma E (Ici r)] Y → (∀ ω, |Y ω| ≤ 1) →
      ∫ ω in A ∩ B, Y ω ∂R.toMeasure =
        ∫ ω, a (ω r) * B.indicator 1 ω * Y ω ∂R.toMeasure := fun Y hY hYb ↦ by
    have hBY : Measurable[coordSigma E (Ici r)] (B.indicator Y) := hY.indicator hBr
    have hBY1 : ∀ ω, |B.indicator Y ω| ≤ 1 := fun ω ↦ by
      by_cases h : ω ∈ B <;> simp [h, hYb ω]
    have := h.integral_mul_eq_future (measurable_indicator_coordSigma hA)
      (abs_indicator_one_le A) hBY hBY1 ha ha1 hP
    rw [← integral_indicator ((coordSigma_le _ _ hA).inter (coordSigma_le _ _ hBr))]
    refine Eq.trans (integral_congr_ae (.of_forall fun ω ↦ ?_)) (this.trans ?_)
    · by_cases h : ω ∈ A <;> by_cases h' : ω ∈ B <;> simp [h, h']
    · rw [← integral_eq_of_agree (W := fun ω ↦ a (ω r) * B.indicator Y ω) (coordSigma_le _)
        h.future ((measurable_comp_eval self_mem_Ici ha).mul hBY)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases h' : ω ∈ B <;> simp [h']
  have hH : Measurable[coordSigma E (Icc r u)] fun ω ↦ a (ω r) * B.indicator 1 ω :=
    (measurable_comp_eval (left_mem_Icc.2 hu) ha).mul (measurable_indicator_coordSigma hB)
  have hH1 : ∀ ω, |a (ω r) * B.indicator 1 ω| ≤ 1 := fun ω ↦ by
    rw [abs_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (ha1 _) (abs_indicator_one_le B ω) (abs_nonneg _) zero_le_one
  rw [hAB, key W hWr hWb, key Z hZ hb, ← integral_mul_condExp (coordSigma_le _) iZ hH hH1]
  exact integral_congr_ae (hZW.mono fun ω h ↦ by simp only [h])

/-- Before `r`, forecasting a future payoff under the pasting is forecasting, under `P`, its
price at `r` computed under `Q`. The function `k` depends on `Q` only. -/
theorem exists_price (Q : ProcessLaw T E) (r : T) {Z : (T → E) → ℝ}
    (hZ : Measurable[coordSigma E (Ici r)] Z) (hb : ∀ ω, |Z ω| ≤ 1) :
    ∃ k : E → ℝ, Measurable k ∧ (∀ x, |k x| ≤ 1) ∧
      ∀ (P R : ProcessLaw T E), IsPasting r P Q R → ∀ S ⊆ Iic r,
        forecast R.toMeasure (coordSigma E S) Z =
          forecast P.toMeasure (coordSigma E S) (fun ω ↦ k (ω r)) := by
  obtain ⟨k, hk, hk1, hQ⟩ := exists_bounded_price Q r hb
  refine ⟨k, hk, hk1, fun P R h S hS ↦ ?_⟩
  rw [← h.forecast_past hS (measurable_comp_eval self_mem_Iic hk) fun _ ↦ hk1 _]
  exact forecast_congr_of_condExp (coordSigma_mono hS) (coordSigma_le _)
    ((h.condExp_eq Z hZ ⟨1, hb⟩).trans (condExp_eq_of_agree (coordSigma_mono (by simp))
      (coordSigma_le _) h.future hZ hb (measurable_comp_eval rfl hk) (fun _ ↦ hk1 _) hQ))

end Forecast

variable {T E : Type*} [LinearOrder T] [MetricSpace E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {μ : T → ProbabilityMeasure E} {r : T} {P Q R : ProcessLaw T E}

/-- **Two laws with the same marginal at `r` can be pasted there.** -/
theorem isPasting_paste (h : P.marginal r = Q.marginal r) : IsPasting r P Q (paste r P Q) := by
  have h' := exists_isPasting h
  rw [paste, dite_eq_left h']
  exact h'.choose_spec

/-- Pasting two laws with the marginals `μ` gives a law with the marginals `μ`. -/
theorem paste_mem_withMarginals (hP : P ∈ withMarginals μ) (hQ : Q ∈ withMarginals μ) (r : T) :
    paste r P Q ∈ withMarginals μ := by
  have h := isPasting_paste ((hP r).trans (hQ r).symm)
  intro t
  rcases le_total t r with ht | ht
  · rw [← hP t]
    refine Subtype.ext (Measure.ext fun A hA ↦ ?_)
    change (paste r P Q).toMeasure.map (fun ω ↦ ω t) A = P.toMeasure.map (fun ω ↦ ω t) A
    rw [Measure.map_apply (measurable_pi_apply t) hA, Measure.map_apply (measurable_pi_apply t) hA]
    exact h.past _ (measurable_eval_coordSigma (S := Iic r) ht hA)
  · rw [← hQ t]
    refine Subtype.ext (Measure.ext fun A hA ↦ ?_)
    change (paste r P Q).toMeasure.map (fun ω ↦ ω t) A = Q.toMeasure.map (fun ω ↦ ω t) A
    rw [Measure.map_apply (measurable_pi_apply t) hA, Measure.map_apply (measurable_pi_apply t) hA]
    exact h.future _ (measurable_eval_coordSigma (S := Ici r) ht hA)

/-- With the marginals fixed, pasting is continuous in the future law. -/
theorem continuousOn_paste_right (hP : P ∈ withMarginals μ) (r : T) :
    ContinuousOn (fun Q ↦ paste r P Q) (withMarginals μ) := by
  intro Q hQ
  refine tendsto_of_forall_prod (eventually_mem_nhdsWithin.mono fun Q' hQ' ↦
    paste_mem_withMarginals hP hQ' r) fun F g ↦ ?_
  obtain ⟨k, hk, hkC, hU⟩ := exists_bounded_price P r (abs_prod_le (F.filter (· ≤ r)) g)
  obtain ⟨G, hG⟩ := exists_cylinder_eq_prod (F.filter (¬ · ≤ r)) g
  have key : ∀ Q' ∈ withMarginals μ, ∫ ω, ∏ t ∈ F, g t (ω t) ∂(paste r P Q').toMeasure =
      ∫ ω, G ((F.filter (¬ · ≤ r)).restrict ω) * k (ω r) ∂Q'.toMeasure := fun Q' hQ' ↦ by
    simp only [← Finset.prod_filter_mul_prod_filter_not F (· ≤ r), hG]
    rw [(isPasting_paste ((hP r).trans (hQ' r).symm)).integral_mul_eq_future
      (U := fun ω ↦ ∏ t ∈ F with t ≤ r, g t (ω t))
      (measurable_prod_coordSigma (fun t ht ↦ (Finset.mem_filter.1 ht).2) g) (abs_prod_le _ g)
      (measurable_prod_coordSigma (fun t ht ↦ (not_le.1 (Finset.mem_filter.1 ht).2).le) g)
      (abs_prod_le _ g) hk hkC hU]
    simp only [mul_comm]
  rw [key Q hQ]
  exact (continuousOn_integral_cylinder_mul μ _ G r hk ⟨_, hkC⟩ Q hQ).congr'
    (eventually_mem_nhdsWithin.mono fun Q' hQ' ↦ (key Q' hQ').symm)

/-- With the marginals fixed, pasting is continuous in the past law. -/
theorem continuousOn_paste_left (hQ : Q ∈ withMarginals μ) (r : T) :
    ContinuousOn (fun P ↦ paste r P Q) (withMarginals μ) := by
  intro P hP
  refine tendsto_of_forall_prod (eventually_mem_nhdsWithin.mono fun P' hP' ↦
    paste_mem_withMarginals hP' hQ r) fun F g ↦ ?_
  obtain ⟨k, hk, hkC, hV⟩ := exists_bounded_price Q r (abs_prod_le (F.filter (¬ · ≤ r)) g)
  obtain ⟨G, hG⟩ := exists_cylinder_eq_prod (F.filter (· ≤ r)) g
  have key : ∀ P' ∈ withMarginals μ, ∫ ω, ∏ t ∈ F, g t (ω t) ∂(paste r P' Q).toMeasure =
      ∫ ω, G ((F.filter (· ≤ r)).restrict ω) * k (ω r) ∂P'.toMeasure := fun P' hP' ↦ by
    simp only [← Finset.prod_filter_mul_prod_filter_not F (· ≤ r), hG]
    exact (isPasting_paste ((hP' r).trans (hQ r).symm)).integral_mul_eq_past
      (measurable_prod_coordSigma (fun t ht ↦ (Finset.mem_filter.1 ht).2) g) (abs_prod_le _ g)
      (measurable_prod_coordSigma (fun t ht ↦ (not_le.1 (Finset.mem_filter.1 ht).2).le) g)
      (abs_prod_le _ g) hk hkC hV
  rw [key P hP]
  exact (continuousOn_integral_cylinder_mul μ _ G r hk ⟨_, hkC⟩ P hP).congr'
    (eventually_mem_nhdsWithin.mono fun P' hP' ↦ (key P' hP').symm)

end ProcessLaw

end MathFinLib
