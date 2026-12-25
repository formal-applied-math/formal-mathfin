/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Independence from the past gives independent increments

A process adapted to a filtration `𝓕` whose increments are each independent of the past has
independent increments in Mathlib's sense. The step underneath is a statement about sequences:
if `Dₖ` is measurable for `𝒢ₖ₊₁` and independent of `𝒢ₖ`, along a monotone family `𝒢`, then
`(Dₖ)` is an independent family. On a finite subfamily, the largest index is independent of the
others, which are all measurable for its σ-algebra, so the product formula peels it off.

The Girsanov `Q`-Brownian motion (`Brownian/ExpMartingaleQBrownian.lean`) and the jump-diffusion
process (`Models/Jumps/JumpDiffusionProcess.lean`) both get `HasIndepIncrements` this way.

The last section is about data which come from more than one source, as the Brownian motion, the
count and the jump sizes of a jump-diffusion (`Models/Jumps/JumpDiffusionPrice.lean`). Two sources
whose futures are independent of their pasts, and which are independent of each other, together have
a future independent of the past. And the jump sizes after the first `N_s` are independent of the
past at time `s`, though the index `N_s` at which one begins to read them is random.

For any number of sources: two families of independent σ-algebras which are independent of each
other can be joined member by member (`iIndep_sup_of_indep_iSup`), and independent pairs of two
independent σ-algebras can be joined column by column (`indep_iSup_iSup_of_iIndep`). If the
increments of several processes over each period are independent of each other, and together
independent of the past, then the processes are independent, each with all its times
(`iIndep_iSup_of_increments`).

## Main results

* `MathFinLib.iIndepFun_of_indep_past`: sequential independence from a monotone family of
  σ-algebras gives joint independence.
* `MathFinLib.hasIndepIncrements_of_indep_past`: adapted to a `Filtration`, with each increment
  independent of the past, gives `HasIndepIncrements`.
* `MathFinLib.indep_increment_natural`: conversely, independent increments from `0` make each
  increment independent of the natural filtration.
* `MathFinLib.indep_comap_of_forall_dual`: a random vector is independent of a σ-algebra if each of
  its linear functionals is.
* `MathFinLib.indep_sup_of_indep_sup`: independence survives enlarging one σ-algebra by a third
  that is independent of both.
* `MathFinLib.indep_comap_restart`: if the increments of an adapted process are independent of the
  past, so is the whole path restarted at a fixed time.
* `MathFinLib.indep_sup_sup_of_indep`: independence from the past for two sources of information
  together.
* `MathFinLib.hasLaw_and_indep_of_random_index`: a family of random variables, each independent of
  the past, read at a random index which the past knows, is independent of the past.
* `MathFinLib.iIndep_sup_of_indep_iSup`, `MathFinLib.indep_iSup_iSup_of_iIndep`: independent
  families of σ-algebras joined member by member, and independent pairs joined column by column.
* `MathFinLib.iIndep_iSup_of_increments`: independent processes from independent increments.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.1 (independent increments relative to a filtration)

## Tags

independent increments, independence of the past, filtration, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Sequential independence gives joint independence.** If `𝒢` is monotone, `D k` is
`𝒢 (k + 1)`-measurable and `D k` is independent of `𝒢 k`, then the `D k` are jointly independent:
on a finite index set, peel off the largest index, which is independent of the intersection of
the others (all `𝒢`-measurable at that index). -/
theorem iIndepFun_of_indep_past {β : Type*} [MeasurableSpace β] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : ℕ → Ω → β} {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : Monotone 𝒢)
    (hD : ∀ k, Measurable[𝒢 (k + 1)] (D k))
    (hind : ∀ k, Indep (MeasurableSpace.comap (D k) inferInstance) (𝒢 k) μ) : iIndepFun D μ := by
  rw [iIndepFun_iff_iIndep, iIndep_iff]
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    intro f hf
    have ha : a ∉ S := fun h ↦ lt_irrefl _ (hlt a h)
    have hS : MeasurableSet[𝒢 a] (⋂ i ∈ S, f i) := by
      letI : MeasurableSpace Ω := 𝒢 a
      exact Finset.measurableSet_biInter S fun i hi ↦
        h𝒢 (Nat.succ_le_of_lt (hlt i hi)) _
          ((hD i).comap_le _ (hf i (Finset.mem_insert_of_mem hi)))
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    exact (Indep_iff _ _ μ).1 (hind a) _ _ (hf a (Finset.mem_insert_self _ _)) hS

/-- **Adapted, with increments independent of the past, gives independent increments.** If `X` is
adapted to a filtration `𝓕` and each increment `X t − X s` (`s ≤ t`) is independent of `𝓕 s`, then
`X` has independent increments in Mathlib's sense (`HasIndepIncrements`): along a monotone sequence
of times, apply `iIndepFun_of_indep_past`. -/
theorem hasIndepIncrements_of_indep_past {ι E : Type*} [Preorder ι] [Sub E] [MeasurableSpace E]
    [MeasurableSub₂ E] {X : ι → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓕 : Filtration ι mΩ) (hX : Adapted 𝓕 X)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P) :
    HasIndepIncrements X P :=
  HasIndepIncrements.of_nat fun τ hτ _ ↦
    iIndepFun_of_indep_past (𝒢 := fun k ↦ 𝓕 (τ k)) (fun _ _ hij ↦ 𝓕.mono (hτ hij))
      (fun k ↦ (hX (τ (k + 1))).sub ((hX (τ k)).mono (𝓕.mono (hτ (Nat.le_succ k))) le_rfl))
      fun k ↦ hind _ _ (hτ (Nat.le_succ k))

/-- **The increment of a process with independent increments is independent of its natural
filtration.** If `X` starts at `0` (at the least element `⊥`), has measurable sections and
independent increments in Mathlib's sense (`HasIndepIncrements`), then for `s ≤ t` the increment
`X t − X s` is independent of `σ(X u : u ≤ s)`: the converse of `hasIndepIncrements_of_indep_past`
for the natural filtration. For finitely many times `u ≤ s`, the values `X u` are sums of the
earlier increments of the partition of `[0, s]` they cut, all independent of the last increment
over `[s, t]`; the natural σ-algebra at `s` is the directed supremum of these. -/
theorem indep_increment_natural {ι : Type*} [LinearOrder ι] [OrderBot ι] {X : ι → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ t, Measurable (X t)) (h0 : X ⊥ = 0)
    (hind : HasIndepIncrements X P) {s t : ι} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance)
      (Filtration.natural X (fun u ↦ (hX u).stronglyMeasurable) s) P := by
  classical
  have hnat : Filtration.natural X (fun u ↦ (hX u).stronglyMeasurable) s
      = ⨆ F : Finset (Set.Iic s), ⨆ u ∈ F, MeasurableSpace.comap (X u.1) inferInstance := by
    refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (iSup_le fun F ↦ iSup₂_le fun u _ ↦ ?_)
    · exact le_iSup_of_le {⟨u, hu⟩} (le_iSup₂_of_le ⟨u, hu⟩ (Finset.mem_singleton_self _) le_rfl)
    · exact le_iSup₂_of_le u.1 u.2 le_rfl
  -- against finitely many times `u ≤ s`
  have key (F : Finset (Set.Iic s)) :
      Indep (⨆ u ∈ F, MeasurableSpace.comap (X u.1) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) P := by
    obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Finset ι, F₀ = F.image Subtype.val := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, F₀.card = m := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : Fin m ↪o ι, (Set.range e : Set ι) = F₀ :=
      ⟨F₀.orderEmbOfFin hm, Finset.range_orderEmbOfFin F₀ hm⟩
    have hmem (i : Fin m) : e i ∈ F₀ := by
      rw [← Finset.mem_coe, ← he]
      exact Set.mem_range_self i
    have he_le (i : Fin m) : e i ≤ s := by
      have h : e i ∈ F.image Subtype.val := by
        rw [← hF₀]
        exact hmem i
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h
      rw [← hv]
      exact v.2
    have hsurj (a : ι) (ha : a ∈ F₀) : ∃ i, e i = a := by
      have : a ∈ Set.range e := by
        rw [he]
        exact Finset.mem_coe.2 ha
      exact this
    -- the sorted times, then `s`, then `t`, preceded by `⊥`
    obtain ⟨τ₁, hτ₁def⟩ : ∃ τ₁ : ℕ → ι,
        ∀ k, τ₁ k = if h : k < m then e ⟨k, h⟩ else if k = m then s else t :=
      ⟨_, fun _ ↦ rfl⟩
    have hτ₁ : Monotone τ₁ := by
      intro a b hab
      rw [hτ₁def, hτ₁def]
      split_ifs <;> first
        | exact le_rfl | exact hst | exact he_le _ | exact (he_le _).trans hst
        | exact e.monotone (Fin.mk_le_mk.2 hab) | (exfalso; omega)
    obtain ⟨τ, hτdef⟩ : ∃ τ : ℕ → ι, ∀ k, τ k = if k = 0 then ⊥ else τ₁ (k - 1) :=
      ⟨_, fun _ ↦ rfl⟩
    have hτ : Monotone τ := by
      intro a b hab
      rw [hτdef, hτdef]
      split_ifs <;> first | exact bot_le | exact hτ₁ (by omega) | (exfalso; omega)
    have hτsucc (k : ℕ) : τ (k + 1) = τ₁ k := by simp [hτdef]
    have hτ0 : τ 0 = ⊥ := by simp [hτdef]
    have hτe (i : Fin m) : τ ((i : ℕ) + 1) = e i := by
      rw [hτsucc, hτ₁def, dif_pos i.2]
    have hτs : τ (m + 1) = s := by
      rw [hτsucc, hτ₁def, dif_neg (lt_irrefl m), if_pos rfl]
    have hτt : τ (m + 1 + 1) = t := by
      rw [hτsucc, hτ₁def, dif_neg (by omega : ¬ (m + 1 < m)), if_neg (by omega : ¬ (m + 1 = m))]
    -- the increments of that partition are independent
    obtain ⟨D, hD⟩ : ∃ D : ℕ → Ω → ℝ, ∀ k ω, D k ω = X (τ (k + 1)) ω - X (τ k) ω :=
      ⟨fun k ω ↦ X (τ (k + 1)) ω - X (τ k) ω, fun _ _ ↦ rfl⟩
    have hDfun : D = fun k ω ↦ X (τ (k + 1)) ω - X (τ k) ω := funext fun k ↦ funext (hD k)
    have hDind : iIndepFun D P := by
      rw [hDfun]
      exact hind.nat hτ
    have hDm (k : ℕ) : Measurable (D k) := by
      rw [hDfun]
      exact (hX _).sub (hX _)
    have htel (j : ℕ) (ω : Ω) : X (τ j) ω = ∑ k ∈ Finset.range j, D k ω := by
      induction j with
      | zero => rw [hτ0, Finset.sum_range_zero]; exact congrFun h0 ω
      | succ j ih => rw [Finset.sum_range_succ, ← ih, hD]; ring
    have hI := indep_iSup_of_disjoint (fun k ↦ (hDm k).comap_le)
      ((iIndepFun_iff_iIndep (fun _ : ℕ ↦ (inferInstance : MeasurableSpace ℝ)) D P).1 hDind)
      (S := Set.Iio (m + 1)) (T := {m + 1}) (Set.disjoint_singleton_right.2 (by simp))
    -- the values `X u`, `u ∈ F`, are sums of the first `m` increments
    have hmk (k : ℕ) (hk : k ∈ Set.Iio (m + 1)) :
        Measurable[⨆ k ∈ Set.Iio (m + 1), MeasurableSpace.comap (D k) inferInstance] (D k) :=
      (comap_measurable (D k)).mono (le_iSup₂_of_le k hk le_rfl) le_rfl
    have hF_le : (⨆ u ∈ F, MeasurableSpace.comap (X u.1) inferInstance)
        ≤ ⨆ k ∈ Set.Iio (m + 1), MeasurableSpace.comap (D k) inferInstance := by
      refine iSup₂_le fun u hu ↦ ?_
      have hu₀ : u.1 ∈ F₀ := by
        rw [hF₀]
        exact Finset.mem_image_of_mem Subtype.val hu
      obtain ⟨i, hi⟩ := hsurj u.1 hu₀
      have hXu : X u.1 = fun ω ↦ ∑ k ∈ Finset.range ((i : ℕ) + 1), D k ω := by
        funext ω
        rw [← hi, ← hτe, htel]
      have hmeas : Measurable[⨆ k ∈ Set.Iio (m + 1), MeasurableSpace.comap (D k) inferInstance]
          (X u.1) := by
        rw [hXu]
        letI : MeasurableSpace Ω :=
          ⨆ k ∈ Set.Iio (m + 1), MeasurableSpace.comap (D k) inferInstance
        exact Finset.measurable_sum _ fun k hk ↦ hmk k (by
          have := i.2
          simp only [Finset.mem_range, Set.mem_Iio] at hk ⊢
          omega)
      exact hmeas.comap_le
    have hΔ : D (m + 1) = fun ω ↦ X t ω - X s ω := by
      funext ω
      rw [hD, hτt, hτs]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hF_le) ?_
    rw [← hΔ]
    exact le_iSup₂_of_le (m + 1) (Set.mem_singleton _) le_rfl
  rw [hnat]
  exact (indep_iSup_of_directed_le key (fun F ↦ iSup₂_le fun u _ ↦ (hX u.1).comap_le)
    ((hX t).sub (hX s)).comap_le
    (Monotone.directed_le fun F F' hFF' ↦
      iSup₂_le fun u hu ↦ le_iSup₂_of_le u (Finset.le_iff_subset.1 hFF' hu) le_rfl)).symm

/-! ### Vectors and restarted paths -/

/-- A random vector is independent of a σ-algebra if each of its linear functionals is. -/
theorem indep_comap_of_forall_dual {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {V : Ω → E} (hV : Measurable V)
    (hm : m ≤ mΩ)
    (h : ∀ L : StrongDual ℝ E, Indep (MeasurableSpace.comap (fun ω ↦ L (V ω)) inferInstance) m P) :
    Indep (MeasurableSpace.comap V inferInstance) m P := by
  rw [Indep_iff]
  intro s A hs hA
  have hAm' : Measurable[m] (A.indicator (1 : Ω → ℝ)) := measurable_const.indicator hA
  have hAm : Measurable (A.indicator (1 : Ω → ℝ)) := hAm'.mono hm le_rfl
  have hVA : IndepFun V (A.indicator (1 : Ω → ℝ)) P := by
    rw [indepFun_iff_charFunDual_prod hV.aemeasurable hAm.aemeasurable]
    intro L
    have hL : IndepFun (fun ω ↦ L.comp (.inl ℝ E ℝ) (V ω)) (A.indicator (1 : Ω → ℝ)) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (h (L.comp (.inl ℝ E ℝ))) hAm'.comap_le
    have hLm : Measurable fun ω ↦ L.comp (.inl ℝ E ℝ) (V ω) :=
      (L.comp (.inl ℝ E ℝ)).continuous.measurable.comp hV
    have key := (indepFun_iff_charFunDual_prod hLm.aemeasurable hAm.aemeasurable).1 hL
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) + (L.comp (.inr ℝ E ℝ)).comp (.snd ℝ ℝ ℝ))
    rw [charFunDual_apply, charFunDual_apply, charFunDual_apply,
      integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)] at key ⊢
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, add_zero,
      zero_add] at key ⊢
    rw [← key]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only
    rw [show (V ω, A.indicator (1 : Ω → ℝ) ω) = (V ω, 0) + (0, A.indicator (1 : Ω → ℝ) ω) by simp,
      map_add]
  rw [IndepFun_iff_Indep, Indep_iff] at hVA
  refine hVA s A hs ⟨{1}, measurableSet_singleton 1, ?_⟩
  ext ω
  by_cases hω : ω ∈ A <;> simp [hω]

/-- The intersections `a ∩ c` with `a ∈ m₁` and `c ∈ m₂` are stable under intersection. -/
lemma isPiSystem_inter_measurableSet (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem {s | ∃ a c, MeasurableSet[m₁] a ∧ MeasurableSet[m₂] c ∧ s = a ∩ c} := by
  rintro _ ⟨a, c, ha, hc, rfl⟩ _ ⟨a', c', ha', hc', rfl⟩ -
  exact ⟨a ∩ a', c ∩ c', ha.inter ha', hc.inter hc', Set.inter_inter_inter_comm a c a' c'⟩

/-- The intersections `a ∩ c` with `a ∈ m₁` and `c ∈ m₂` generate `m₁ ⊔ m₂`. -/
lemma sup_eq_generateFrom_inter (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom
      {s | ∃ a c, MeasurableSet[m₁] a ∧ MeasurableSet[m₂] c ∧ s = a ∩ c} := by
  refine le_antisymm (sup_le (fun a ha ↦ ?_) (fun c hc ↦ ?_)) (MeasurableSpace.generateFrom_le ?_)
  · exact MeasurableSpace.measurableSet_generateFrom ⟨a, Set.univ, ha, .univ, by simp⟩
  · exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, c, .univ, hc, by simp⟩
  · rintro _ ⟨a, c, ha, hc, rfl⟩
    exact (le_sup_left (b := m₂) _ ha).inter (le_sup_right (a := m₁) _ hc)

/-- Independence from `m₃` survives enlarging `m₁` by a σ-algebra `m₂` independent of `m₁ ⊔ m₃`:
on the π-system of intersections `a ∩ c`, `P(a ∩ c ∩ b) = P(c) P(a ∩ b) = P(c) P(a) P(b)`. -/
theorem indep_sup_of_indep_sup {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ m₂ m₃ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (h₃ : m₃ ≤ mΩ)
    (h13 : Indep m₁ m₃ P) (h2 : Indep m₂ (m₁ ⊔ m₃) P) : Indep (m₁ ⊔ m₂) m₃ P := by
  refine IndepSets.indep (sup_le h₁ h₂) h₃ (isPiSystem_inter_measurableSet m₁ m₂)
    (@MeasurableSpace.isPiSystem_measurableSet Ω m₃) (sup_eq_generateFrom_inter m₁ m₂)
    MeasurableSpace.generateFrom_measurableSet.symm ((IndepSets_iff _ _ _).2 ?_)
  rintro _ b ⟨a, c, ha, hc, rfl⟩ hb
  have hI := (Indep_iff _ _ _).1 h2
  rw [show a ∩ c ∩ b = c ∩ (a ∩ b) by ext; simp only [Set.mem_inter_iff]; tauto,
    hI _ _ hc ((le_sup_left (b := m₃) _ ha).inter (le_sup_right (a := m₁) _ hb)),
    (Indep_iff _ _ _).1 h13 _ _ ha hb, Set.inter_comm a c, hI _ _ hc (le_sup_left (b := m₃) _ ha),
    mul_assoc]

/-- If the increments of an adapted process are independent of the past, so is the whole path
restarted at a fixed time. The increments after `t` over finitely many times are built one at a
time: the increment over `[t + w, t + v]` is independent of `𝓕 (t + w)`, which holds `𝓕 t` and the
earlier increments (`indep_sup_of_indep_sup`); the finite families are directed and generate the
path's σ-algebra (`indep_iSup_of_monotone`). -/
theorem indep_comap_restart {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {X : ℝ≥0 → Ω → E}
    (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P) (t : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω u ↦ X (t + u) ω - X t ω) inferInstance) (𝓕 t) P := by
  have hX' (u : ℝ≥0) : Measurable (X u) := (hX u).mono (𝓕.le u) le_rfl
  -- the σ-algebra of the increments after `t` at the times of a finite set `J`
  let G : Finset ℝ≥0 → MeasurableSpace Ω := fun J ↦
    ⨆ u ∈ J, MeasurableSpace.comap (fun ω ↦ X (t + u) ω - X t ω) inferInstance
  have hGle (J : Finset ℝ≥0) : G J ≤ mΩ :=
    iSup₂_le fun _ _ ↦ ((hX' _).sub (hX' _)).comap_le
  have hGF (J : Finset ℝ≥0) : G J ≤ 𝓕 (t + J.sup id) :=
    iSup₂_le fun u hu ↦ (((hX _).mono (𝓕.mono (by gcongr; exact Finset.le_sup (f := id) hu))
      le_rfl).sub ((hX t).mono (𝓕.mono le_self_add) le_rfl)).comap_le
  have hG (J : Finset ℝ≥0) : Indep (G J) (𝓕 t) P := by
    induction J using Finset.induction_on_max with
    | empty => simpa [G] using indep_bot_left (𝓕 t)
    | insert v J hlt ih =>
      set w := J.sup id
      have hwv : w ≤ v := Finset.sup_le fun u hu ↦ (hlt u hu).le
      set D := MeasurableSpace.comap (fun ω ↦ X (t + v) ω - X (t + w) ω) inferInstance
      have hDm : Measurable[D] (fun ω ↦ X (t + v) ω - X (t + w) ω) := comap_measurable _
      have hw : Measurable[G J] fun ω ↦ X (t + w) ω - X t ω := by
        rcases J.eq_empty_or_nonempty with rfl | hne
        · simp [w]
        · obtain ⟨u, hu, hwu⟩ := Finset.exists_mem_eq_sup J hne id
          rw [show w = u from hwu]
          exact (comap_measurable _).mono
            (le_iSup₂ (f := fun u (_ : u ∈ J) ↦
              MeasurableSpace.comap (fun ω ↦ X (t + u) ω - X t ω) inferInstance) u hu) le_rfl
      have hle : G (insert v J) ≤ G J ⊔ D := by
        refine iSup₂_le fun u hu ↦ ?_
        rcases Finset.mem_insert.1 hu with rfl | hu
        · have : (fun ω ↦ X (t + u) ω - X t ω)
              = fun ω ↦ (X (t + u) ω - X (t + w) ω) + (X (t + w) ω - X t ω) := by
            funext ω; abel
          rw [this]
          exact ((hDm.mono le_sup_right le_rfl).add (hw.mono le_sup_left le_rfl)).comap_le
        · exact (le_iSup₂ (f := fun u (_ : u ∈ J) ↦
            MeasurableSpace.comap (fun ω ↦ X (t + u) ω - X t ω) inferInstance) u hu).trans
            le_sup_left
      refine indep_of_indep_of_le_left ?_ hle
      exact indep_sup_of_indep_sup (hGle J) (((hX' _).sub (hX' _)).comap_le) (𝓕.le t) ih
        (indep_of_indep_of_le_right (hind _ _ (by gcongr))
          (sup_le (hGF J) (𝓕.mono le_self_add)))
  -- the restarted path generates the directed union of the `G J`
  have hsup : MeasurableSpace.comap (fun ω u ↦ X (t + u) ω - X t ω) inferInstance
      = ⨆ J, G J := by
    rw [show (inferInstance : MeasurableSpace (ℝ≥0 → E)) = MeasurableSpace.pi from rfl,
      MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    exact iSup_eq_iSup_finset _
  rw [hsup]
  exact indep_iSup_of_monotone hG hGle (𝓕.le t) fun _ _ hJ ↦
    biSup_mono fun _ hu ↦ Finset.mem_of_subset hJ hu

/-! ### Two sources of information, and a random index -/

/-- **Independence of two pairs, regrouped.** If the pairs `(a₁, b₁)` and `(a₂, b₂)` are independent
of each other, `a₁` of `b₁` and `a₂` of `b₂`, then `(a₁, a₂)` is independent of `(b₁, b₂)`. With the
past `a` and the future `b` of two independent processes: if each has a future independent of its
past, so does the pair. -/
lemma indep_sup_sup_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {a₁ a₂ b₁ b₂ : MeasurableSpace Ω} (ha₁ : a₁ ≤ mΩ) (ha₂ : a₂ ≤ mΩ) (hb₁ : b₁ ≤ mΩ)
    (hb₂ : b₂ ≤ mΩ) (h1 : Indep a₁ b₁ P) (h2 : Indep a₂ b₂ P) (h : Indep (a₁ ⊔ b₁) (a₂ ⊔ b₂) P) :
    Indep (a₁ ⊔ a₂) (b₁ ⊔ b₂) P := by
  have h3 : Indep (b₁ ⊔ b₂) a₁ P := by
    refine indep_sup_of_indep_sup hb₁ hb₂ ha₁ h1.symm ?_
    rw [sup_comm b₁ a₁]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h.symm le_sup_right) le_rfl
  refine indep_sup_of_indep_sup ha₁ ha₂ (sup_le hb₁ hb₂) h3.symm ?_
  have h4 : Indep (b₂ ⊔ (a₁ ⊔ b₁)) a₂ P := by
    refine indep_sup_of_indep_sup hb₂ (sup_le ha₁ hb₁) ha₂ h2.symm ?_
    rw [sup_comm b₂ a₂]
    exact h
  rw [← sup_assoc, sup_comm _ b₂]
  exact h4.symm

/-- **Independence at a random index known to the past.** Let `𝒜` be the past, and let the index
`K`, with countably many values, be measurable for `𝒜`. For each `n` let `Y n` have the law `μ` and
be independent of a σ-algebra `ℋ n` which on the event `{K = n}` contains the past: `A ∩ {K = n}` is
in `ℋ n` for each `A ∈ 𝒜`. Then `Y K` has the law `μ` and is independent of the past. For
independent and identically distributed `J 0, J 1, …` and `Y n = (J n, J (n + 1), …)`, and `ℋ n`
which contains `J 0, …, J (n - 1)`, this says that the elements after the first `K` are a new copy
of the sequence. -/
theorem hasLaw_and_indep_of_random_index {Ω κ E : Type*} {𝒜 mΩ : MeasurableSpace Ω} [Countable κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure E} (h𝒜 : 𝒜 ≤ mΩ) {ℋ : κ → MeasurableSpace Ω}
    {K : Ω → κ} (hK : Measurable[𝒜] K)
    (h : ∀ n A, MeasurableSet[𝒜] A → MeasurableSet[ℋ n] (A ∩ K ⁻¹' {n}))
    {Y : κ → Ω → E} (hYm : ∀ n, Measurable (Y n)) (hY : ∀ n, HasLaw (Y n) μ P)
    (hind : ∀ n, Indep (MeasurableSpace.comap (Y n) inferInstance) (ℋ n) P) :
    HasLaw (fun ω ↦ Y (K ω) ω) μ P ∧
      Indep (MeasurableSpace.comap (fun ω ↦ Y (K ω) ω) inferInstance) 𝒜 P := by
  have hK' : Measurable K := hK.mono h𝒜 le_rfl
  have hZ : Measurable fun ω ↦ Y (K ω) ω :=
    (measurable_from_prod_countable_right (f := fun p : κ × Ω ↦ Y p.1 p.2) hYm).comp
      (hK'.prodMk measurable_id)
  have key {C : Set E} (hC : MeasurableSet C) {A : Set Ω} (hA : MeasurableSet[𝒜] A) :
      P ((fun ω ↦ Y (K ω) ω) ⁻¹' C ∩ A) = μ C * P A := by
    have hd : Pairwise (Function.onFun Disjoint fun n ↦ K ⁻¹' {n}) := fun m n hmn ↦
      Disjoint.preimage _ (Set.disjoint_singleton.2 hmn)
    have hU : ⋃ n, K ⁻¹' {n} = Set.univ := by
      ext ω
      simp
    have hsplit (B : Set Ω) (hB : MeasurableSet B) : P B = ∑' n, P (B ∩ K ⁻¹' {n}) := by
      rw [← measure_iUnion (fun m n hmn ↦ (hd hmn).mono Set.inter_subset_right
        Set.inter_subset_right) fun n ↦ hB.inter (hK' (measurableSet_singleton n)),
        ← Set.inter_iUnion, hU, Set.inter_univ]
    rw [hsplit _ ((hZ hC).inter (h𝒜 _ hA)), hsplit A (h𝒜 _ hA), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have h1 : (fun ω ↦ Y (K ω) ω) ⁻¹' C ∩ A ∩ K ⁻¹' {n} = Y n ⁻¹' C ∩ (A ∩ K ⁻¹' {n}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        exact ⟨h1, h2, rfl⟩
      · rintro ⟨h1, h2, rfl⟩
        exact ⟨⟨h1, h2⟩, rfl⟩
    rw [h1, (Indep_iff _ _ _).1 (hind n) _ _ ⟨C, hC, rfl⟩ (h n A hA), ← (hY n).map_eq,
      Measure.map_apply (hYm n) hC]
  have hlaw : HasLaw (fun ω ↦ Y (K ω) ω) μ P := ⟨hZ.aemeasurable, by
    ext C hC
    rw [Measure.map_apply hZ hC, ← Set.inter_univ (_ ⁻¹' C), key hC .univ, measure_univ, mul_one]⟩
  refine ⟨hlaw, (Indep_iff _ _ _).2 ?_⟩
  rintro _ A ⟨C, hC, rfl⟩ hA
  rw [key hC hA, ← hlaw.map_eq, Measure.map_apply hZ hC]

/-! ### Families of independent σ-algebras -/

section Families

open Set

variable {P : Measure Ω} {κ : Type*}

/-- **Independent families, joined member by member.** If the σ-algebras `a k` are independent, the
`b k` are independent, and all `a k` together are independent of all `b k` together, then the
`a k ⊔ b k` are independent. For two members this is `indep_sup_sup_of_indep`. -/
theorem iIndep_sup_of_indep_iSup {a b : κ → MeasurableSpace Ω} (ha : ∀ k, a k ≤ mΩ)
    (hb : ∀ k, b k ≤ mΩ) (h1 : iIndep a P) (h2 : iIndep b P)
    (h : Indep (⨆ k, a k) (⨆ k, b k) P) : iIndep (fun k ↦ a k ⊔ b k) P := by
  refine iIndepSets.iIndep (fun k ↦ sup_le (ha k) (hb k)) _
    (fun k ↦ isPiSystem_inter_measurableSet (a k) (b k))
    (fun k ↦ sup_eq_generateFrom_inter (a k) (b k)) ?_
  rw [iIndepSets_iff]
  intro S f hf
  choose! u v hu hv huv using hf
  have hU : MeasurableSet[⨆ k, a k] (⋂ k ∈ S, u k) :=
    @Finset.measurableSet_biInter _ _ (⨆ k, a k) _ S fun k hk ↦ le_iSup a k _ (hu k hk)
  have hV : MeasurableSet[⨆ k, b k] (⋂ k ∈ S, v k) :=
    @Finset.measurableSet_biInter _ _ (⨆ k, b k) _ S fun k hk ↦ le_iSup b k _ (hv k hk)
  have hI := (Indep_iff _ _ _).1 h
  have h3 : ⋂ k ∈ S, f k = (⋂ k ∈ S, u k) ∩ ⋂ k ∈ S, v k := by
    ext ω
    simp only [mem_inter_iff, mem_iInter, ← forall₂_and]
    exact forall₂_congr fun k hk ↦ by rw [huv k hk, mem_inter_iff]
  rw [h3, hI _ _ hU hV, h1.meas_biInter hu, h2.meas_biInter hv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [huv k hk, hI _ _ (le_iSup a k _ (hu k hk)) (le_iSup b k _ (hv k hk))]

/-- **Independent pairs, joined column by column.** If the pairs `(a k, b k)` are independent of
each other and in each pair `a k` is independent of `b k`, then all `a k` together are independent
of all `b k` together. For two pairs this is `indep_sup_sup_of_indep`. -/
theorem indep_iSup_iSup_of_iIndep [IsProbabilityMeasure P] {a b : κ → MeasurableSpace Ω}
    (ha : ∀ k, a k ≤ mΩ) (hb : ∀ k, b k ≤ mΩ) (h : iIndep (fun k ↦ a k ⊔ b k) P)
    (hab : ∀ k, Indep (a k) (b k) P) : Indep (⨆ k, a k) (⨆ k, b k) P := by
  classical
  have key (F : Finset κ) : Indep (⨆ k ∈ F, a k) (⨆ k ∈ F, b k) P := by
    induction F using Finset.induction_on with
    | empty => simpa using indep_bot_left _
    | insert k F hk ih =>
      rw [Finset.iSup_insert, Finset.iSup_insert]
      refine indep_sup_sup_of_indep (ha k) (iSup₂_le fun l _ ↦ ha l) (hb k)
        (iSup₂_le fun l _ ↦ hb l) (hab k) ih ?_
      have h1 := indep_iSup_of_disjoint (fun l ↦ sup_le (ha l) (hb l)) h (S := {k}) (T := ↑F)
        (disjoint_singleton_left.2 (by simpa using hk))
      simpa [iSup_sup_eq] using h1
  have hdir (c : κ → MeasurableSpace Ω) : Directed (· ≤ ·) fun F : Finset κ ↦ ⨆ k ∈ F, c k :=
    Monotone.directed_le fun _ _ hF ↦ biSup_mono fun _ hk ↦ Finset.mem_of_subset hF hk
  have hle {c : κ → MeasurableSpace Ω} (hc : ∀ k, c k ≤ mΩ) (F : Finset κ) : ⨆ k ∈ F, c k ≤ mΩ :=
    iSup₂_le fun k _ ↦ hc k
  rw [iSup_eq_iSup_finset a, iSup_eq_iSup_finset b]
  refine indep_iSup_of_directed_le (fun F ↦ ?_) (hle ha) (iSup_le (hle hb)) (hdir a)
  refine (indep_iSup_of_directed_le (fun F' ↦ ?_) (hle hb) (hle ha F) (hdir b)).symm
  exact (indep_of_indep_of_le_left (indep_of_indep_of_le_right (key (F ∪ F'))
    (biSup_mono fun k hk ↦ Finset.mem_union_right F hk))
      (biSup_mono fun k hk ↦ Finset.mem_union_left F' hk)).symm

/-- **Independent processes from independent increments.** Let `𝒳 k t` be what the `k`-th process
tells at time `t` and `𝒟 k s t` what its increment over `(s, t]` tells: nothing is known at the
first time, `𝒳 k t` is in the past `𝓕 t`, and the value at `s` with the increment gives the value
at `t`. If over each period the increments of the different processes are independent of each other,
and all together are independent of the past, then the processes are independent, each with all its
times. -/
theorem iIndep_iSup_of_increments {ι : Type*} [LinearOrder ι] [OrderBot ι]
    [IsProbabilityMeasure P] {𝓕 : Filtration ι mΩ} {𝒳 : κ → ι → MeasurableSpace Ω}
    {𝒟 : κ → ι → ι → MeasurableSpace Ω} (h0 : ∀ k, 𝒳 k ⊥ = ⊥) (h𝒳 : ∀ k t, 𝒳 k t ≤ 𝓕 t)
    (h𝒟 : ∀ k s t, 𝒟 k s t ≤ mΩ) (hinc : ∀ k s t, s ≤ t → 𝒳 k t ≤ 𝒳 k s ⊔ 𝒟 k s t)
    (hind : ∀ s t, s ≤ t → iIndep (fun k ↦ 𝒟 k s t) P)
    (hpast : ∀ s t, s ≤ t → Indep (⨆ k, 𝒟 k s t) (𝓕 s) P) : iIndep (fun k ↦ ⨆ t, 𝒳 k t) P := by
  -- finitely many times, added in their order
  have key (J : Finset ι) : iIndep (fun k ↦ ⨆ u ∈ J, 𝒳 k u) P := by
    induction J using Finset.induction_on_max with
    | empty =>
      simp only [Finset.notMem_empty, iSup_false, iSup_bot]
      rw [iIndep_iff]
      intro S f hf
      have h1 (k : κ) (hk : k ∈ S) : P (f k) = 0 ∨ P (f k) = 1 := by
        obtain h | h := MeasurableSpace.measurableSet_bot_iff.1 (hf k hk) <;> simp [h]
      by_cases h2 : ∃ k ∈ S, f k = ∅
      · obtain ⟨k, hk, h3⟩ := h2
        rw [Finset.prod_eq_zero hk (by simp [h3])]
        exact measure_mono_null (biInter_subset_of_mem hk) (by simp [h3])
      · push Not at h2
        have h3 (k : κ) (hk : k ∈ S) : f k = univ :=
          (MeasurableSpace.measurableSet_bot_iff.1 (hf k hk)).resolve_left (h2 k hk).ne_empty
        rw [iInter₂_congr h3, Finset.prod_congr rfl fun k hk ↦ by rw [h3 k hk]]
        simp
    | insert v J hlt ih =>
      set w := J.sup id
      have hwv : w ≤ v := Finset.sup_le fun u hu ↦ (hlt u hu).le
      have hJw (k : κ) : ⨆ u ∈ J, 𝒳 k u ≤ 𝓕 w := iSup₂_le fun u hu ↦
        (h𝒳 k u).trans (𝓕.mono (Finset.le_sup (f := id) hu))
      have hw (k : κ) : 𝒳 k w ≤ ⨆ u ∈ J, 𝒳 k u := by
        rcases J.eq_empty_or_nonempty with rfl | hne
        · simp [w, h0]
        · obtain ⟨u, hu, hwu⟩ := Finset.exists_mem_eq_sup J hne id
          rw [show w = u from hwu]
          exact le_iSup₂ (f := fun u (_ : u ∈ J) ↦ 𝒳 k u) u hu
      have h1 : iIndep (fun k ↦ (⨆ u ∈ J, 𝒳 k u) ⊔ 𝒟 k w v) P :=
        iIndep_sup_of_indep_iSup (fun k ↦ (hJw k).trans (𝓕.le w)) (fun k ↦ h𝒟 k w v) ih
          (hind w v hwv) (indep_of_indep_of_le_left (hpast w v hwv).symm (iSup_le hJw))
      refine (iIndep_iff _ _).2 fun S f hf ↦ h1.meas_biInter fun k hk ↦
        (iSup₂_le fun u hu ↦ ?_ : ⨆ u ∈ insert v J, 𝒳 k u ≤ _) _ (hf k hk)
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact (hinc k w u hwv).trans (sup_le_sup_right (hw k) _)
      · exact (le_iSup₂ (f := fun u (_ : u ∈ J) ↦ 𝒳 k u) u hu).trans le_sup_left
  -- the finite sets of times are directed
  have hmono (k : κ) : Monotone fun J : Finset ι ↦ ⨆ u ∈ J, 𝒳 k u := fun J J' hJ ↦
    biSup_mono fun u hu ↦ hJ hu
  rw [show (fun k ↦ ⨆ t, 𝒳 k t) = fun k ↦ ⨆ J : Finset ι, ⨆ u ∈ J, 𝒳 k u from
    funext fun k ↦ iSup_eq_iSup_finset _]
  refine iIndepSets.iIndep (fun k ↦ iSup_le fun J ↦ iSup₂_le fun u _ ↦ (h𝒳 k u).trans (𝓕.le u))
    (fun k ↦ ⋃ J : Finset ι, {s | MeasurableSet[⨆ u ∈ J, 𝒳 k u] s})
    (fun k ↦ isPiSystem_iUnion_of_monotone _
      (fun J ↦ @MeasurableSpace.isPiSystem_measurableSet _ (⨆ u ∈ J, 𝒳 k u))
      fun J J' hJ s hs ↦ hmono k hJ s hs) (fun k ↦ ?_) ?_
  · rw [MeasurableSpace.measurableSpace_iSup_eq]
    congr 1
    ext s
    simp
  · classical
    rw [iIndepSets_iff]
    intro S f hf
    simp only [mem_iUnion, mem_ofPred_eq] at hf
    choose! J hJ using hf
    exact (key (S.biUnion J)).meas_biInter fun k hk ↦
      hmono k (Finset.subset_biUnion_of_mem J hk) _ (hJ k hk)

end Families

end MathFinLib
