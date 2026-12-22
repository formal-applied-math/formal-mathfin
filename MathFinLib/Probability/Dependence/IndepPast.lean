/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Process.Adapted

/-!
# Independence from the past gives independent increments

A process adapted to a filtration `𝓕` whose increments are each independent of the past has
independent increments in Mathlib's sense. The step underneath is a statement about sequences:
if `Dₖ` is measurable for `𝒢ₖ₊₁` and independent of `𝒢ₖ`, along a monotone family `𝒢`, then
`(Dₖ)` is an independent family. On a finite subfamily, the largest index is independent of the
others, which are all measurable for its σ-algebra, so the product formula peels it off.

The Girsanov `Q`-Brownian motion (`Brownian/ExpMartingaleQBrownian.lean`) and the jump-diffusion
process (`Models/Jumps/JumpDiffusionProcess.lean`) both get `HasIndepIncrements` this way.

## Main results

* `MathFinLib.iIndepFun_of_indep_past`: sequential independence from a monotone family of
  σ-algebras gives joint independence.
* `MathFinLib.hasIndepIncrements_of_indep_past`: adapted to a `Filtration`, with each increment
  independent of the past, gives `HasIndepIncrements`.
* `MathFinLib.indep_increment_natural`: conversely, independent increments from `0` make each
  increment independent of the natural filtration.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §2.1 (independent increments relative to a filtration)

## Tags

independent increments, independence of the past, filtration, MSC 60G51
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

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

end MathFinLib
