/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Init
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.PiSystem

/-!
# Measures on the arrival cone are determined by separated windows

The first `n` arrival times of a counting process form a vector in the open cone
`0 < s₀ < s₁ < ⋯ < s_{n-1}` of `Fin n → ℝ`. A finite measure on `Fin n → ℝ` is determined,
on that cone, by its values on the **separated windows**

`{s | aᵢ < sᵢ ≤ bᵢ for all i}` with `0 ≤ aᵢ < bᵢ` and `bᵢ ≤ aⱼ` for `i < j`:

these windows form a π-system whose generated σ-algebra, together with the measurable sets
outside the cone, is the Borel σ-algebra (every open set inside the cone is a countable union of
windows with rational endpoints).

The reason for this basis: the event that the arrival times fall in a separated window is the
event that a counting process has *exactly* prescribed counts at the window endpoints, which
independent increments compute; boxes whose windows overlap are not events of that kind.

## Main definitions

* `MathFin.arrivalCone`: the cone of positive, strictly increasing vectors.
* `MathFin.IsSeparated`, `MathFin.windowBox`: separated windows and the boxes they cut out.

## Main results

* `MathFin.ext_restrict_arrivalCone`: two finite measures agreeing on every separated window
  have the same restriction to the cone.
* `MathFin.ext_of_windowBox`: two probability measures, the second giving the cone mass one,
  that agree on every separated window are equal.

## References

* [Y. F. Saporito, *Stochastic Processes*][Saporito], Proposition 3.3.6

## Tags

arrival times, π-system, Poisson process, uniqueness of measures, MSC 60G55, MSC 28A25
-/

@[expose] public section

namespace MathFin

open MeasureTheory Set

variable {n : ℕ}

/-- **The arrival cone**: the vectors `s₀ < s₁ < ⋯ < s_{n-1}` of positive reals, the values the
first `n` arrival times of a counting process take when no two arrivals coincide. -/
def arrivalCone (n : ℕ) : Set (Fin n → ℝ) := {s | (∀ i, 0 < s i) ∧ StrictMono s}

/-- **Separated windows** `(aᵢ, bᵢ]`: non-empty, starting at or after `0`, and each ending
before the next begins (`bᵢ ≤ aⱼ` for `i < j`). -/
def IsSeparated (a b : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∀ i, a i < b i) ∧ ∀ i j, i < j → b i ≤ a j

/-- **The box of a family of windows**: the vectors whose `i`-th coordinate lies in `(aᵢ, bᵢ]`. -/
def windowBox (a b : Fin n → ℝ) : Set (Fin n → ℝ) := {s | ∀ i, a i < s i ∧ s i ≤ b i}

lemma windowBox_eq_pi (a b : Fin n → ℝ) :
    windowBox a b = Set.univ.pi fun i ↦ Ioc (a i) (b i) := by
  ext s
  simp [windowBox, Set.mem_univ_pi]

lemma measurableSet_windowBox (a b : Fin n → ℝ) : MeasurableSet (windowBox a b) := by
  rw [windowBox_eq_pi]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_Ioc

/-- A box of separated windows lies in the arrival cone. -/
lemma windowBox_subset_arrivalCone {a b : Fin n → ℝ} (h : IsSeparated a b) :
    windowBox a b ⊆ arrivalCone n := fun s hs ↦
  ⟨fun i ↦ (h.1 i).trans_lt (hs i).1,
    fun i j hij ↦ ((hs i).2.trans (h.2.2 i j hij)).trans_lt (hs j).1⟩

/-- The boxes of separated windows with rational endpoints: a countable family. -/
def ratBoxes (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {B | ∃ a b : Fin n → ℚ, IsSeparated (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) ∧
    B = windowBox (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ))}

lemma countable_ratBoxes : (ratBoxes n).Countable := by
  have h : ratBoxes n ⊆ Set.range (fun p : (Fin n → ℚ) × (Fin n → ℚ) ↦
      windowBox (fun i ↦ (p.1 i : ℝ)) (fun i ↦ (p.2 i : ℝ))) := by
    rintro B ⟨a, b, -, rfl⟩
    exact ⟨(a, b), rfl⟩
  exact (Set.countable_range _).mono h

/-- **Every point of the cone has a rational separated box around it** inside any open
neighbourhood. -/
lemma exists_ratBox {U : Set (Fin n → ℝ)} (hU : IsOpen U) {x : Fin n → ℝ}
    (hx : x ∈ arrivalCone n) (hxU : x ∈ U) :
    ∃ B ∈ ratBoxes n, x ∈ B ∧ B ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  have h : ∀ᶠ δ in nhds (0 : ℝ), δ < ε ∧ (∀ i, δ < x i) ∧
      ∀ i j, i < j → 2 * δ < x j - x i := by
    refine (eventually_lt_nhds hε).and
      ((Filter.eventually_all.2 fun i ↦ eventually_lt_nhds (hx.1 i)).and
        (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ ?_))
    by_cases hij : i < j
    · have hpos : 0 < x j - x i := sub_pos.2 (hx.2 hij)
      exact (eventually_lt_nhds (half_pos hpos)).mono fun δ hδ _ ↦ by linarith
    · exact Filter.Eventually.of_forall fun δ h ↦ absurd h hij
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ < ε ∧ (∀ i, δ < x i) ∧
      ∀ i j, i < j → 2 * δ < x j - x i := h.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδε, hδx, hδg⟩, hδpos⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδpos
  choose a ha using fun i ↦ exists_rat_btwn (show x i - δ < x i by linarith)
  choose b hb using fun i ↦ exists_rat_btwn (show x i < x i + δ by linarith)
  have hsep : IsSeparated (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have := (ha i).1
      have := hδx i
      show (0 : ℝ) ≤ a i
      linarith
    · show (a i : ℝ) < b i
      linarith [(ha i).2, (hb i).1]
    · show (b i : ℝ) ≤ a j
      linarith [(hb i).2, (ha j).1, hδg i j hij]
  refine ⟨windowBox (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)), ⟨a, b, hsep, rfl⟩,
    fun i ↦ ⟨(ha i).2, (hb i).1.le⟩, fun s hs ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  obtain ⟨h1, h2⟩ := hs i
  have h1' : (a i : ℝ) < s i := h1
  have h2' : s i ≤ b i := h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(ha i).1, (hb i).2]

/-- The cone is the union of the rational boxes it contains. -/
lemma sUnion_ratBoxes : ⋃₀ ratBoxes n = arrivalCone n := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro x ⟨B, ⟨a, b, hsep, rfl⟩, hx⟩
    exact windowBox_subset_arrivalCone hsep hx
  · obtain ⟨B, hB, hxB, -⟩ := exists_ratBox isOpen_univ hx (mem_univ x)
    exact ⟨B, hB, hxB⟩

lemma measurableSet_arrivalCone : MeasurableSet (arrivalCone n) := by
  rw [← sUnion_ratBoxes]
  refine MeasurableSet.sUnion countable_ratBoxes ?_
  rintro B ⟨a, b, -, rfl⟩
  exact measurableSet_windowBox _ _

/-- **The π-system**: boxes of separated windows, and the measurable sets outside the cone. -/
def boxSystem (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {B | ∃ a b, IsSeparated a b ∧ B = windowBox a b} ∪
    {A | MeasurableSet A ∧ Disjoint A (arrivalCone n)}

lemma ratBoxes_subset_boxSystem : ratBoxes n ⊆ boxSystem n := by
  rintro B ⟨a, b, hsep, rfl⟩
  exact Or.inl ⟨_, _, hsep, rfl⟩

lemma isPiSystem_boxSystem : IsPiSystem (boxSystem n) := by
  rintro s (⟨a, b, hab, rfl⟩ | ⟨hs, hsd⟩) t (⟨a', b', hab', rfl⟩ | ⟨ht, htd⟩) hne
  · obtain ⟨x, hx1, hx2⟩ := hne
    refine Or.inl ⟨fun i ↦ max (a i) (a' i), fun i ↦ min (b i) (b' i), ⟨fun i ↦ ?_, fun i ↦ ?_,
      fun i j hij ↦ ?_⟩, ?_⟩
    · exact le_max_of_le_left (hab.1 i)
    · exact max_lt (lt_min (hab.2.1 i) (lt_of_lt_of_le (hx1 i).1 (hx2 i).2))
        (lt_min (lt_of_lt_of_le (hx2 i).1 (hx1 i).2) (hab'.2.1 i))
    · exact (min_le_left _ _).trans ((hab.2.2 i j hij).trans (le_max_left _ _))
    · ext s
      constructor
      · rintro ⟨h1, h2⟩ i
        exact ⟨max_lt (h1 i).1 (h2 i).1, le_min (h1 i).2 (h2 i).2⟩
      · intro h
        exact ⟨fun i ↦ ⟨(max_lt_iff.1 (h i).1).1, (le_min_iff.1 (h i).2).1⟩,
          fun i ↦ ⟨(max_lt_iff.1 (h i).1).2, (le_min_iff.1 (h i).2).2⟩⟩
  · obtain ⟨x, hx1, hx2⟩ := hne
    exact (Set.disjoint_left.1 htd hx2 (windowBox_subset_arrivalCone hab hx1)).elim
  · obtain ⟨x, hx1, hx2⟩ := hne
    exact (Set.disjoint_left.1 hsd hx1 (windowBox_subset_arrivalCone hab' hx2)).elim
  · exact Or.inr ⟨hs.inter ht, hsd.mono_left Set.inter_subset_left⟩

/-- The boxes of separated windows, with the measurable sets outside the cone, generate the Borel
σ-algebra of `Fin n → ℝ`. -/
lemma borel_eq_generateFrom_boxSystem :
    (inferInstance : MeasurableSpace (Fin n → ℝ)) =
      MeasurableSpace.generateFrom (boxSystem n) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine (BorelSpace.measurable_eq (α := Fin n → ℝ)).le.trans
      (MeasurableSpace.generateFrom_le fun U hU ↦ ?_)
    have hU : IsOpen U := hU
    have hm : MeasurableSet U := hU.measurableSet
    have h1 : MeasurableSet[MeasurableSpace.generateFrom (boxSystem n)] (U ∩ arrivalCone n) := by
      have hsub : U ∩ arrivalCone n = ⋃₀ {B | B ∈ ratBoxes n ∧ B ⊆ U} := by
        refine Subset.antisymm ?_ ?_
        · rintro x ⟨hxU, hxC⟩
          obtain ⟨B, hB, hxB, hBU⟩ := exists_ratBox hU hxC hxU
          exact ⟨B, ⟨hB, hBU⟩, hxB⟩
        · rintro x ⟨B, ⟨⟨a, b, hsep, rfl⟩, hBU⟩, hxB⟩
          exact ⟨hBU hxB, windowBox_subset_arrivalCone hsep hxB⟩
      rw [hsub]
      refine MeasurableSet.sUnion (countable_ratBoxes.mono fun B hB ↦ hB.1) ?_
      intro B hB
      exact MeasurableSpace.measurableSet_generateFrom (ratBoxes_subset_boxSystem hB.1)
    have h2 : MeasurableSet[MeasurableSpace.generateFrom (boxSystem n)] (U \ arrivalCone n) :=
      MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨hm.diff measurableSet_arrivalCone, Set.disjoint_sdiff_left⟩)
    rw [← Set.inter_union_diff U (arrivalCone n)]
    exact h1.union h2
  · rintro B (⟨a, b, -, rfl⟩ | ⟨hB, -⟩)
    · exact measurableSet_windowBox a b
    · exact hB

/-- **Two finite measures that agree on every separated window agree on the arrival cone.** -/
theorem ext_restrict_arrivalCone {ν₁ ν₂ : Measure (Fin n → ℝ)} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂]
    (h : ∀ a b, IsSeparated a b → ν₁ (windowBox a b) = ν₂ (windowBox a b)) :
    ν₁.restrict (arrivalCone n) = ν₂.restrict (arrivalCone n) := by
  refine Measure.ext_of_generateFrom_of_cover_subset (S := boxSystem n)
    (T := insert (arrivalCone n)ᶜ (ratBoxes n)) borel_eq_generateFrom_boxSystem
    isPiSystem_boxSystem ?_ (countable_ratBoxes.insert _) ?_ (fun s _ ↦ measure_ne_top _ _) ?_
  · rintro B (rfl | hB)
    · exact Or.inr ⟨measurableSet_arrivalCone.compl, disjoint_compl_left⟩
    · exact ratBoxes_subset_boxSystem hB
  · rw [Set.sUnion_insert, sUnion_ratBoxes, Set.compl_union_self]
  · rintro s (⟨a, b, hab, rfl⟩ | ⟨hs, hsd⟩)
    · rw [Measure.restrict_apply (measurableSet_windowBox a b),
        Measure.restrict_apply (measurableSet_windowBox a b),
        Set.inter_eq_left.2 (windowBox_subset_arrivalCone hab)]
      exact h a b hab
    · rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
        Set.disjoint_iff_inter_eq_empty.1 hsd, measure_empty, measure_empty]

/-- **Uniqueness from separated windows.** Two probability measures on `Fin n → ℝ` that agree on
every separated window are equal as soon as the second puts all its mass in the arrival cone. -/
theorem ext_of_windowBox {ν₁ ν₂ : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hC : ν₂ (arrivalCone n) = 1)
    (h : ∀ a b, IsSeparated a b → ν₁ (windowBox a b) = ν₂ (windowBox a b)) : ν₁ = ν₂ := by
  have hr := ext_restrict_arrivalCone h
  have h1 : ν₁ (arrivalCone n) = 1 := by
    have := congrArg (fun ρ : Measure (Fin n → ℝ) ↦ ρ univ) hr
    simpa [Measure.restrict_apply_univ, hC] using this
  have hN₁ : ν₁ (arrivalCone n)ᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_arrivalCone).2 h1
  have hN₂ : ν₂ (arrivalCone n)ᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_arrivalCone).2 hC
  have ha₁ : ∀ᵐ x ∂ν₁, x ∈ arrivalCone n := by
    rw [ae_iff]
    exact hN₁
  have ha₂ : ∀ᵐ x ∂ν₂, x ∈ arrivalCone n := by
    rw [ae_iff]
    exact hN₂
  rw [← Measure.restrict_eq_self_of_ae_mem ha₁, ← Measure.restrict_eq_self_of_ae_mem ha₂, hr]

end MathFin
