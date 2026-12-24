/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.StopLoss
public import MathFinLib.Pricing.FTAP.FatouSeparation

/-!
# The closed cone of bounded claims

A simple terminal value gives a constant sequence of hedges. Going in the
opposite direction, cap each approximating payoff by the claim. The truncated
payoffs have a common lower bound and converge to the claim.

For the converse, the common-bound argument for continuous processes and the
selection theorem by switching show that coverage is preserved by every
step in the Fatou closure. This gives weak-star closedness of the dominated
cone without assuming it.

## Main definitions

* `terminalSpace` collects the terminal gains represented in `L∞`.
* `coveredCone` consists of bounded claims dominated by admissible limits.

## Main results

* `IsStableProcessSpace.covered_of_fatouClosure` turns iterated terminal limits into covers.
* `IsStableProcessSpace.coveredCone_eq_weakStarClosure` identifies the covered claims
  with the weak-star closure of the lower cone under absence of covered events.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of
  the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 2–3
* [F. Delbaen, *Monetary Utility Functions*][Delbaen2011], Section 2.6

## Tags

weak-star closure, terminal gain, admissible trading, JEL G13, MSC 60G44
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω I : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrderBot I]
    [OrderTop I] {𝓕 : Filtration I m} {P Q : Measure Ω}
    {G : Submodule ℝ (I → Ω → ℝ)} {f : Lp ℝ ∞ P}

/-- The subspace of bounded terminal values realized by the process space. -/
noncomputable def terminalSpace (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) : Submodule ℝ (Lp ℝ ∞ P) where
  carrier := {x | ∃ Y ∈ G, x =ᵐ[P] Y ⊤}
  zero_mem' := ⟨0, G.zero_mem, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro x y ⟨X, hX, hx⟩ ⟨Y, hY, hy⟩
    exact ⟨_, G.add_mem hX hY, (Lp.coeFn_add x y).trans (hx.add hy)⟩
  smul_mem' := by
    rintro c x ⟨X, hX, hx⟩
    refine ⟨_, G.smul_mem c hX, (Lp.coeFn_smul c x).trans ?_⟩
    filter_upwards [hx] with ω hω
    simp only [Pi.smul_apply, hω]

/-- Bounded claims covered by admissible limits. -/
def coveredCone (𝓕 : Filtration I m) (P : Measure Ω)
    (G : Submodule ℝ (I → Ω → ℝ)) : Set (Lp ℝ ∞ P) :=
  {x | Covered 𝓕 P G x}

variable [TopologicalSpace I]

namespace IsStableProcessSpace

/-- A claim dominated by a single elementary process is covered. -/
lemma covered_of_le (hg : IsStableProcessSpace 𝓕 G) {X : I → Ω → ℝ}
    (hx : X ∈ G) {g : Ω → ℝ} (hle : g ≤ᵐ[P] X ⊤) : Covered 𝓕 P G g := by
  obtain ⟨C, hc⟩ := hg.bound _ hx
  refine ⟨fun _ ↦ X, -C, fun _ ↦ hx, fun _ ↦ ae_of_all _ fun ω t ↦ ?_, ?_, ?_, ?_⟩
  · exact (abs_le.mp (hc t ω)).1
  · intro ε hε δ hδ
    refine ⟨0, fun _ _ _ _ ↦ ?_⟩
    simpa [hε.not_ge] using hδ
  · intro ε hε δ hδ
    refine ⟨0, fun _ _ _ _ u _ H _ _ n ↦ ?_⟩
    simpa [gridTransform_eq_sum, hε.not_ge] using hδ
  · filter_upwards [hle] with ω hω
    exact fun _ h ↦ Eventually.of_forall fun _ ↦ (sub_le_self _ h.le).trans hω

/-- Every simple process has a representative in the bounded terminal space. -/
lemma terminal_repr (hg : IsStableProcessSpace 𝓕 G) (P : Measure Ω)
    {X : I → Ω → ℝ} (hx : X ∈ G) :
    ∃ x ∈ terminalSpace P G, x =ᵐ[P] X ⊤ := by
  obtain ⟨C, hc⟩ := hg.bound _ hx
  have hm : MemLp (X ⊤) ∞ P :=
    memLp_top_of_bound (hg.measurable hx ⊤).aestronglyMeasurable C (ae_of_all _ (hc _))
  exact ⟨_, ⟨X, hx, hm.coeFn_toLp⟩, hm.coeFn_toLp⟩

/-- A law integrating each element of the terminal space to zero prices the
actual coordinates, independently of the chosen representatives. -/
lemma integral_terminal_eq_zero (hg : IsStableProcessSpace 𝓕 G) (hqp : Q ≪ P)
    (hQ : ∀ g ∈ terminalSpace P G, ∫ ω, g ω ∂Q = 0) {X : I → Ω → ℝ} (hX : X ∈ G) :
    ∫ ω, X ⊤ ω ∂Q = 0 := by
  obtain ⟨f, hf, he⟩ := hg.terminal_repr P hX
  exact (integral_congr_ae (hqp.ae_le he)).symm.trans (hQ f hf)

/-- Holding a position on an event from `s` to `t` realizes its indicated
increment as a terminal gain. -/
lemma exists_gain_indicator (hg : IsStableProcessSpace 𝓕 G)
    {Y : I → Ω → ℝ} (hy : Y ∈ G) {s t : I} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∃ X ∈ G, X ⊤ = A.indicator (fun ω ↦ Y t ω - Y s ω) := by
  let H := A.indicator (fun _ ↦ (1 : ℝ))
  have hm : Measurable[𝓕 s] H := measurable_const.indicator hA
  have hb : ∃ C, ∀ ω, ‖H ω‖ ≤ C := by
    refine ⟨1, fun ω ↦ ?_⟩
    by_cases h : ω ∈ A <;> simp [H, h]
  refine ⟨_, hg.step hy hst hm hb, ?_⟩
  ext ω
  by_cases h : ω ∈ A <;> simp [H, h]

/-- Every elementary portfolio is a martingale under a law annihilating the
terminal space. Test by buying on an event between two dates. -/
lemma martingale_of_integral_eq_zero [IsProbabilityMeasure Q]
    (hg : IsStableProcessSpace 𝓕 G) (hqp : Q ≪ P)
    (hQ : ∀ x ∈ terminalSpace P G, ∫ ω, x ω ∂Q = 0)
    {Y : I → Ω → ℝ} (hy : Y ∈ G) : Martingale Y 𝓕 Q := by
  obtain ⟨C, hC⟩ := hg.bound _ hy
  have hi (t : I) : Integrable (Y t) Q :=
    Integrable.of_bound (hg.measurable hy t).aestronglyMeasurable C (ae_of_all _ (hC t))
  refine martingale_iff_setIntegral_eq.mpr ⟨hg.adapted _ hy, hi, fun s t hst A hA ↦ ?_⟩
  obtain ⟨X, hx, heq⟩ := hg.exists_gain_indicator hy hst hA
  have he := hg.integral_terminal_eq_zero hqp hQ hx
  rw [heq, integral_indicator (𝓕.le s _ hA), integral_sub (hi t).integrableOn
    (hi s).integrableOn, sub_eq_zero] at he
  exact he.symm

variable [IsProbabilityMeasure P]

/-- Truncating the approximants above at the claim gives a single lower-bounded
almost sure limit in the terminal cone. -/
theorem fatouClosure_of_covered (hg : IsStableProcessSpace 𝓕 G)
    (h : f ∈ coveredCone 𝓕 P G) :
    Lp.FatouClosure {x | ∃ g ∈ terminalSpace P G, x ≤ g} f := by
  obtain ⟨Y, b, hy, hb, _, _, he⟩ := Covered.uniform_limit h
  choose v hv hv' using fun n ↦ hg.terminal_repr P (hy n)
  refine .limit (u := fun n ↦ v n ⊓ f) (b := min b (-‖f‖))
    (fun n ↦ .base ⟨v n, hv n, inf_le_left⟩) ?_ ?_
  · intro n
    have hf := Lp.ae_le_norm_top f
    filter_upwards [hb n, hv' n, hf, Lp.coeFn_inf (v n) f] with ω hω hw hl hi
    rw [hi, Pi.inf_apply, hw]
    exact min_le_min (hω ⊤) (abs_le.mp hl).1
  · filter_upwards [he, ae_all_iff.mpr hv', ae_all_iff.mpr fun n ↦ Lp.coeFn_inf (v n) f]
      with ω ⟨y, hy', hle⟩ hw hi
    have ht := (hy'.tendsto_at ⊤).min (tendsto_const_nhds (x := f ω))
    rw [min_eq_right hle] at ht
    simpa only [hi, Pi.inf_apply, hw] using ht

variable [OrderTopology I] [SecondCountableTopology I] [DenselyOrdered I]

/-- Coverage passes to almost sure limits along a sequence of claims with a
common lower bound. The limit may be unbounded above. -/
theorem covered_of_tendsto (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (PointedCone.ofSubmodule (G.map (LinearMap.proj ⊤))))
    (hna : NoCoveredEvent 𝓕 P G)
    {u : ℕ → Ω → ℝ} {f : Ω → ℝ} {b : ℝ}
    (hm : ∀ n, Measurable (u n)) (hf : Measurable f)
    (hu : ∀ n, Covered 𝓕 P G (u n)) (hb : ∀ n, ∀ᵐ ω ∂P, b ≤ u n ω)
    (he : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) :
    Covered 𝓕 P G f := by
  let a := |b| + 2
  have ha : 0 < a := by unfold a; positivity
  have hab : -a < b - 1 := by unfold a; linarith only [neg_abs_le b]
  refine covered_of_candidates hg ht ha fun r hr ↦ ?_
  have hr' := half_pos hr
  have he' : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ {ω | u n ω < f ω - r / 2} := by
    filter_upwards [he] with ω hω
    filter_upwards [hω.eventually (le_mem_nhds (sub_lt_self _ hr'))] with n hn
    exact not_lt.mpr hn
  obtain ⟨n, hn⟩ := (eventually_small_probability (fun n ↦ measurableSet_lt
    (hm n)
    (hf.sub measurable_const)) he' hr').exists
  obtain ⟨X, hx⟩ := hg.candidate_of_covered ht hna (hm n) (hb n) (hu n) ha hab hr'
  refine ⟨X, hx.mem, hx.lower, ?_⟩
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hn hx.shortfall).trans_eq (add_halves r)))
  intro ω hω
  change X ⊤ ω < f ω - r at hω
  change u n ω < f ω - r / 2 ∨ X ⊤ ω < u n ω - r / 2
  exact or_iff_not_imp_left.mpr fun h ↦ by linarith

/-- Coverage is stable under arbitrary iterations of lower-bounded limits,
provided that a unit event cannot be covered for free and a unit profit at
vanishing risk has vanishing probability. -/
theorem covered_of_fatouClosure (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (PointedCone.ofSubmodule (G.map (LinearMap.proj ⊤))))
    (hna : NoCoveredEvent 𝓕 P G)
    (h : Lp.FatouClosure {x | ∃ g ∈ terminalSpace P G, x ≤ g} f) :
    f ∈ coveredCone 𝓕 P G := by
  induction h with
  | @base f hf =>
    obtain ⟨g, ⟨X, hx, he⟩, hle⟩ := hf
    exact hg.covered_of_le hx (((Lp.coeFn_le _ _).mpr hle).trans_eq he)
  | @limit u f b _ hb he ih =>
    exact hg.covered_of_tendsto ht hna (u := fun n ↦ u n)
      (fun n ↦ (Lp.stronglyMeasurable (u n)).measurable)
      (Lp.stronglyMeasurable f).measurable ih hb he

/-- Exact closedness, with the weak-star topology for bounded claims paired with
integrable random variables. -/
theorem coveredCone_eq_weakStarClosure (hg : IsStableProcessSpace 𝓕 G)
    (ht : Payoff.NoSmallLoss P (PointedCone.ofSubmodule (G.map (LinearMap.proj ⊤))))
    (hna : NoCoveredEvent 𝓕 P G) :
    coveredCone 𝓕 P G = Lp.weakStarClosure {x | ∃ g ∈ terminalSpace P G, x ≤ g} := by
  ext f
  rw [← Lp.fatouClosure_lower_iff]
  exact ⟨hg.fatouClosure_of_covered, hg.covered_of_fatouClosure ht hna⟩

end IsStableProcessSpace

end ProbabilityTheory
