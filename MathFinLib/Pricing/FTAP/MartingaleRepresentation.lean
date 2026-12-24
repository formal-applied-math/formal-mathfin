/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.DalangMortonWillinger
public import MathFinLib.Probability.Analysis.FiniteSpanning
import MathFinLib.Probability.Analysis.SeparatingMoments
import MathFinLib.Probability.Discrete.MartingalePerturbation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# The second fundamental theorem on a general probability space

Over a finite number of dates a unique equivalent martingale measure forces every measurable
real claim to be replicable with bounded predictable positions and initial cash. Neither
finiteness of the sample space nor integrability of the price under the reference measure
is required. The claim can use all the information on which the measures are compared.
In an arbitrage-free market, agreement on terminal events corresponds to `IsCompleteMarket`.
Agreement on all ambient events gives replication even outside the terminal filtration.

At each date, cash and trades in the basis directions weighted by earlier signals separate the
bounded observables. Otherwise a bounded perturbation of the martingale law would preserve the
martingale identities. Reconstructing the observables from these moments gives both the trades
and the next family of signals. Counting the positions gives a bound on the support of any
observable. A real claim therefore agrees almost surely with a bounded one.

## Main definitions

* `Representation.Signals` is a finite spanning family of bounded observations at a given date.
* `Representation.Positions` indexes cash and the elementary trades `Representation.elementary`.

## Main results

* `encard_support_map_le_of_existsUnique_isEMM` bounds the support of any observable law by
  `(d + 1) ^ T` for `d` risky assets over `T` periods.
* `exists_replicatingStrategy_of_existsUnique_isEMM` represents every measurable real claim
  by a constant and a member of `tradedGains`.
* `IsEMM.exists_gain_of_isCompleteMarket` gives integrability and replication at the expectation.
* `noArbitrage_and_isCompleteMarket_iff_existsUnique_isEMM` combines this with the
  Dalang–Morton–Willinger theorem under full terminal information. The version for
  arbitrary terminal information is `noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM`.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance*][FollmerSchied], Chapter 5
* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]

## Tags

martingale representation, completeness, second fundamental theorem of asset pricing,
equivalent martingale measure, finite support, JEL G13, MSC 91G20, MSC 60G42
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Module
open scoped InnerProductSpace

variable {Ω F : Type*} {I m0 : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {𝓕 : Filtration ℕ m0} {P : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}

/-- A finite portfolio of bounded predictable trades with initial capitals is financed by
the same linear combination of the capitals. The positions remain uniformly bounded. -/
theorem exists_cash_and_gain_finset_sum {ι : Type*} {X : ι → Ω → ℝ}
    (hx : ∀ i, ∃ x : ℝ, ∃ G ∈ tradedGains 𝓕 S T, ∀ ω, X i ω = x + G ω)
    (a : ι → ℝ) (s : Finset ι) :
    ∃ x : ℝ, ∃ G ∈ tradedGains 𝓕 S T, ∀ ω, ∑ i ∈ s, a i * X i ω = x + G ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, _, martingaleTransform_mem_tradedGains (φ := 0) (fun _ _ ↦ stronglyMeasurable_zero)
      ⟨0, fun _ _ _ ↦ by simp⟩, fun ω ↦ by simp [martingaleTransform]⟩
  | @insert i s hi ih =>
    obtain ⟨c, _, ⟨φ, hφ, ⟨C, hC⟩, rfl⟩, he⟩ := hx i
    obtain ⟨d, _, ⟨ψ, hψ, ⟨D, hD⟩, rfl⟩, hf⟩ := ih
    refine ⟨a i * c + d, _, martingaleTransform_mem_tradedGains (φ := a i • φ + ψ)
      (fun t ht ↦ ((hφ t ht).const_smul (a i)).add (hψ t ht)) ⟨‖a i‖ * C + D, ?_⟩, ?_⟩
    · intro n hn ω
      refine (norm_add_le _ _).trans (add_le_add ?_ (hD n hn ω))
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC n hn ω) (norm_nonneg _)
    · intro ω
      rw [Finset.sum_insert hi, he, hf, mul_add, add_add_add_comm]
      simp only [martingaleTransform, Pi.add_apply, Pi.smul_apply, inner_add_left,
        real_inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]

namespace Representation

/-- A possibly redundant finite family spanning the bounded observables modulo null sets. -/
structure Signals (P : @Measure Ω m0) (m : MeasurableSpace Ω) where
  /-- The index of the family. -/
  ι : Type
  /-- The family is finite. -/
  [fin : Fintype ι]
  /-- The observables of the family. -/
  f : ι → Ω → ℝ
  good : ∀ i, StronglyMeasurable[m] (f i) ∧ ∃ C : ℝ, ∀ ω, ‖f i ω‖ ≤ C
  span : ∀ y : Ω → ℝ, StronglyMeasurable[m] y → (∃ C : ℝ, ∀ ω, ‖y ω‖ ≤ C) →
    ∃ a : ι → ℝ, y =ᵐ[P] fun ω ↦ ∑ i, a i * f i ω

attribute [local instance] Signals.fin

variable {n : ℕ} (G : ∀ s : Fin n, Signals P (𝓕 s))
    {J : Type} (b : Basis J ℝ F)

/-- One cash position and one trade per date, signal and coordinate. -/
abbrev Positions (J : Type) := Option (Σ s : Fin n, (G s).ι × J)

/-- A unit of cash or one basis exposure scaled by an observable signal. -/
noncomputable def elementary (S : ℕ → Ω → F) : Positions G J → Ω → ℝ
  | none => fun _ ↦ 1
  | some ⟨s, i, j⟩ => fun ω ↦ (G s).f i ω * ⟪b j, S (s.val + 1) ω - S s ω⟫_ℝ

/-- Each elementary position is cash or a bounded predictable one-period trade. -/
theorem elementary_mem (hn : n ≤ T) (u : Positions G J) :
    ∃ x : ℝ, ∃ g ∈ tradedGains 𝓕 S T, ∀ ω, elementary G b S u ω = x + g ω := by
  rcases u with _ | ⟨s, i, j⟩
  · exact ⟨1, _, martingaleTransform_mem_tradedGains (φ := 0) (fun _ _ ↦ stronglyMeasurable_zero)
      ⟨0, fun _ _ _ ↦ by simp⟩, fun ω ↦ by simp [elementary, martingaleTransform]⟩
  obtain ⟨hi, C, hC⟩ := (G s).good i
  let θ (ω : Ω) := (G s).f i ω • b j
  have hθ : StronglyMeasurable[𝓕 s] θ := hi.smul stronglyMeasurable_const
  have hb : ∀ ω, ‖θ ω‖ ≤ max (C * ‖b j‖) 0 := by
    intro ω
    unfold θ
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)).trans (le_max_left _ _)
  refine ⟨0, _, martingaleTransform_mem_tradedGains (φ := singleStrategy s θ)
    (singleStrategy_predictable hθ)
    ⟨_, fun t _ ω ↦ norm_singleStrategy_le (le_max_right _ _) hb t ω⟩, fun ω ↦ ?_⟩
  rw [martingaleTransform_singleStrategy S (s.isLt.trans_le hn)]
  simp [elementary, θ, real_inner_smul_left]

variable [IsProbabilityMeasure P] [CompleteSpace F]

theorem integrable_elementary (hM : Martingale S 𝓕 P) (u : Positions G J) :
    Integrable (elementary G b S u) P := by
  rcases u with _ | ⟨s, i, j⟩
  · exact integrable_const _
  obtain ⟨hi, C, hC⟩ := (G s).good i
  have hΔ : Integrable (S (s.val + 1) - S s) P := (hM.integrable _).sub (hM.integrable _)
  exact (hΔ.const_inner (𝕜 := ℝ) (b j)).bdd_mul
    (hi.mono (𝓕.le s)).aestronglyMeasurable (ae_of_all _ hC)

omit [IsProbabilityMeasure P] [CompleteSpace F] in
theorem measurable_elementary {m : MeasurableSpace Ω} (hle : ∀ t < n, 𝓕 (t + 1) ≤ m)
    (hM : Martingale S 𝓕 P) (u : Positions G J) :
    StronglyMeasurable[m] (elementary G b S u) := by
  rcases u with _ | ⟨s, i, j⟩
  · exact stronglyMeasurable_const
  have hs := hle _ s.isLt
  have hs' := (𝓕.mono s.val.le_succ).trans hs
  exact ((G s).good i).1.mono hs' |>.mul
    (stronglyMeasurable_const.inner (((hM.1 _).mono hs).sub ((hM.1 _).mono hs')))

/-- Earlier increments are tested by elementary trades. Substitute the signal expansion
of the indicator, then check vector equality on a basis. -/
theorem setIntegral_smul_increment_eq_zero {z : Ω → ℝ} (hz : StronglyMeasurable z)
    (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C)
    (hM : Martingale S 𝓕 P) (he : ∀ u, ∫ ω, z ω * elementary G b S u ω ∂P = 0)
    (s : Fin n) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    (∫ ω in A, z ω • (S (s.val + 1) ω - S s ω) ∂P) = 0 := by
  obtain ⟨C, hC⟩ := hb
  have hΔ : Integrable (S (s.val + 1) - S s) P := (hM.integrable _).sub (hM.integrable _)
  have hi := hΔ.bdd_smul C hz.aestronglyMeasurable (ae_of_all _ hC)
  obtain ⟨a, ha⟩ := (G s).span (A.indicator (fun _ ↦ 1)) (stronglyMeasurable_const.indicator hA)
    ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]⟩
  apply InnerProductSpace.ext_inner_left_basis b
  intro j
  let g (i : (G s).ι) (ω : Ω) := z ω * elementary G b S (some ⟨s, i, j⟩) ω
  have hg (i) : Integrable (g i) P :=
    (integrable_elementary G b hM _).bdd_mul hz.aestronglyMeasurable (ae_of_all _ hC)
  change ⟪b j, ∫ ω in A, (z • (S (s.val + 1) - S s)) ω ∂P⟫_ℝ = _
  rw [inner_zero_right, ← integral_inner (𝕜 := ℝ) hi.integrableOn,
    ← integral_indicator (𝓕.le s _ hA)]
  have hsum : (∫ ω, ∑ i, a i * g i ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hg i).const_mul (a i))]
    exact Finset.sum_eq_zero fun i _ ↦ (integral_const_mul _ _).trans
      (by rw [show (∫ ω, g i ω ∂P) = 0 from he _, mul_zero])
  refine Eq.trans (integral_congr_ae ?_) hsum
  filter_upwards [ha] with ω hω
  have haux : A.indicator (fun x ↦ ⟪b j, (z • (S (s.val + 1) - S s)) x⟫_ℝ) ω =
      A.indicator (fun _ ↦ (1 : ℝ)) ω * ⟪b j, (z • (S (s.val + 1) - S s)) ω⟫_ℝ := by
    by_cases h : ω ∈ A <;> simp [h]
  rw [haux, hω, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change a i * (G s).f i ω * ⟪b j, z ω • (S (s.val + 1) ω - S s ω)⟫_ℝ = _
  simp only [g, elementary, real_inner_smul_right]
  ring

include G b in
/-- If the bounded signals at every earlier date have finite spanning families, the
current observables have both a finite spanning family and a trading representation. -/
theorem span_step [Fintype J] (hM : Martingale S 𝓕 P)
    (hI : I ≤ m0) (hu : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      Martingale (fun n ↦ S (min n T)) 𝓕 Q → Q.trim hI = P.trim hI)
    (hn : n ≤ T) {m : MeasurableSpace Ω} (hmI : m ≤ I)
    (hle : ∀ t < n, 𝓕 (t + 1) ≤ m) (hge : ∀ t < T, n ≤ t → m ≤ 𝓕 t) :
    (∃ D : Signals P m, Fintype.card D.ι =
      (∑ s : Fin n, Fintype.card (G s).ι * Fintype.card J) + 1) ∧
      ∀ y : Ω → ℝ, StronglyMeasurable[m] y → (∃ C : ℝ, ∀ ω, ‖y ω‖ ≤ C) →
        ∃ x : ℝ, ∃ g ∈ tradedGains 𝓕 S T, y =ᵐ[P] fun ω ↦ x + g ω := by
  classical
  let _ (s : Fin n) : Fintype (G s).ι := (G s).fin
  let _ : Fintype (Positions G J) := by unfold Positions; infer_instance
  have hm := hmI.trans hI
  have hsep (z : Ω → ℝ) (hz : StronglyMeasurable[m] z) (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C)
      (he : ∀ i, ∫ ω, z ω * elementary G b S i ω ∂P = 0) : z =ᵐ[P] 0 := by
    apply hM.ae_eq_zero_of_unique_of_setIntegral_smul_sub_eq_zero hI hu (hz.mono hmI) hb
    · simpa [elementary] using he none
    intro t ht A hA
    rcases lt_or_ge t n with h | h
    · exact setIntegral_smul_increment_eq_zero G b (hz.mono hm) hb hM he ⟨t, h⟩ A hA
    · exact hM.setIntegral_smul_sub_eq_zero (hz.mono (hge t ht h)) hb hA
  obtain ⟨Y, hY, hrep⟩ := exists_bounded_reconstruction_of_separating_integrals hm
    (elementary G b S) (measurable_elementary G b hle hM) (integrable_elementary G b hM) hsep
  constructor
  · let D : Signals P m :=
      { ι := Positions G J, f := Y, good := hY, span := fun y hy hb ↦ ⟨_, (hrep y hy hb).1⟩ }
    refine ⟨D, ?_⟩
    change Fintype.card (Positions G J) = _
    simp [Positions]
  · intro y hy hb
    let a (i : Positions G J) := ∫ ω, Y i ω * y ω ∂P
    obtain ⟨x, g, hg, he⟩ := exists_cash_and_gain_finset_sum
      (elementary_mem G b hn (S := S)) a Finset.univ
    refine ⟨x, g, hg, ?_⟩
    filter_upwards [(hrep y hy hb).2] with ω hω
    exact hω.trans (he ω)

variable [FiniteDimensional ℝ F]

/-- The number of elementary positions up to date `k`, including cash. -/
theorem count_positions (d k : ℕ) :
    (∑ s : Fin k, (d + 1) ^ s.val * d) + 1 = (d + 1) ^ k := by
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i ↦ (d + 1) ^ i)]
  exact geom_sum_mul_add d k

/-- The last step covers all information on which the martingale laws agree, including
when there are no trading periods. -/
theorem span_all (hM : Martingale S 𝓕 P) (hT : 𝓕 T ≤ I)
    (hI : I ≤ m0) (hu : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      Martingale (fun n ↦ S (min n T)) 𝓕 Q → Q.trim hI = P.trim hI) :
    (∃ D : Signals P I, Fintype.card D.ι = (Module.finrank ℝ F + 1) ^ T) ∧
      ∀ y : Ω → ℝ, StronglyMeasurable[I] y → (∃ C : ℝ, ∀ ω, ‖y ω‖ ≤ C) →
        ∃ x : ℝ, ∃ g ∈ tradedGains 𝓕 S T, y =ᵐ[P] fun ω ↦ x + g ω := by
  classical
  let d := Module.finrank ℝ F
  have step (k : ℕ) (hk : k ≤ T) :
      ∃ D : Signals P (𝓕 k), Fintype.card D.ι = (d + 1) ^ k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      choose G hG using fun s : Fin k ↦ ih s.val s.isLt (s.isLt.le.trans hk)
      obtain ⟨D, hD⟩ := (span_step G (Module.finBasis ℝ F) hM hI hu hk
        ((𝓕.mono hk).trans hT)
        (fun _ ht ↦ 𝓕.mono ht) (fun _ _ hkt ↦ 𝓕.mono hkt)).1
      refine ⟨D, hD.trans ?_⟩
      simp_rw [hG, Fintype.card_fin]
      exact count_positions d k
  choose G hG using fun s : Fin T ↦ step s.val s.isLt.le
  obtain ⟨⟨D, hD⟩, hrep⟩ := span_step G (Module.finBasis ℝ F) hM hI hu le_rfl le_rfl
    (fun _ ht ↦ (𝓕.mono ht).trans hT) (fun _ ht h ↦ (ht.not_ge h).elim)
  refine ⟨⟨D, hD.trans ?_⟩, hrep⟩
  simp_rw [hG, Fintype.card_fin]
  exact count_positions d T

end Representation

open Representation

attribute [local instance] Signals.fin

variable [FiniteDimensional ℝ F]

namespace Representation

/-- Transfer the spanning conclusions to the reference law. Agreement of the equivalent
martingale measures on the information `I` used to settle claims suffices. -/
theorem span_reference (hI : I ≤ m0) (hT : 𝓕 T ≤ I)
    (hu : ∃! ν, ∃ Q, IsEMM 𝓕 P S T Q ∧ Q.trim hI = ν) :
    (∃ D : Signals P I, Fintype.card D.ι = (Module.finrank ℝ F + 1) ^ T) ∧
      ∀ y : Ω → ℝ, StronglyMeasurable[I] y → (∃ C : ℝ, ∀ ω, ‖y ω‖ ≤ C) →
        ∃ x : ℝ, ∃ g ∈ tradedGains 𝓕 S T, y =ᵐ[P] fun ω ↦ x + g ω := by
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hU⟩ := hu
  have := hQ.isProb
  have hU' (R : Measure Ω) (hR : IsProbabilityMeasure R) (hRQ : R ≪ Q) (hQR : Q ≪ R)
      (h : Martingale (fun n ↦ S (min (min n T) T)) 𝓕 R) : R.trim hI = Q.trim hI :=
    hU _ ⟨R, ⟨⟨hR, hRQ.trans hQ.ac, hQ.ac'.trans hQR⟩, by simpa [min_assoc] using h⟩, rfl⟩
  obtain ⟨⟨D, hD⟩, hrep⟩ := span_all hQ.martingale hT hI hU'
  constructor
  · let G : Signals P I :=
      { ι := D.ι, f := D.f, good := D.good
        span := fun y hy hb ↦ by
          obtain ⟨a, ha⟩ := D.span y hy hb
          exact ⟨a, hQ.ac'.ae_eq ha⟩ }
    exact ⟨G, hD⟩
  intro y hy hb
  obtain ⟨x, _, ⟨φ, hφ, hbφ, rfl⟩, he⟩ := hrep y hy hb
  refine ⟨x, _, martingaleTransform_mem_tradedGains hφ hbφ, ?_⟩
  filter_upwards [hQ.ac'.ae_eq he] with ω hω
  refine hω.trans (congrArg (x + ·) (Finset.sum_congr rfl fun t ht ↦ ?_))
  have hl := Finset.mem_range.mp ht
  simp only [min_eq_left hl.le, min_eq_left (Nat.succ_le_of_lt hl)]

end Representation

/-- **Support bound.** With `d` traded risks over `T` periods, uniqueness of the martingale
law on `I` forces every `I`-measurable observation in a Hausdorff space to have at most
`(d + 1) ^ T` support points under the reference law. -/
theorem encard_support_map_le_of_existsUnique_isEMM
    (hI : I ≤ m0) (hT : 𝓕 T ≤ I) (hu : ∃! ν, ∃ Q, IsEMM 𝓕 P S T Q ∧ Q.trim hI = ν)
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Y : Ω → E} (hY : Measurable[I] Y) :
    (P.map Y).support.encard ≤ ↑((Module.finrank ℝ F + 1) ^ T) := by
  obtain ⟨D, hD⟩ := (span_reference hI hT hu).1
  rw [← hD]
  apply encard_support_map_le_of_indicator_mem_span_ae hI D.f _ hY
  intro A hA
  exact D.span _ (stronglyMeasurable_const.indicator hA)
    ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [h]⟩

/-- **Representation from uniqueness.** Every `I`-measurable real claim, with no initial
bound or integrability hypothesis, can be replicated almost surely by deterministic cash
and predictable positions bounded uniformly through maturity. -/
theorem exists_replicatingStrategy_of_existsUnique_isEMM
    (hI : I ≤ m0) (hT : 𝓕 T ≤ I) (hu : ∃! ν, ∃ Q, IsEMM 𝓕 P S T Q ∧ Q.trim hI = ν)
    {y : Ω → ℝ} (hy : Measurable[I] y) :
    ∃ x : ℝ, ∃ g ∈ tradedGains 𝓕 S T, y =ᵐ[P] fun ω ↦ x + g ω := by
  let K := (P.map y).support
  have hK : K.Finite := Set.finite_of_encard_le_coe
    (encard_support_map_le_of_existsUnique_isEMM hI hT hu hy)
  obtain ⟨C, hC⟩ := (hK.image (fun x ↦ ‖x‖)).bddAbove
  let z := (y ⁻¹' K).indicator y
  have hz : StronglyMeasurable[I] z :=
    hy.stronglyMeasurable.indicator (hy hK.measurableSet)
  have hb : ∀ ω, ‖z ω‖ ≤ max C 0 := by
    intro ω
    by_cases h : y ω ∈ K
    · rw [show z ω = y ω from Set.indicator_of_mem (s := y ⁻¹' K) h y]
      exact (hC (Set.mem_image_of_mem _ h)).trans (le_max_left _ _)
    · simp [z, h]
  obtain ⟨a, h, hh, he⟩ := (span_reference hI hT hu).2 z hz ⟨_, hb⟩
  have hmem : ∀ᵐ ω ∂P, y ω ∈ K :=
    ae_of_ae_map (hy.mono hI le_rfl).aemeasurable Measure.support_mem_ae
  refine ⟨a, h, hh, ?_⟩
  filter_upwards [hmem, he] with ω hω hze
  exact (Set.indicator_of_mem (s := y ⁻¹' K) hω y).symm.trans hze

omit [FiniteDimensional ℝ F] in
/-- A complete market with an equivalent martingale measure has a unique terminal law. -/
theorem IsEMM.existsUnique_trim_of_isCompleteMarket [CompleteSpace F] {Q : Measure Ω}
    (hQ : IsEMM 𝓕 P S T Q) (hc : IsCompleteMarket 𝓕 P S T) :
    ∃! ν, ∃ R, IsEMM 𝓕 P S T R ∧ R.trim (𝓕.le T) = ν := by
  refine ⟨_, ⟨Q, hQ, rfl⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  refine @Measure.ext _ (𝓕 T) _ _ fun A hA ↦ ?_
  rw [trim_measurableSet_eq (𝓕.le T) hA, trim_measurableSet_eq (𝓕.le T) hA]
  exact hR.measure_eq_of_isCompleteMarket hc hQ hA

/-- In a complete market every measurable terminal claim is integrable under an equivalent
martingale measure and replicated at its expectation, without a bound on the payoff. -/
theorem IsEMM.exists_gain_of_isCompleteMarket {Q : Measure Ω}
    (hQ : IsEMM 𝓕 P S T Q) (hc : IsCompleteMarket 𝓕 P S T)
    {H : Ω → ℝ} (hH : Measurable[𝓕 T] H) :
    Integrable H Q ∧ ∃ g ∈ tradedGains 𝓕 S T, H =ᵐ[P] fun ω ↦ (∫ x, H x ∂Q) + g ω := by
  have := hQ.isProb
  obtain ⟨x, g, hg, he⟩ := exists_replicatingStrategy_of_existsUnique_isEMM (𝓕.le T)
    le_rfl (hQ.existsUnique_trim_of_isCompleteMarket hc) hH
  obtain ⟨hi, hz⟩ := hQ.integrable_and_integral_gains hg
  refine ⟨((integrable_const x).add hi).congr (hQ.ac.ae_eq he.symm), g, hg, ?_⟩
  rw [integral_eq_of_replicates hQ.ac hi hz he]
  exact he

/-- **Second fundamental theorem on terminal information.** No arbitrage and completeness
are equivalent to existence of exactly one restriction of an equivalent martingale measure
to `𝓕 T`. The ambient σ-algebra may contain additional information. -/
theorem noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM
    [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) :
    NoArbitrage 𝓕 P S T ∧ IsCompleteMarket 𝓕 P S T ↔
      ∃! ν, ∃ Q, IsEMM 𝓕 P S T Q ∧ Q.trim (𝓕.le T) = ν := by
  constructor
  · rintro ⟨hna, hc⟩
    obtain ⟨Q, hQ⟩ := (noArbitrage_iff_exists_isEMM hS).mp hna
    exact hQ.existsUnique_trim_of_isCompleteMarket hc
  · intro hu
    obtain ⟨_, Q, hQ, _⟩ := hu.exists
    refine ⟨hQ.noArbitrage, fun H hm _ ↦ ?_⟩
    obtain ⟨x, _, ⟨φ, hf, hb, rfl⟩, he⟩ :=
      exists_replicatingStrategy_of_existsUnique_isEMM (𝓕.le T) le_rfl hu hm.measurable
    exact ⟨x, φ, hf, hb, he⟩

/-- **Both fundamental theorems on a general probability space.** No assumption of
integrability under the reference law is needed. Terminal information is full. -/
theorem noArbitrage_and_isCompleteMarket_iff_existsUnique_isEMM
    [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hT : 𝓕 T = m0) :
    NoArbitrage 𝓕 P S T ∧ IsCompleteMarket 𝓕 P S T ↔ ∃! Q, IsEMM 𝓕 P S T Q := by
  constructor
  · rintro ⟨hna, hc⟩
    obtain ⟨Q, hQ⟩ := (noArbitrage_iff_exists_isEMM hS).mp hna
    refine ⟨Q, hQ, fun R hR ↦ Measure.ext fun A hA ↦ ?_⟩
    exact hR.measure_eq_of_isCompleteMarket hc hQ (by rw [hT]; exact hA)
  · rintro ⟨Q, hQ, hU⟩
    apply (noArbitrage_and_isCompleteMarket_iff_existsUnique_trim_isEMM hS).2
    refine ⟨_, ⟨Q, hQ, rfl⟩, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    rw [hU R hR]

end MathFinLib
