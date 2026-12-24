/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Martingales.EquivMeasure
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin

import MathFinLib.Probability.Analysis.KreinSmulianCone
import MathFinLib.Probability.Analysis.PositiveL1
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Kreps–Yan separation for cones of bounded random variables

Let `C` be a convex cone in real `L∞` which contains with each payoff all smaller ones. The
weak-star closure of `C` contains no nonzero nonnegative payoff exactly when some integrable,
strictly positive function gives no member of `C` a positive mean. For a subspace `K` the
payoffs dominated by a member of `K` form such a cone, and the function annihilates `K`.

Use Mathlib's weak topology for the integral pairing of `L∞` with `L¹`. For each
positive-measure event, separate its indicator from the closed convex cone. The weak
representation theorem gives a nonnegative `L¹` element which is at most zero on `C` and
charges that event. Combine these elements inside the closed polar cone to obtain strict
positivity almost everywhere. All inequalities between payoffs are modulo null sets.

## Main definitions

* `Lp.integralPairing` pairs bounded payoffs with integrable tests by integration.
* `Lp.weakStarClosure` takes the closure in the weak topology induced by those tests.
* `KrepsYan.lowerCone` is the cone of the payoffs dominated by a member of a subspace.

## Main results

* `exists_ae_pos_iff_of_isLowerSet`: the theorem of Kreps and Yan for a convex cone with
  free disposal on a finite measure space.
* `exists_equivalent_probability_iff_of_isLowerSet` normalises the weight to an equivalent
  probability on a probability space.
* `mem_weakStarClosure_iff_of_isLowerSet` tests membership in the closed cone by expectations
  under all these probabilities once one exists.
* `exists_ae_pos_annihilator_iff`, `exists_equivalent_probability_iff_weakStarClosure` and
  `mem_weakStarClosure_lower_iff` are the same theorems for a subspace, where the means are zero.
* `KrepsYan.nonneg_iff_pair_indicator` and `KrepsYan.nonneg_of_pair_nonpos` test the sign of an
  integrable weight on events.
* `KrepsYan.exists_smul_integral_eq_one`, `KrepsYan.isProbabilityMeasure_withDensity` and
  `KrepsYan.integral_withDensity_eq_pairing` turn a nonnegative nonzero weight into a
  probability and its expectations into pairings.

## References

* [D. M. Kreps, *Arbitrage and equilibrium in economies with infinitely many
  commodities*][Kreps1981]
* [J.-A. Yan, *Caractérisation d'une classe d'ensembles convexes de L¹ ou H¹*][Yan1980],
  Theorem 2 for the separation argument.
* [C. Stricker, *Arbitrage et lois de martingale*][Stricker1990], §III for the market application.
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant
  of the proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015],
  Appendix C.1 for weak-star separation.
* [W. Schachermayer, *Introduction to the Mathematics of Financial Markets*][Schachermayer2000],
  Section 4

## Tags

Kreps–Yan, weak-star closure, separation, change of measure, MSC 46E30, JEL G13
-/

@[expose] public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Integration of a bounded payoff against an integrable weight, as a bilinear map. -/
noncomputable def Lp.integralPairing (P : Measure Ω) :
    Lp ℝ ∞ P →ₗ[ℝ] Lp ℝ 1 P →ₗ[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing P ∞ 1).toLinearMap₁₂

theorem Lp.integralPairing_apply (f : Lp ℝ ∞ P) (z : Lp ℝ 1 P) :
    Lp.integralPairing P f z = ∫ ω, f ω * z ω ∂P :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral f z

/-- The test of a constant payoff is the constant times the mass of the weight. -/
theorem Lp.integralPairing_const [IsFiniteMeasure P] (c : ℝ) (z : Lp ℝ 1 P) :
    Lp.integralPairing P (Lp.const ∞ P c) z = c * ∫ ω, z ω ∂P := by
  rw [Lp.integralPairing_apply, ← integral_const_mul]
  exact integral_congr_ae ((Lp.coeFn_const ∞ P c).mono fun ω h ↦ congrArg (· * z ω) h)

/-- Closure for `σ(L∞, L¹)`. The norm topology on `Lp` is unchanged. -/
noncomputable def Lp.weakStarClosure (s : Set (Lp ℝ ∞ P)) : Set (Lp ℝ ∞ P) :=
  @closure (WeakBilin (Lp.integralPairing P)) _ s

namespace KrepsYan

/-- Separate a point from a convex cone using the paired space. -/
theorem separate {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) (h0 : 0 ∈ C)
    (hc : Convex ℝ C) (hs : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C)
    (f : E) (hf : f ∉ @closure (WeakBilin B) _ C) :
    ∃ z : F, (∀ x ∈ C, B x z ≤ 0) ∧ 0 < B f z := by
  obtain ⟨z, a, hl, hla⟩ := WeakBilin.exists_lt_of_notMem_closure B hc hf
  have ha : 0 < a := by simpa using hl 0 h0
  refine ⟨z, fun x hx ↦ ?_, ha.trans hla⟩
  by_contra! h
  have ht := hl _ (hs (a / B x z) (div_nonneg ha.le h.le) x hx)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at ht
  exact lt_irrefl _ ht

/-- The order on `Lp` is the almost sure order. -/
theorem smul_mono {x y : Lp ℝ ∞ P} (h : x ≤ y) {a : ℝ} (ha : 0 ≤ a) : a • x ≤ a • y := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [(Lp.coeFn_le x y).mpr h, Lp.coeFn_smul a x, Lp.coeFn_smul a y]
    with ω hω hx hy
  rw [hx, hy]
  exact mul_le_mul_of_nonneg_left hω ha

/-- A test against an event indicator gives the integral on that event. -/
theorem pair_indicator [IsFiniteMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (z : Lp ℝ 1 P) :
    Lp.integralPairing P (indicatorConstLp ∞ hA (measure_ne_top P A) 1) z =
      ∫ ω in A, z ω ∂P := by
  rw [Lp.integralPairing_apply, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (hμs := measure_ne_top P A)
    (hs := hA) (c := (1 : ℝ))] with ω hω
  rw [hω]
  by_cases h : ω ∈ A <;> simp [h]

theorem indicator_nonneg [IsFiniteMeasure P] (A : Set Ω) (hA : MeasurableSet A) :
    0 ≤ indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ) := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (hμs := measure_ne_top P A)
    (hs := hA) (c := (1 : ℝ))] with ω hω
  rw [hω]
  by_cases h : ω ∈ A <;> simp [h]

/-- An integrable weight is nonnegative exactly when its test against every event indicator
is nonnegative. -/
theorem nonneg_iff_pair_indicator [IsFiniteMeasure P] (z : Lp ℝ 1 P) :
    0 ≤ z ↔ ∀ (A : Set Ω) (hA : MeasurableSet A),
      0 ≤ Lp.integralPairing P (indicatorConstLp ∞ hA (measure_ne_top P A) 1) z := by
  simp_rw [pair_indicator]
  refine ⟨fun hz A _ ↦ integral_nonneg_of_ae (ae_restrict_of_ae ((Lp.coeFn_nonneg z).mpr hz)),
    fun h ↦ (Lp.coeFn_nonneg z).mp ?_⟩
  exact ae_nonneg_of_forall_setIntegral_nonneg (L1.integrable_coeFn z) fun A hA _ ↦ h A hA

/-- A weight whose test is nonpositive on a set containing every negative event indicator
is nonnegative. This is the positivity step for a functional separating from a cone with
free disposal. -/
theorem nonneg_of_pair_nonpos [IsFiniteMeasure P] {z : Lp ℝ 1 P} (C : Set (Lp ℝ ∞ P))
    (hC : ∀ (A : Set Ω) (hA : MeasurableSet A),
      -indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ) ∈ C)
    (hz : ∀ x ∈ C, Lp.integralPairing P x z ≤ 0) : 0 ≤ z :=
  (nonneg_iff_pair_indicator z).2 fun A hA ↦ by
    have h := hz _ (hC A hA)
    rwa [map_neg, LinearMap.neg_apply, neg_nonpos] at h

/-- A nonzero nonnegative integrable weight has a positive multiple of unit mass. -/
theorem exists_smul_integral_eq_one {z : Lp ℝ 1 P} (hz : 0 ≤ z) (hne : z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ 0 ≤ c • z ∧ (∫ ω, (c • z : Lp ℝ 1 P) ω ∂P) = 1 := by
  have h0 : ∀ᵐ ω ∂P, 0 ≤ z ω := (Lp.coeFn_nonneg z).mpr hz
  have hmass : 0 < ∫ ω, z ω ∂P := by
    refine (integral_nonneg_of_ae h0).lt_of_ne fun he ↦ hne ?_
    exact Lp.ext (((integral_eq_zero_iff_of_nonneg_ae h0 (L1.integrable_coeFn z)).1 he.symm).trans
      (Lp.coeFn_zero ℝ 1 P).symm)
  refine ⟨(∫ ω, z ω ∂P)⁻¹, inv_pos.mpr hmass, ?_, ?_⟩
  · apply (Lp.coeFn_nonneg _).mp
    filter_upwards [h0, Lp.coeFn_smul (∫ ω, z ω ∂P)⁻¹ z] with ω hω he
    rw [he]
    exact mul_nonneg (inv_nonneg.mpr hmass.le) hω
  · rw [integral_congr_ae (Lp.coeFn_smul _ z)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, inv_mul_cancel₀ hmass.ne']

/-- A nonnegative integrable weight of unit mass is the density of a probability. -/
theorem isProbabilityMeasure_withDensity {z : Lp ℝ 1 P} (hz : 0 ≤ z)
    (hz1 : (∫ ω, z ω ∂P) = 1) :
    IsProbabilityMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (z ω)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn z) ((Lp.coeFn_nonneg z).mpr hz),
    hz1, ENNReal.ofReal_one]

/-- The expectation of a bounded payoff under the measure with a nonnegative integrable
density is its test against that density. -/
theorem integral_withDensity_eq_pairing {z : Lp ℝ 1 P} (hz : 0 ≤ z) (X : Lp ℝ ∞ P) :
    (∫ ω, X ω ∂P.withDensity fun ω ↦ ENNReal.ofReal (z ω)) = Lp.integralPairing P X z := by
  rw [Lp.integralPairing_apply,
    integral_withDensity_eq_integral_toReal_smul
      (Lp.stronglyMeasurable z).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (((Lp.coeFn_nonneg z).mpr hz).mono fun ω hω ↦ ?_)
  change (ENNReal.ofReal (z ω)).toReal * X ω = X ω * z ω
  rw [ENNReal.toReal_ofReal hω, mul_comm]

/-- A weight which is at most zero on a set is at most zero on its weak-star closure. -/
theorem pairing_nonpos_of_mem_weakStarClosure {C : Set (Lp ℝ ∞ P)} {z : Lp ℝ 1 P}
    (hz : ∀ x ∈ C, Lp.integralPairing P x z ≤ 0) {f : Lp ℝ ∞ P} (hf : f ∈ Lp.weakStarClosure C) :
    Lp.integralPairing P f z ≤ 0 :=
  closure_minimal (X := WeakBilin (Lp.integralPairing P))
    (t := {y | Lp.integralPairing P y z ≤ 0}) hz
    (isClosed_le (WeakBilin.eval_continuous _ z) continuous_const) hf

/-- A nonnegative weight gives the larger payoff the larger mean. -/
theorem pairing_mono {x y : Lp ℝ ∞ P} (h : x ≤ y) {z : Lp ℝ 1 P} (hz : 0 ≤ z) :
    Lp.integralPairing P x z ≤ Lp.integralPairing P y z := by
  rw [Lp.integralPairing_apply, Lp.integralPairing_apply]
  refine integral_mono_ae ((Lp.memLp x).integrable_mul (Lp.memLp z))
    ((Lp.memLp y).integrable_mul (Lp.memLp z)) ?_
  filter_upwards [(Lp.coeFn_le _ _).mpr h, (Lp.coeFn_nonneg z).mpr hz] with ω h₁ h₂
    using mul_le_mul_of_nonneg_right h₁ h₂

/-- **Separation from a cone with free disposal.** A claim outside the weak-star closure of a
convex cone which contains with each claim all smaller ones has a positive mean for some
nonnegative weight which gives no member of the cone a positive mean. -/
theorem separate_of_isLowerSet [IsFiniteMeasure P] {C : PointedCone ℝ (Lp ℝ ∞ P)}
    (hd : IsLowerSet (C : Set (Lp ℝ ∞ P))) {f : Lp ℝ ∞ P}
    (hf : f ∉ Lp.weakStarClosure (C : Set (Lp ℝ ∞ P))) :
    ∃ z : Lp ℝ 1 P, (∀ x ∈ C, Lp.integralPairing P x z ≤ 0) ∧ 0 ≤ z ∧
      0 < Lp.integralPairing P f z := by
  obtain ⟨z, hz, hpos⟩ := separate (Lp.integralPairing P) (C : Set (Lp ℝ ∞ P)) C.zero_mem C.convex
    (fun c hc x hx ↦ C.smul_mem hc hx) f hf
  exact ⟨z, hz, nonneg_of_pair_nonpos (C : Set (Lp ℝ ∞ P))
    (fun B hB ↦ hd (neg_nonpos.2 (indicator_nonneg B hB)) C.zero_mem) hz, hpos⟩

/-- The bounded claims dominated by a member of a subspace, as a convex cone. -/
def lowerCone (K : Submodule ℝ (Lp ℝ ∞ P)) : PointedCone ℝ (Lp ℝ ∞ P) where
  carrier := {x | ∃ g ∈ K, x ≤ g}
  zero_mem' := ⟨0, K.zero_mem, le_rfl⟩
  add_mem' := fun ⟨g, hg, hx⟩ ⟨f, hf, hy⟩ ↦ ⟨g + f, K.add_mem hg hf, add_le_add hx hy⟩
  smul_mem' := fun c _ ⟨g, hg, hx⟩ ↦ ⟨(c : ℝ) • g, K.smul_mem _ hg, smul_mono hx c.2⟩

theorem isLowerSet_lowerCone (K : Submodule ℝ (Lp ℝ ∞ P)) :
    IsLowerSet (lowerCone K : Set (Lp ℝ ∞ P)) :=
  fun _ _ hle ⟨g, hg, h⟩ ↦ ⟨g, hg, hle.trans h⟩

/-- A nonnegative weight gives no claim dominated by a member of a subspace a positive mean exactly
when it annihilates the subspace. -/
theorem forall_mem_lowerCone_iff {K : Submodule ℝ (Lp ℝ ∞ P)} {z : Lp ℝ 1 P} (hz : 0 ≤ z) :
    (∀ x ∈ lowerCone K, Lp.integralPairing P x z ≤ 0) ↔
      ∀ g ∈ K, Lp.integralPairing P g z = 0 := by
  refine ⟨fun h g hg ↦ (h g ⟨g, hg, le_rfl⟩).antisymm ?_, fun h x ⟨g, hg, hx⟩ ↦
    (pairing_mono hx hz).trans_eq (h g hg)⟩
  have hl := h (-g) ⟨-g, K.neg_mem hg, le_rfl⟩
  rwa [map_neg, LinearMap.neg_apply, neg_nonpos] at hl

end KrepsYan

/-- **Kreps–Yan for cones.** Let `C` be a convex cone of bounded random variables for a finite
measure which contains with each claim all smaller ones; for a convex cone this means that it
contains all nonpositive claims. Then some strictly positive integrable weight gives no member of
`C` a positive mean if and only if the weak-star closure of `C` contains no nonzero nonnegative
claim. -/
theorem exists_ae_pos_iff_of_isLowerSet [IsFiniteMeasure P] {C : PointedCone ℝ (Lp ℝ ∞ P)}
    (hd : IsLowerSet (C : Set (Lp ℝ ∞ P))) :
    (∃ z : Lp ℝ 1 P, (∀ᵐ ω ∂P, 0 < z ω) ∧ ∀ f ∈ C, Lp.integralPairing P f z ≤ 0) ↔
      ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure (C : Set (Lp ℝ ∞ P)) → f = 0 := by
  constructor
  · rintro ⟨z, hz, hC⟩ f hf hmem
    have hle := KrepsYan.pairing_nonpos_of_mem_weakStarClosure hC hmem
    rw [Lp.integralPairing_apply] at hle
    have hfz : 0 ≤ᵐ[P] (fun ω ↦ f ω * z ω) := by
      filter_upwards [(Lp.coeFn_nonneg f).mpr hf, hz] with ω hω hpos
      exact mul_nonneg hω hpos.le
    have hz0 := (integral_eq_zero_iff_of_nonneg_ae hfz
      ((Lp.memLp f).integrable_mul (Lp.memLp z))).mp
        (le_antisymm hle (integral_nonneg_of_ae hfz))
    apply Lp.ext
    filter_upwards [hz0, hz, Lp.coeFn_zero ℝ ∞ P] with ω hω hp heq
    exact ((mul_eq_zero.mp hω).resolve_right hp.ne').trans heq.symm
  · intro h
    -- the weights which give no member of `C` a positive mean form a closed convex cone
    let D : PointedCone ℝ (Lp ℝ 1 P) :=
      { carrier := {z | ∀ x ∈ C, Lp.integralPairing P x z ≤ 0}
        add_mem' := fun hy hz x hx ↦ by
          rw [map_add]
          exact add_nonpos (hy x hx) (hz x hx)
        zero_mem' := fun x _ ↦ (map_zero _).le
        smul_mem' := fun c z hz x hx ↦ by
          have e : Lp.integralPairing P x (c • z) = (c : ℝ) * Lp.integralPairing P x z :=
            map_smul (Lp.integralPairing P x) (c : ℝ) z
          rw [e]
          exact mul_nonpos_of_nonneg_of_nonpos c.2 (hz x hx) }
    have hD : IsClosed (D : Set (Lp ℝ 1 P)) := by
      have e : (D : Set (Lp ℝ 1 P)) = ⋂ x ∈ C, {z | Lp.integralPairing P x z ≤ 0} := by
        ext z
        simp only [mem_iInter]
        rfl
      rw [e]
      exact isClosed_biInter fun x _ ↦ isClosed_le
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing P ∞ 1 x).continuous continuous_const
    obtain ⟨z, hz, hpos⟩ := exists_ae_pos_of_forall_exists_setIntegral_pos D hD fun A hA hP ↦ by
      have hn : indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ) ∉
          Lp.weakStarClosure (C : Set (Lp ℝ ∞ P)) := fun hmem ↦ by
        have h0 := h _ (KrepsYan.indicator_nonneg A hA) hmem
        have e := indicatorConstLp_coeFn (p := ∞) (hs := hA) (hμs := measure_ne_top P A)
          (c := (1 : ℝ))
        rw [h0] at e
        obtain ⟨ω, hω, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hP
          (ae_restrict_of_ae ((Lp.coeFn_zero ℝ ∞ P).symm.trans e))
        simp [hω] at he
      obtain ⟨z, hz, hz0, hp⟩ := KrepsYan.separate_of_isLowerSet hd hn
      exact ⟨z, hz, (Lp.coeFn_nonneg z).2 hz0, by rwa [KrepsYan.pair_indicator] at hp⟩
    exact ⟨z, hpos, hz⟩

/-- **Kreps–Yan.** The weak-star closure of the bounded functions dominated by a member
of `K` contains no nonzero nonnegative function if and only if some strictly positive
integrable weight gives every member of `K` zero mean. -/
theorem exists_ae_pos_annihilator_iff [IsFiniteMeasure P] (K : Submodule ℝ (Lp ℝ ∞ P)) :
    (∃ z : Lp ℝ 1 P, (∀ᵐ ω ∂P, 0 < z ω) ∧ ∀ g ∈ K, ∫ ω, g ω * z ω ∂P = 0) ↔
      ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure {x | ∃ g ∈ K, x ≤ g} → f = 0 := by
  refine Iff.trans (exists_congr fun z ↦ and_congr_right fun hz ↦ ?_)
    (exists_ae_pos_iff_of_isLowerSet (KrepsYan.isLowerSet_lowerCone K))
  simp_rw [← Lp.integralPairing_apply]
  exact (KrepsYan.forall_mem_lowerCone_iff
    ((Lp.coeFn_nonneg z).1 (hz.mono fun _ h ↦ h.le))).symm

/-- The expectation of a bounded payoff under an absolutely continuous finite measure is its test
against a nonnegative integrable weight, positive almost everywhere if the measure is equivalent. -/
theorem KrepsYan.exists_density [IsFiniteMeasure P] {Q : Measure Ω} [IsFiniteMeasure Q]
    (hQP : Q ≪ P) :
    ∃ z : Lp ℝ 1 P, 0 ≤ z ∧ (P ≪ Q → ∀ᵐ ω ∂P, 0 < z ω) ∧ ∀ g : Lp ℝ ∞ P,
      Lp.integralPairing P g z = ∫ ω, g ω ∂Q := by
  have hi : Integrable (fun ω ↦ (Q.rnDeriv P ω).toReal) P :=
    Measure.integrable_toReal_rnDeriv
  have hz : hi.toL1 _ =ᵐ[P] fun ω ↦ (Q.rnDeriv P ω).toReal := hi.coeFn_toL1
  refine ⟨hi.toL1 _, (Lp.coeFn_nonneg _).mp (hz.mono fun ω hω ↦ ?_), fun hPQ ↦ ?_, fun g ↦ ?_⟩
  · rw [hω]
    exact ENNReal.toReal_nonneg
  · filter_upwards [hz, Measure.rnDeriv_pos' hPQ, Measure.rnDeriv_lt_top Q P] with ω hω h₁ h₂
    rw [hω]
    exact ENNReal.toReal_pos h₁.ne' h₂.ne
  · rw [Lp.integralPairing_apply, ← integral_toReal_rnDeriv_mul hQP]
    refine integral_congr_ae ?_
    filter_upwards [hz] with ω hω
    rw [hω, mul_comm]

/-- Write expectations under an equivalent probability as a single continuous pairing. -/
theorem KrepsYan.expectation [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    ∃ z : Lp ℝ 1 P, (∀ᵐ ω ∂P, 0 < z ω) ∧ ∀ g : Lp ℝ ∞ P,
      Lp.integralPairing P g z = ∫ ω, g ω ∂Q :=
  let ⟨z, _, hz, he⟩ := KrepsYan.exists_density hQP
  ⟨z, hz hPQ, he⟩

/-- Normalize a strictly positive integrable weight to an equivalent probability.
Its expectations on all bounded claims are the same positive multiple of the pairing. -/
theorem exists_equivalent_probability_of_ae_pos [IsProbabilityMeasure P]
    {z : Lp ℝ 1 P} (hz : ∀ᵐ ω ∂P, 0 < z ω) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∃ c : ℝ, 0 < c ∧ ∀ f : Lp ℝ ∞ P, (∫ ω, f ω ∂Q) = c * Lp.integralPairing P f z := by
  have hz0 : 0 ≤ z := (Lp.coeFn_nonneg z).mp (hz.mono fun _ h ↦ h.le)
  have hne : z ≠ 0 := fun h ↦ by
    subst h
    obtain ⟨ω, h₁, h₂⟩ := (hz.and (Lp.coeFn_zero ℝ 1 P)).exists
    exact h₁.ne' h₂
  obtain ⟨c, hc, hw, hw1⟩ := KrepsYan.exists_smul_integral_eq_one hz0 hne
  refine ⟨P.withDensity fun ω ↦ ENNReal.ofReal ((c • z : Lp ℝ 1 P) ω),
    KrepsYan.isProbabilityMeasure_withDensity hw hw1, withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous'
      (Lp.stronglyMeasurable _).measurable.ennreal_ofReal.aemeasurable ?_, c, hc, fun f ↦ ?_⟩
  · filter_upwards [hz, Lp.coeFn_smul c z] with ω hω he
    rw [he]
    exact (ENNReal.ofReal_pos.mpr (mul_pos hc hω)).ne'
  · rw [KrepsYan.integral_withDensity_eq_pairing hw, map_smul, smul_eq_mul]

/-- **Kreps–Yan for cones, with a probability.** Let `C` be a convex cone of bounded random
variables on a probability space which contains with each claim all smaller ones. Then an equivalent
probability gives no member of `C` a positive mean if and only if the weak-star closure of `C`
contains no nonzero nonnegative claim. -/
theorem exists_equivalent_probability_iff_of_isLowerSet [IsProbabilityMeasure P]
    {C : PointedCone ℝ (Lp ℝ ∞ P)} (hd : IsLowerSet (C : Set (Lp ℝ ∞ P))) :
    (∃ Q : Measure Ω, MathFinLib.IsEquivProbMeasure P Q ∧ ∀ f ∈ C, ∫ ω, f ω ∂Q ≤ 0) ↔
      ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure (C : Set (Lp ℝ ∞ P)) → f = 0 := by
  rw [← exists_ae_pos_iff_of_isLowerSet hd]
  constructor
  · rintro ⟨Q, hQ, hC⟩
    have := hQ.isProb
    obtain ⟨z, hz, he⟩ := KrepsYan.expectation hQ.ac hQ.ac'
    exact ⟨z, hz, fun f hf ↦ (he f).trans_le (hC f hf)⟩
  · rintro ⟨z, hz, hC⟩
    obtain ⟨Q, hQ, hQP, hPQ, c, hc, he⟩ := exists_equivalent_probability_of_ae_pos hz
    exact ⟨Q, ⟨hQ, hQP, hPQ⟩, fun f hf ↦
      (he f).trans_le (mul_nonpos_of_nonneg_of_nonpos hc.le (hC f hf))⟩

/-- Under an equivalent probability no claim dominated by a member of a subspace has a positive mean
exactly when the members of the subspace have mean zero. -/
theorem KrepsYan.forall_mem_lowerCone_integral_nonpos_iff [IsProbabilityMeasure P] {Q : Measure Ω}
    (hQ : MathFinLib.IsEquivProbMeasure P Q) {K : Submodule ℝ (Lp ℝ ∞ P)} :
    (∀ x ∈ KrepsYan.lowerCone K, ∫ ω, x ω ∂Q ≤ 0) ↔ ∀ g ∈ K, ∫ ω, g ω ∂Q = 0 := by
  have := hQ.isProb
  obtain ⟨z, hz, -, he⟩ := KrepsYan.exists_density hQ.ac
  simpa only [he] using KrepsYan.forall_mem_lowerCone_iff (K := K) hz

/-- A probability version of the separation theorem. Equivalence makes the expectation
condition independent of the choice of representatives in `Lp ℝ ∞ P`. -/
theorem exists_equivalent_probability_iff_weakStarClosure [IsProbabilityMeasure P]
    (K : Submodule ℝ (Lp ℝ ∞ P)) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ g ∈ K, ∫ ω, g ω ∂Q = 0) ↔
    ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure {x | ∃ g ∈ K, x ≤ g} → f = 0 := by
  refine Iff.trans ⟨?_, ?_⟩
    (exists_equivalent_probability_iff_of_isLowerSet (KrepsYan.isLowerSet_lowerCone K))
  · rintro ⟨Q, hQ, hQP, hPQ, h⟩
    exact ⟨Q, ⟨hQ, hQP, hPQ⟩,
      (KrepsYan.forall_mem_lowerCone_integral_nonpos_iff ⟨hQ, hQP, hPQ⟩).2 h⟩
  · rintro ⟨Q, hQ, h⟩
    exact ⟨Q, hQ.isProb, hQ.ac, hQ.ac',
      (KrepsYan.forall_mem_lowerCone_integral_nonpos_iff hQ).1 h⟩

/-- **Duality for a weak-star closed cone with free disposal.** Let `C` be a convex cone of bounded
random variables which contains with each claim all smaller ones. Let some equivalent probability
give no member of `C` a positive mean. Then a claim belongs to the weak-star closure of `C` exactly
when its mean under every such probability is at most zero. A separating nonnegative weight is made
strictly positive by adding to a positive multiple of it the density of the given probability. -/
theorem mem_weakStarClosure_iff_of_isLowerSet [IsProbabilityMeasure P]
    {C : PointedCone ℝ (Lp ℝ ∞ P)} (hd : IsLowerSet (C : Set (Lp ℝ ∞ P)))
    (hex : ∃ Q : Measure Ω, MathFinLib.IsEquivProbMeasure P Q ∧ ∀ x ∈ C, ∫ ω, x ω ∂Q ≤ 0)
    (f : Lp ℝ ∞ P) :
    f ∈ Lp.weakStarClosure (C : Set (Lp ℝ ∞ P)) ↔
      ∀ Q : Measure Ω, MathFinLib.IsEquivProbMeasure P Q → (∀ x ∈ C, ∫ ω, x ω ∂Q ≤ 0) →
        ∫ ω, f ω ∂Q ≤ 0 := by
  constructor
  · intro hf Q hQ hC
    have := hQ.isProb
    obtain ⟨z, -, he⟩ := KrepsYan.expectation hQ.ac hQ.ac'
    rw [← he]
    exact KrepsYan.pairing_nonpos_of_mem_weakStarClosure (fun x hx ↦ (he x).trans_le (hC x hx)) hf
  · intro h
    by_contra hn
    obtain ⟨z, hz, hz0, hpos⟩ := KrepsYan.separate_of_isLowerSet hd hn
    obtain ⟨R, hR, hRC⟩ := hex
    have := hR.isProb
    obtain ⟨y, hy, he⟩ := KrepsYan.expectation hR.ac hR.ac'
    let B := Lp.integralPairing P
    let a := (|B f y| + 1) / B f z
    have ha : 0 < a := div_pos (by positivity) hpos
    have hw : ∀ᵐ ω ∂P, 0 < (y + a • z) ω := by
      filter_upwards [hy, (Lp.coeFn_nonneg z).2 hz0, Lp.coeFn_add y (a • z), Lp.coeFn_smul a z]
        with ω h₁ h₂ h₃ h₄
      rw [h₃, Pi.add_apply, h₄, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg h₁ (mul_nonneg ha.le h₂)
    have hfw : 0 < B f (y + a • z) := by
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [neg_abs_le (B f y)]
    obtain ⟨Q, hQ, hQP, hPQ, c, hc, hq⟩ := exists_equivalent_probability_of_ae_pos hw
    have hle := h Q ⟨hQ, hQP, hPQ⟩ fun x hx ↦ by
      rw [hq, map_add, map_smul, he]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le
        (add_nonpos (hRC x hx) (mul_nonpos_of_nonneg_of_nonpos ha.le (hz x hx)))
    rw [hq] at hle
    exact (mul_pos hc hfw).not_ge hle

/-- **Duality for a subspace.** Given one equivalent probability under which the members of a
subspace `K` have mean zero, a bounded claim belongs to the weak-star closure of the claims
dominated by a member of `K` exactly when its mean under every such probability is nonpositive. -/
theorem mem_weakStarClosure_lower_iff [IsProbabilityMeasure P]
    (K : Submodule ℝ (Lp ℝ ∞ P))
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ g ∈ K, ∫ ω, g ω ∂Q = 0) (f : Lp ℝ ∞ P) :
    f ∈ Lp.weakStarClosure {x | ∃ g ∈ K, x ≤ g} ↔
    ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      (∀ g ∈ K, ∫ ω, g ω ∂Q = 0) → (∫ ω, f ω ∂Q) ≤ 0 := by
  obtain ⟨R, hR, hRP, hPR, hRK⟩ := hex
  refine (mem_weakStarClosure_iff_of_isLowerSet (KrepsYan.isLowerSet_lowerCone K)
    ⟨R, ⟨hR, hRP, hPR⟩, (KrepsYan.forall_mem_lowerCone_integral_nonpos_iff
      ⟨hR, hRP, hPR⟩).2 hRK⟩ f).trans ⟨fun h Q hQ hQP hPQ hK ↦ ?_, fun h Q hQ hK ↦ ?_⟩
  · exact h Q ⟨hQ, hQP, hPQ⟩
      ((KrepsYan.forall_mem_lowerCone_integral_nonpos_iff ⟨hQ, hQP, hPQ⟩).2 hK)
  · exact h Q hQ.isProb hQ.ac hQ.ac'
      ((KrepsYan.forall_mem_lowerCone_integral_nonpos_iff hQ).1 hK)

/-- Testing a generating family also prices its full linear span. -/
theorem integral_zero_on_span_iff [IsProbabilityMeasure P] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hPQ : P ≪ Q) (G : Set (Lp ℝ ∞ P)) :
    (∀ g ∈ Submodule.span ℝ G, ∫ ω, g ω ∂Q = 0) ↔ ∀ g ∈ G, ∫ ω, g ω ∂Q = 0 := by
  refine ⟨fun h g hg ↦ h _ (Submodule.subset_span hg), fun h ↦ ?_⟩
  obtain ⟨z, _, he⟩ := KrepsYan.expectation hQP hPQ
  have hsub : Submodule.span ℝ G ≤ LinearMap.ker ((Lp.integralPairing P).flip z) := by
    refine Submodule.span_le.mpr fun g hg ↦ ?_
    exact (he g).trans (h g hg)
  exact fun g hg ↦ (he g).symm.trans (hsub hg)

/-- It suffices to impose the zero-expectation equations on a generating family. -/
theorem exists_equivalent_probability_iff_weakStarClosure_span [IsProbabilityMeasure P]
    (G : Set (Lp ℝ ∞ P)) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ g ∈ G, ∫ ω, g ω ∂Q = 0) ↔
    ∀ f : Lp ℝ ∞ P, 0 ≤ f →
      f ∈ Lp.weakStarClosure {x | ∃ g ∈ Submodule.span ℝ G, x ≤ g} → f = 0 := by
  rw [← exists_equivalent_probability_iff_weakStarClosure]
  refine exists_congr fun Q ↦ and_congr_right fun hQ ↦ and_congr_right fun hQP ↦ ?_
  exact and_congr_right fun hPQ ↦ (integral_zero_on_span_iff hQP hPQ G).symm

end MeasureTheory
