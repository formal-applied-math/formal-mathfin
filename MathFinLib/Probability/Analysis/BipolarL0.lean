/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.Exhaustion
public import MathFinLib.Probability.Martingales.EquivMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.WithDensity

import MathFinLib.Probability.Analysis.ConvexCombinationLimit
import MathFinLib.Probability.Analysis.MaximalInProbability
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# The bipolar theorem for nonnegative random variables

The **polar** of a set `C` of nonnegative random variables is the set `C°` of the nonnegative `h`
with `∫ g h dμ ≤ 1` for all `g ∈ C`. The integral is taken in `[0, ∞]`, so no integrability is
asked. The space of all random variables with convergence in probability is not locally convex, and
the bipolar theorem of functional analysis does not apply to it. Order replaces the missing
functionals: the bipolar `C°°` of a nonempty `C` is the smallest set of nonnegative random variables
which contains `C` and is convex, solid and closed in probability (Brannath and Schachermayer).
A set is **solid** if with `g` it contains every `f` with `0 ≤ f ≤ g`.

* **Representation.** A random variable is an almost everywhere measurable function `Ω → ℝ`. A solid
  set contains all versions of its elements, so the statements are about classes up to null sets.
* **The measure.** The theorem holds for σ-finite measures, with closedness under almost everywhere
  limits of sequences. For a finite measure this is closedness in measure. The bipolar depends only
  on the null sets of the measure.
* **Proof.** Truncations of a random variable outside a convex, solid and closed `D` are square
  integrable, and one of them lies outside `D`. Separate it in `L²` from the square integrable
  elements of `D`. Since `D` is solid, the positive part of the separating element bounds `D` as
  well. This needs no decomposition of `Ω`.
* **The decomposition of `Ω`.** By exhaustion, each set `C` of random variables on a finite measure
  space has a **bounded part**: an event on which `C` is bounded in measure, while `C` is
  unbounded on every event of positive measure in the complement. If `C` is convex and consists of
  nonnegative random variables, then the bounded part is the support of one element of `C°`. All
  elements of `C°` vanish off it, so `C°°` contains every nonnegative random variable that lives
  there, and by the bipolar theorem single elements of `C` are large there. Brannath and
  Schachermayer prove these facts in the other order and deduce the bipolar theorem from them.

## Main definitions

* `nonnegL0`: the nonnegative random variables.
* `polarL0`: the polar.
* `IsConvexSolidClosed`: convex, solid and closed sets of nonnegative random variables.
* `BoundedInMeasure`: boundedness in measure, uniform over a set of random variables.
* `HereditarilyUnbounded`, `IsBoundedPart`: the two parts of the decomposition of `Ω`.

## Main results

* `isLeast_polarL0_polarL0`, `isLeast_polarL0_polarL0_tendstoInMeasure`: the bipolar theorem.
* `isConvexSolidClosed_iff`: the convex, solid and closed sets are the sets with `C°° = C`.
* `isLeast_abs_mem_polarL0_polarL0`: the version for random variables of any sign.
* `mem_polarL0_polarL0_iff`, `mem_polarL0_polarL0_iff_exists_tendsto`: the elements of the bipolar
  are the limits of `min f cₙ` for convex combinations `cₙ` of elements of `C`.
* `polarL0_polarL0_congr_measure`: the bipolar depends only on the null sets.
* `exists_isBoundedPart`, `IsBoundedPart.ae_eq`: the bounded part exists and is unique up to null
  sets.
* `hereditarilyUnbounded_iff_exists_measure_lt_le`: a convex set is hereditarily unbounded on an
  event if and only if single elements are large there.
* `IsBoundedPart.exists_mem_polarL0`, `IsBoundedPart.mem_polarL0_polarL0_iff`: some element of the
  polar is strictly positive exactly on the bounded part, and the bipolar is unrestricted off it.
* `boundedInMeasure_iff_exists_pos_mem_polarL0`,
  `boundedInMeasure_iff_exists_isEquivProbMeasure`: a convex set is bounded in measure if and only
  if its polar has a strictly positive element, and if and only if it is bounded in `L¹(Q)` for an
  equivalent probability measure `Q` with bounded density.
* `BoundedInMeasure.exists_convexHull_tendsto_ae`,
  `IsConvexSolidClosed.exists_convexHull_tendsto_ae`: almost everywhere convergent convex
  combinations of the tails of a sequence.

## References

* [W. Brannath and W. Schachermayer, *A bipolar theorem for `L⁰₊(Ω, 𝓕, P)`*
  ][BrannathSchachermayer1999], Theorem 1.3, Corollary 1.5, Lemma 2.3 and Note 4.4
* [J.-A. Yan, *Caractérisation d'une classe d'ensembles convexes de L¹ ou H¹*][Yan1980]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Lemma A1.1

## Tags

bipolar theorem, polar, solid set, convergence in probability, bounded in probability, hereditarily
unbounded, tightness, convex combinations, duality, MSC 46E30, MSC 60F15, JEL G13
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MathFinLib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {A B : Set Ω}
  {C D : Set (Ω → ℝ)} {f g h : Ω → ℝ}

/-- The nonnegative random variables: the almost everywhere measurable real functions which are
nonnegative almost everywhere. -/
def nonnegL0 (μ : Measure Ω) : Set (Ω → ℝ) := {f | AEMeasurable f μ ∧ 0 ≤ᵐ[μ] f}

/-- The **polar** `C°` of a set `C` of nonnegative random variables: the nonnegative random
variables `h` with `∫ g h dμ ≤ 1` for all `g ∈ C`. The integral is taken in `[0, ∞]`. -/
def polarL0 (μ : Measure Ω) (C : Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {h | h ∈ nonnegL0 μ ∧ ∀ g ∈ C, ∫⁻ ω, ENNReal.ofReal (g ω * h ω) ∂μ ≤ 1}

/-- A set of nonnegative random variables which is convex, solid (with `g` it contains every
random variable `f` with `0 ≤ f ≤ g`) and closed under almost everywhere limits of sequences. -/
structure IsConvexSolidClosed (μ : Measure Ω) (D : Set (Ω → ℝ)) : Prop where
  subset : D ⊆ nonnegL0 μ
  convex : Convex ℝ D
  solid : ∀ g ∈ D, ∀ f ∈ nonnegL0 μ, f ≤ᵐ[μ] g → f ∈ D
  closed : ∀ (g : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, g n ∈ D) →
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω))) → f ∈ D

/-- A set of random variables is **bounded in measure** if for each `ε > 0` some level is reached
by the absolute value of each of its elements with measure at most `ε`. For a probability measure
this is boundedness in probability. -/
def BoundedInMeasure (μ : Measure Ω) (C : Set (Ω → ℝ)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ f ∈ C, μ {ω | (R : ℝ) ≤ |f ω|} ≤ ε

/-- `C` is **hereditarily unbounded** on `A`: it is bounded in measure on no measurable subset of
`A` of positive measure. -/
def HereditarilyUnbounded (μ : Measure Ω) (C : Set (Ω → ℝ)) (A : Set Ω) : Prop :=
  ∀ B ⊆ A, MeasurableSet B → BoundedInMeasure (μ.restrict B) C → μ B = 0

/-- `B` is a **bounded part** for `C`: `C` is bounded in measure on `B` and hereditarily unbounded
on the complement of `B`. -/
structure IsBoundedPart (μ : Measure Ω) (C : Set (Ω → ℝ)) (B : Set Ω) : Prop where
  measurableSet : MeasurableSet B
  bounded : BoundedInMeasure (μ.restrict B) C
  unbounded : HereditarilyUnbounded μ C Bᶜ

/-! ### The bipolar theorem -/

/-- The nonnegative random variables form a convex set. -/
theorem convex_nonnegL0 : Convex ℝ (nonnegL0 μ) := by
  rintro f ⟨hf, hf0⟩ g ⟨hg, hg0⟩ a b ha hb -
  refine ⟨(hf.const_smul a).add (hg.const_smul b), ?_⟩
  filter_upwards [hf0, hg0] with ω h₁ h₂
  exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)

/-- The polar of a set of nonnegative random variables is convex, solid and closed. -/
theorem isConvexSolidClosed_polarL0 (hC : C ⊆ nonnegL0 μ) :
    IsConvexSolidClosed μ (polarL0 μ C) where
  subset _ h := h.1
  convex := by
    rintro h ⟨hh, hh1⟩ k ⟨hk, hk1⟩ a b ha hb hab
    refine ⟨convex_nonnegL0 hh hk ha hb hab, fun g hg ↦ ?_⟩
    have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (g ω * h ω)) μ :=
      ((hC hg).1.mul hh.1).ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal (g ω * (a • h + b • k) ω) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal a * ENNReal.ofReal (g ω * h ω) +
            ENNReal.ofReal b * ENNReal.ofReal (g ω * k ω)) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
          refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans ENNReal.ofReal_add_le
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      _ = ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (g ω * h ω) ∂μ +
            ENNReal.ofReal b * ∫⁻ ω, ENNReal.ofReal (g ω * k ω) ∂μ := by
          rw [lintegral_add_left' (hm.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 := by gcongr; exacts [hh1 g hg, hk1 g hg]
      _ = 1 := by rw [mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  solid := by
    rintro k ⟨hk, hk1⟩ h hh hle
    refine ⟨hh, fun g hg ↦ (lintegral_mono_ae ?_).trans (hk1 g hg)⟩
    filter_upwards [hle, (hC hg).2] with ω h₁ h₂
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₁ h₂)
  closed := by
    intro k h hk hlim
    refine ⟨⟨aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hk n).1.1) hlim, ?_⟩,
      fun g hg ↦ ?_⟩
    · filter_upwards [hlim, ae_all_iff.2 fun n ↦ (hk n).1.2] with ω h₁ h₂
      exact ge_of_tendsto' h₁ h₂
    · calc ∫⁻ ω, ENNReal.ofReal (g ω * h ω) ∂μ
          = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (g ω * k n ω)) atTop ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hlim] with ω hω
            exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.const_mul _)).liminf_eq.symm
        _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (g ω * k n ω) ∂μ) atTop :=
            lintegral_liminf_le' fun n ↦ ((hC hg).1.mul (hk n).1.1).ennreal_ofReal
        _ ≤ 1 := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
            obtain ⟨n, hn⟩ := hb.exists
            exact hn.trans ((hk n).2 g hg)

/-- A larger set has a smaller polar. -/
theorem polarL0_anti (h : C ⊆ D) : polarL0 μ D ⊆ polarL0 μ C :=
  fun _ hk ↦ ⟨hk.1, fun g hg ↦ hk.2 g (h hg)⟩

theorem polarL0_subset : polarL0 μ C ⊆ nonnegL0 μ := fun _ h ↦ h.1

/-- A set of nonnegative random variables is contained in its bipolar. -/
theorem subset_polarL0_polarL0 (hC : C ⊆ nonnegL0 μ) : C ⊆ polarL0 μ (polarL0 μ C) :=
  fun g hg ↦ ⟨hC hg, fun h hh ↦ by simpa only [mul_comm] using hh.2 g hg⟩

/-- The set of all nonnegative random variables is convex, solid and closed. -/
theorem isConvexSolidClosed_nonnegL0 : IsConvexSolidClosed μ (nonnegL0 μ) := by
  simpa [polarL0] using isConvexSolidClosed_polarL0 (empty_subset (nonnegL0 μ))

/-- A solid set contains with a random variable all its versions. -/
theorem IsConvexSolidClosed.congr_ae (hD : IsConvexSolidClosed μ D) (hg : g ∈ D)
    (h : f =ᵐ[μ] g) : f ∈ D :=
  hD.solid g hg f ⟨(hD.subset hg).1.congr h.symm, (hD.subset hg).2.trans h.symm.le⟩ h.le

/-- A nonempty solid set of nonnegative random variables contains `0`. -/
theorem IsConvexSolidClosed.zero_mem (hD : IsConvexSolidClosed μ D) (hne : D.Nonempty) :
    (0 : Ω → ℝ) ∈ D :=
  let ⟨g, hg⟩ := hne
  hD.solid g hg 0 ⟨aemeasurable_const, .rfl⟩ (hD.subset hg).2

/-- Truncation in size and in space gives square integrable approximations from below. -/
private lemma exists_memLp_two_tendsto [SigmaFinite μ] (hf : f ∈ nonnegL0 μ) :
    ∃ t : ℕ → Ω → ℝ, (∀ n, t n ∈ nonnegL0 μ ∧ t n ≤ᵐ[μ] f ∧ MemLp (t n) 2 μ) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ t n ω) atTop (𝓝 (f ω)) := by
  have hm (n : ℕ) : MeasurableSet (spanningSets μ n) := measurableSet_spanningSets μ n
  have ht (n : ℕ) : AEMeasurable ((spanningSets μ n).indicator fun ω ↦ min (f ω) n) μ :=
    (hf.1.min aemeasurable_const).indicator (hm n)
  refine ⟨fun n ↦ (spanningSets μ n).indicator fun ω ↦ min (f ω) n, fun n ↦ ⟨⟨ht n, ?_⟩, ?_,
    (memLp_indicator_const 2 (hm n).nullMeasurableSet (n : ℝ)
      (.inr (measure_spanningSets_lt_top μ n).ne)).mono (ht n).aestronglyMeasurable ?_⟩, ?_⟩
  · filter_upwards [hf.2] with ω hω
    exact indicator_nonneg (fun _ _ ↦ le_min hω n.cast_nonneg) ω
  · filter_upwards [hf.2] with ω hω
    exact indicator_apply_le' (fun _ ↦ min_le_left _ _) fun _ ↦ hω
  · filter_upwards [hf.2] with ω hω
    by_cases h : ω ∈ spanningSets μ n
    · simp only [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (le_min hω n.cast_nonneg),
        Nat.abs_cast]
      exact min_le_right _ _
    · simp [h]
  · refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (f ω)
    filter_upwards [eventually_ge_atTop m,
      eventually_ge_atTop (spanningSetsIndex μ ω)] with n hn hn'
    rw [indicator_of_mem (monotone_spanningSets μ hn' (mem_spanningSetsIndex μ ω)),
      min_eq_left (hm.trans (Nat.cast_le.2 hn))]

/-- The separation argument: a nonempty convex, solid and closed set contains its bipolar. -/
private lemma IsConvexSolidClosed.polarL0_polarL0_subset [SigmaFinite μ]
    (hD : IsConvexSolidClosed μ D) (hne : D.Nonempty) : polarL0 μ (polarL0 μ D) ⊆ D := by
  intro f hf
  by_contra hfD
  obtain ⟨t, ht, htlim⟩ := exists_memLp_two_tendsto hf.1
  obtain ⟨n, hn⟩ : ∃ n, t n ∉ D := by
    by_contra! H
    exact hfD (hD.closed t f H htlim)
  -- separate the truncation from the square integrable elements of `D`
  let K : Set (Lp ℝ 2 μ) := {k | (k : Ω → ℝ) ∈ D}
  have hK : Convex ℝ K := fun k hk l hl a b ha hb hab ↦
    hD.congr_ae (hD.convex hk hl ha hb hab) <|
      (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul a k).add (Lp.coeFn_smul b l))
  have hKc : IsClosed K := by
    refine IsSeqClosed.isClosed fun k l hk hl ↦ ?_
    obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
    exact hD.closed _ _ (fun i ↦ hk (φ i)) hφ
  have mem_K {s : Ω → ℝ} (hs : MemLp s 2 μ) : hs.toLp s ∈ K ↔ s ∈ D :=
    ⟨fun h ↦ hD.congr_ae h hs.coeFn_toLp.symm, fun h ↦ hD.congr_ae h hs.coeFn_toLp⟩
  obtain ⟨F, u, hFu, huF⟩ := geometric_hahn_banach_closed_point hK hKc
    (mt (mem_K (ht n).2.2).1 hn)
  obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).surjective F
  have hF {s : Ω → ℝ} (hs : MemLp s 2 μ) :
      InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) z (hs.toLp s) = ∫ ω, s ω * z ω ∂μ := by
    rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hs.coeFn_toLp] with ω hω
    simp [hω]
  have hu : 0 < u := by
    have h0 := hFu _ ((mem_K (MemLp.zero' (p := 2) (μ := μ))).2 (hD.zero_mem hne))
    rwa [hF, show (∫ ω, (0 : ℝ) * z ω ∂μ) = 0 by simp] at h0
  -- the positive part of the separating element, normalised
  let h : Ω → ℝ := fun ω ↦ u⁻¹ * max (z ω) 0
  have hz : Measurable z := (Lp.stronglyMeasurable z).measurable
  have hhm : Measurable h := (hz.max measurable_const).const_mul _
  have hh0 (ω : Ω) : 0 ≤ h ω := mul_nonneg (inv_nonneg.2 hu.le) (le_max_right _ _)
  have hh : h ∈ nonnegL0 μ := ⟨hhm.aemeasurable, ae_of_all _ hh0⟩
  have hpair {s : Ω → ℝ} (hs : MemLp s 2 μ) (hs0 : 0 ≤ᵐ[μ] s) :
      ∫⁻ ω, ENNReal.ofReal (s ω * h ω) ∂μ = ENNReal.ofReal (u⁻¹ * ∫ ω, s ω * max (z ω) 0 ∂μ) := by
    have hi : Integrable (fun ω ↦ s ω * max (z ω) 0) μ := hs.integrable_mul (Lp.memLp z).pos_part
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)]
    · refine lintegral_congr fun ω ↦ ?_
      congr 1
      ring
    · filter_upwards [hs0] with ω hω
      exact mul_nonneg (inv_nonneg.2 hu.le) (mul_nonneg hω (le_max_right _ _))
  have hhD : h ∈ polarL0 μ D := by
    refine ⟨hh, fun g hg ↦ ?_⟩
    obtain ⟨s, hs, hslim⟩ := exists_memLp_two_tendsto (hD.subset hg)
    have hcl := isConvexSolidClosed_polarL0 (singleton_subset_iff.2 hh)
    refine (lintegral_congr fun ω ↦ by rw [mul_comm]).trans_le <|
      (hcl.closed s g (fun m ↦ ⟨(hs m).1, ?_⟩) hslim).2 h rfl
    rintro _ rfl
    have hsD : s m ∈ D := hD.solid g hg _ (hs m).1 (hs m).2.1
    -- cut `s m` off where the separating element is negative
    have hset : MeasurableSet {ω | 0 ≤ z ω} := measurableSet_le measurable_const hz
    have hcut := (hs m).2.2.indicator hset.nullMeasurableSet
    have hcutD : {ω | 0 ≤ z ω}.indicator (s m) ∈ D := by
      refine hD.solid _ hsD _ ⟨(hs m).1.1.indicator hset, ?_⟩ ?_
      · filter_upwards [(hs m).1.2] with ω hω
        exact indicator_nonneg (fun _ _ ↦ hω) ω
      · filter_upwards [(hs m).1.2] with ω hω
        exact indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ hω
    have hlt := hFu _ ((mem_K hcut).2 hcutD)
    rw [hF] at hlt
    simp only [mul_comm (h _)]
    rw [hpair (hs m).2.2 (hs m).1.2]
    refine ENNReal.ofReal_le_one.2 ?_
    rw [inv_mul_le_iff₀ hu, mul_one]
    refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans_le hlt.le
    by_cases hω : 0 ≤ z ω
    · simp [indicator, hω]
    · simp [indicator, hω, max_eq_right (not_le.1 hω).le]
  -- `h` separates `f` from `D`
  have h1 : ∫⁻ ω, ENNReal.ofReal (t n ω * h ω) ∂μ ≤ 1 := by
    refine (lintegral_mono_ae ?_).trans (hf.2 h hhD)
    filter_upwards [(ht n).2.1] with ω hω
    rw [mul_comm (h ω)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hω (hh0 ω))
  rw [hpair (ht n).2.2 (ht n).1.2, ENNReal.ofReal_le_one, inv_mul_le_iff₀ hu, mul_one] at h1
  rw [hF] at huF
  refine absurd (huF.trans_le ((integral_mono_ae ?_ ?_ ?_).trans h1)) (lt_irrefl u)
  · exact (ht n).2.2.integrable_mul (Lp.memLp z)
  · exact (ht n).2.2.integrable_mul (Lp.memLp z).pos_part
  · filter_upwards [(ht n).1.2] with ω hω
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hω

/-- **The bipolar theorem.** Let `C` be a nonempty set of nonnegative random variables on a σ-finite
measure space. Its bipolar `C°°` is the smallest set of nonnegative random variables which contains
`C` and is convex, solid and closed under almost everywhere limits of sequences. -/
theorem isLeast_polarL0_polarL0 [SigmaFinite μ] (hC : C ⊆ nonnegL0 μ) (hne : C.Nonempty) :
    IsLeast {D | C ⊆ D ∧ IsConvexSolidClosed μ D} (polarL0 μ (polarL0 μ C)) :=
  ⟨⟨subset_polarL0_polarL0 hC, isConvexSolidClosed_polarL0 polarL0_subset⟩, fun _ hD ↦
    (polarL0_anti (polarL0_anti hD.1)).trans (hD.2.polarL0_polarL0_subset (hne.mono hD.1))⟩

/-- A nonempty set of random variables on a σ-finite measure space is convex, solid and closed, and
consists of nonnegative ones, exactly when it is its own bipolar. -/
theorem isConvexSolidClosed_iff [SigmaFinite μ] (hne : C.Nonempty) :
    IsConvexSolidClosed μ C ↔ polarL0 μ (polarL0 μ C) = C :=
  ⟨fun h ↦ (h.polarL0_polarL0_subset hne).antisymm (subset_polarL0_polarL0 h.subset),
    fun h ↦ h ▸ isConvexSolidClosed_polarL0 polarL0_subset⟩

/-- **The bipolar theorem for random variables of any sign.** Let `C` be a nonempty set of random
variables on a σ-finite measure space. The random variables `f` for which `|f|` belongs to the
bipolar of `{|g| : g ∈ C}` form the smallest set of random variables which contains `C`, is convex
and closed under almost everywhere limits of sequences, and contains with `g` every random variable
`f` with `|f| ≤ |g|`. -/
theorem isLeast_abs_mem_polarL0_polarL0 [SigmaFinite μ] (hC : ∀ f ∈ C, AEMeasurable f μ)
    (hne : C.Nonempty) :
    IsLeast {D : Set (Ω → ℝ) | C ⊆ D ∧ (∀ f ∈ D, AEMeasurable f μ) ∧ Convex ℝ D ∧
      (∀ g ∈ D, ∀ f, AEMeasurable f μ → |f| ≤ᵐ[μ] |g| → f ∈ D) ∧
      ∀ (g : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, g n ∈ D) →
        (∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω))) → f ∈ D}
      {f | AEMeasurable f μ ∧ |f| ∈ polarL0 μ (polarL0 μ (abs '' C))} := by
  have habs {f : Ω → ℝ} (hf : AEMeasurable f μ) : |f| ∈ nonnegL0 μ :=
    ⟨hf.norm, ae_of_all _ fun ω ↦ abs_nonneg (f ω)⟩
  have hC' : abs '' C ⊆ nonnegL0 μ := by
    rintro _ ⟨f, hf, rfl⟩
    exact habs (hC f hf)
  have hP := isConvexSolidClosed_polarL0 (polarL0_subset (μ := μ) (C := abs '' C))
  refine ⟨⟨fun f hf ↦ ⟨hC f hf, subset_polarL0_polarL0 hC' (mem_image_of_mem _ hf)⟩,
    fun f hf ↦ hf.1, ?_, ?_, ?_⟩, ?_⟩
  · rintro f ⟨hf, hf'⟩ g ⟨hg, hg'⟩ a b ha hb hab
    have hm := (hf.const_smul a).add (hg.const_smul b)
    refine ⟨hm, hP.solid _ (hP.convex hf' hg' ha hb hab) _ (habs hm) (ae_of_all _ fun ω ↦ ?_)⟩
    refine (abs_add_le _ _).trans_eq ?_
    simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  · exact fun g hg f hf hle ↦ ⟨hf, hP.solid _ hg.2 _ (habs hf) hle⟩
  · intro g f hg hlim
    refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hg n).1) hlim,
      hP.closed _ _ (fun n ↦ (hg n).2) ?_⟩
    filter_upwards [hlim] with ω hω using hω.abs
  · rintro D ⟨hCD, hDm, hDc, hDs, hDl⟩ f ⟨hf, hf'⟩
    have hD : IsConvexSolidClosed μ (D ∩ nonnegL0 μ) :=
      ⟨inter_subset_right, hDc.inter convex_nonnegL0,
        fun g hg k hk hle ↦ ⟨hDs g hg.1 k hk.1 (by
          filter_upwards [hle, hk.2] with ω h₁ h₂ using abs_le_abs_of_nonneg h₂ h₁), hk⟩,
        fun g k hg hlim ↦ ⟨hDl g k (fun n ↦ (hg n).1) hlim,
          isConvexSolidClosed_nonnegL0.closed g k (fun n ↦ (hg n).2) hlim⟩⟩
    have hsub : abs '' C ⊆ D ∩ nonnegL0 μ := by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨hDs g (hCD hg) _ (habs (hC g hg)).1 (ae_of_all _ fun ω ↦ (abs_abs (g ω)).le),
        habs (hC g hg)⟩
    exact hDs _ ((isLeast_polarL0_polarL0 hC' (hne.image _)).2 ⟨hsub, hD⟩ hf').1 f hf
      (ae_of_all _ fun ω ↦ (abs_abs (f ω)).ge)

/-- On a finite measure space, a set of nonnegative random variables is closed under almost
everywhere limits of sequences if and only if it is closed under limits in measure. -/
theorem forall_tendsto_ae_iff_forall_tendstoInMeasure [IsFiniteMeasure μ] (hD : D ⊆ nonnegL0 μ) :
    (∀ (g : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, g n ∈ D) →
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω))) → f ∈ D) ↔
    ∀ (g : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, g n ∈ D) → TendstoInMeasure μ g atTop f → f ∈ D := by
  refine ⟨fun h g f hg hlim ↦ ?_, fun h g f hg hlim ↦ h g f hg
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hD (hg n)).1.aestronglyMeasurable) hlim)⟩
  obtain ⟨φ, -, hφ⟩ := hlim.exists_seq_tendsto_ae
  exact h _ f (fun n ↦ hg (φ n)) hφ

/-- On a finite measure space, closedness under almost everywhere limits of sequences may be
replaced by closedness under limits in measure: in probability, for a probability measure. -/
theorem isConvexSolidClosed_iff_tendstoInMeasure [IsFiniteMeasure μ] :
    IsConvexSolidClosed μ D ↔ D ⊆ nonnegL0 μ ∧ Convex ℝ D ∧
      (∀ g ∈ D, ∀ f ∈ nonnegL0 μ, f ≤ᵐ[μ] g → f ∈ D) ∧
      ∀ (g : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, g n ∈ D) → TendstoInMeasure μ g atTop f → f ∈ D :=
  ⟨fun h ↦ ⟨h.subset, h.convex, h.solid,
    (forall_tendsto_ae_iff_forall_tendstoInMeasure h.subset).1 h.closed⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, (forall_tendsto_ae_iff_forall_tendstoInMeasure h.1).2 h.2.2.2⟩⟩

/-- **The bipolar theorem with closedness in probability.** Let `C` be a nonempty set of nonnegative
random variables on a probability space, or on a finite measure space. The set `C°°` of all
nonnegative `f` with `∫ h f dμ ≤ 1` for each `h` in the polar of `C` is the smallest set of
nonnegative random variables which contains `C` and is convex, solid and closed in measure. -/
theorem isLeast_polarL0_polarL0_tendstoInMeasure [IsFiniteMeasure μ] (hC : C ⊆ nonnegL0 μ)
    (hne : C.Nonempty) :
    IsLeast {D | C ⊆ D ∧ D ⊆ nonnegL0 μ ∧ Convex ℝ D ∧
      (∀ g ∈ D, ∀ f ∈ nonnegL0 μ, f ≤ᵐ[μ] g → f ∈ D) ∧
      ∀ (g : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, g n ∈ D) → TendstoInMeasure μ g atTop f → f ∈ D}
      (polarL0 μ (polarL0 μ C)) := by
  simpa only [isConvexSolidClosed_iff_tendstoInMeasure] using isLeast_polarL0_polarL0 hC hne

/-- The polar of a set of nonnegative random variables is its own bipolar. -/
theorem polarL0_polarL0_polarL0 (hC : C ⊆ nonnegL0 μ) :
    polarL0 μ (polarL0 μ (polarL0 μ C)) = polarL0 μ C :=
  (polarL0_anti (subset_polarL0_polarL0 hC)).antisymm (subset_polarL0_polarL0 polarL0_subset)

/-- A set and its convex hull have the same polar. -/
theorem polarL0_convexHull (hC : C ⊆ nonnegL0 μ) :
    polarL0 μ (convexHull ℝ C) = polarL0 μ C := by
  refine (polarL0_anti (subset_convexHull ℝ C)).antisymm fun h hh ↦ ⟨hh.1, fun g hg ↦ ?_⟩
  have hsub : C ⊆ polarL0 μ {h} := fun k hk ↦ ⟨hC hk, by
    rintro _ rfl
    simpa only [mul_comm] using hh.2 k hk⟩
  simpa only [mul_comm] using (convexHull_min hsub
    (isConvexSolidClosed_polarL0 (singleton_subset_iff.2 hh.1)).convex hg).2 h rfl

private lemma IsConvexSolidClosed.congr_measure (h₁ : μ ≪ ν) (h₂ : ν ≪ μ)
    (hD : IsConvexSolidClosed μ D) : IsConvexSolidClosed ν D where
  subset _ hf := ⟨(hD.subset hf).1.mono_ac h₂, h₂.ae_le (hD.subset hf).2⟩
  convex := hD.convex
  solid g hg f hf hle := hD.solid g hg f ⟨hf.1.mono_ac h₁, h₁.ae_le hf.2⟩ (h₁.ae_le hle)
  closed g f hg hlim := hD.closed g f hg (h₁.ae_le hlim)

/-- **The bipolar depends only on the null sets** of the measure. -/
theorem polarL0_polarL0_congr_measure [SigmaFinite μ] [SigmaFinite ν] (h₁ : μ ≪ ν) (h₂ : ν ≪ μ)
    (hC : C ⊆ nonnegL0 μ) : polarL0 μ (polarL0 μ C) = polarL0 ν (polarL0 ν C) := by
  have key {ρ : Measure Ω} : polarL0 ρ (insert 0 C) = polarL0 ρ C :=
    (polarL0_anti (subset_insert _ _)).antisymm fun h hh ↦ ⟨hh.1, by
      rintro g (rfl | hg)
      · simp
      · exact hh.2 g hg⟩
  have hμ : insert 0 C ⊆ nonnegL0 μ := insert_subset ⟨aemeasurable_const, .rfl⟩ hC
  have hν : insert 0 C ⊆ nonnegL0 ν :=
    fun f hf ↦ ⟨(hμ hf).1.mono_ac h₂, h₂.ae_le (hμ hf).2⟩
  rw [← key (ρ := μ), ← key (ρ := ν)]
  refine (isLeast_polarL0_polarL0 hμ (insert_nonempty _ _)).unique ?_
  convert isLeast_polarL0_polarL0 hν (insert_nonempty _ _) using 3 with D
  exact and_congr_right fun _ ↦ ⟨IsConvexSolidClosed.congr_measure h₁ h₂,
    IsConvexSolidClosed.congr_measure h₂ h₁⟩

/-- **The elements of the bipolar.** For a finite measure, `f` belongs to the bipolar of a nonempty
set `C` exactly when convex combinations of elements of `C` exceed `f - ε` outside an event of
measure `ε`, for each `ε > 0`. -/
theorem mem_polarL0_polarL0_iff [IsFiniteMeasure μ] (hC : C ⊆ nonnegL0 μ) (hne : C.Nonempty) :
    f ∈ polarL0 μ (polarL0 μ C) ↔ f ∈ nonnegL0 μ ∧
      ∀ ε : ℝ, 0 < ε → ∃ c ∈ convexHull ℝ C, μ {ω | ε ≤ f ω - c ω} ≤ ENNReal.ofReal ε := by
  have hhalf {ε : ℝ} (hε : 0 < ε) {s t : Set Ω} (hs : μ s ≤ ENNReal.ofReal (ε / 2))
      (ht : μ t ≤ ENNReal.ofReal (ε / 2)) : μ (s ∪ t) ≤ ENNReal.ofReal ε := by
    refine (measure_union_le s t).trans ((add_le_add hs ht).trans_eq ?_)
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  constructor
  · -- the right-hand side describes a convex, solid and closed set
    refine fun hf ↦ mem_of_subset_of_mem (s₂ := {f | f ∈ nonnegL0 μ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c ∈ convexHull ℝ C, μ {ω | ε ≤ f ω - c ω} ≤ ENNReal.ofReal ε})
      ((isLeast_polarL0_polarL0 hC hne).2
      ⟨fun g hg ↦ ⟨hC hg, fun ε hε ↦ ⟨g, subset_convexHull ℝ C hg, ?_⟩⟩,
        fun g hg ↦ hg.1, ?_, ?_, ?_⟩) hf
    · simp [hε.not_ge]
    · rintro g ⟨hg, hg'⟩ k ⟨hk, hk'⟩ a b ha hb hab
      refine ⟨convex_nonnegL0 hg hk ha hb hab, fun ε hε ↦ ?_⟩
      obtain ⟨c, hc, hc'⟩ := hg' (ε / 2) (half_pos hε)
      obtain ⟨d, hd, hd'⟩ := hk' (ε / 2) (half_pos hε)
      refine ⟨a • c + b • d, convex_convexHull ℝ C hc hd ha hb hab,
        (measure_mono fun ω hω ↦ ?_).trans (hhalf hε hc' hd')⟩
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_le, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at h hω
      nlinarith [mul_le_mul_of_nonneg_left h.1.le ha, mul_le_mul_of_nonneg_left h.2.le hb]
    · rintro g ⟨-, hg'⟩ k hk hle
      refine ⟨hk, fun ε hε ↦ ?_⟩
      obtain ⟨c, hc, hc'⟩ := hg' ε hε
      refine ⟨c, hc, (measure_mono_ae ?_).trans hc'⟩
      filter_upwards [hle] with ω hω (h : ε ≤ k ω - c ω)
      exact h.trans (sub_le_sub_right hω _)
    · intro g k hg hlim
      have hk : k ∈ nonnegL0 μ :=
        isConvexSolidClosed_nonnegL0.closed g k (fun n ↦ (hg n).1) hlim
      refine ⟨hk, fun ε hε ↦ ?_⟩
      have hm := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae
        (fun n ↦ (hg n).1.1.aestronglyMeasurable) hlim) (ε / 2) (half_pos hε)
      obtain ⟨n, hn⟩ := (hm.eventually_le_const
        (ENNReal.ofReal_pos.2 (half_pos hε))).exists
      obtain ⟨c, hc, hc'⟩ := (hg n).2 (ε / 2) (half_pos hε)
      refine ⟨c, hc, (measure_mono fun ω hω ↦ ?_).trans (hhalf hε hn hc')⟩
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.dist_eq] at h hω
      linarith [(abs_lt.1 h.1).1]
  · rintro ⟨hf, H⟩
    have hP := isConvexSolidClosed_polarL0 (polarL0_subset (μ := μ) (C := C))
    have hsub : convexHull ℝ C ⊆ polarL0 μ (polarL0 μ C) :=
      convexHull_min (subset_polarL0_polarL0 hC) hP.convex
    choose c hc hc' using fun n : ℕ ↦ H (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    refine (isConvexSolidClosed_iff_tendstoInMeasure.1 hP).2.2.2 (fun n ω ↦ min (f ω) (c n ω)) f
      (fun n ↦ hP.solid _ (hsub (hc n)) _ ⟨hf.1.min (hsub (hc n)).1.1, ?_⟩
        (ae_of_all _ fun ω ↦ min_le_right _ _)) ?_
    · filter_upwards [hf.2, (hsub (hc n)).1.2] with ω h₁ h₂ using le_min h₁ h₂
    · exact tendstoInMeasure_min_of_eventually_measure_le fun ε hε ↦ by
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε]
          with n hn using (measure_mono fun ω h ↦ hn.trans h).trans
            ((hc' n).trans (ENNReal.ofReal_le_ofReal hn))

/-- **The bipolar as a set of limits.** For a σ-finite measure, `f` belongs to the bipolar of a
nonempty set `C` exactly when `min f cₙ → f` almost everywhere for some convex combinations `cₙ` of
elements of `C`. -/
theorem mem_polarL0_polarL0_iff_exists_tendsto [SigmaFinite μ] (hC : C ⊆ nonnegL0 μ)
    (hne : C.Nonempty) :
    f ∈ polarL0 μ (polarL0 μ C) ↔ f ∈ nonnegL0 μ ∧ ∃ c : ℕ → Ω → ℝ,
      (∀ n, c n ∈ convexHull ℝ C) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ min (f ω) (c n ω)) atTop (𝓝 (f ω)) := by
  have hP := isConvexSolidClosed_polarL0 (polarL0_subset (μ := μ) (C := C))
  have hsub : convexHull ℝ C ⊆ polarL0 μ (polarL0 μ C) :=
    convexHull_min (subset_polarL0_polarL0 hC) hP.convex
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    have h₁ := absolutelyContinuous_toFinite μ
    have h₂ := toFinite_absolutelyContinuous μ
    rw [polarL0_polarL0_congr_measure h₁ h₂ hC] at hf
    have hf' := (mem_polarL0_polarL0_iff (fun g hg ↦ ⟨(hC hg).1.mono_ac h₂,
      h₂.ae_le (hC hg).2⟩) hne).1 hf
    choose c hc hc' using fun n : ℕ ↦ hf'.2 (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hlim : TendstoInMeasure μ.toFinite (fun n ω ↦ min (f ω) (c n ω)) atTop f :=
      tendstoInMeasure_min_of_eventually_measure_le fun ε hε ↦ by
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε]
          with n hn using (measure_mono fun ω h ↦ hn.trans h).trans
            ((hc' n).trans (ENNReal.ofReal_le_ofReal hn))
    obtain ⟨φ, -, hφ⟩ := hlim.exists_seq_tendsto_ae
    exact ⟨fun n ↦ c (φ n), fun n ↦ hc _, h₁.ae_le hφ⟩
  · rintro ⟨hf, c, hc, hlim⟩
    refine hP.closed _ f (fun n ↦ hP.solid _ (hsub (hc n)) _ ⟨hf.1.min (hsub (hc n)).1.1, ?_⟩
        (ae_of_all _ fun ω ↦ min_le_right _ _)) hlim
    filter_upwards [hf.2, (hsub (hc n)).1.2] with ω h₁ h₂ using le_min h₁ h₂

/-! ### The bounded and the hereditarily unbounded part -/

theorem nonnegL0_mono_ac (h : ν ≪ μ) : nonnegL0 μ ⊆ nonnegL0 ν :=
  fun _ hf ↦ ⟨hf.1.mono_ac h, h.ae_le hf.2⟩

theorem polarL0_mono_measure (h : ν ≤ μ) : polarL0 μ C ⊆ polarL0 ν C := fun _ hk ↦
  ⟨nonnegL0_mono_ac h.absolutelyContinuous hk.1, fun g hg ↦
    (lintegral_mono' h le_rfl).trans (hk.2 g hg)⟩

/-- Boundedness in measure passes to finite measures without new null sets. -/
theorem BoundedInMeasure.mono_ac [IsFiniteMeasure ν] (hC : BoundedInMeasure μ C)
    (h : ν ≪ μ) : BoundedInMeasure ν C := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := exists_forall_measure_le_of_absolutelyContinuous h hε
  exact (hC δ hδ).imp fun R hR f hf ↦ H _ (hR f hf)

theorem BoundedInMeasure.mono (hC : BoundedInMeasure μ C) (h : D ⊆ C) :
    BoundedInMeasure μ D :=
  fun ε hε ↦ (hC ε hε).imp fun _ hR f hf ↦ hR f (h hf)

/-- Boundedness in measure of a set of random variables is tightness of their laws. -/
theorem boundedInMeasure_iff_isTightMeasureSet (hC : ∀ f ∈ C, AEMeasurable f μ) :
    BoundedInMeasure μ C ↔ IsTightMeasureSet ((fun f ↦ μ.map f) '' C) := by
  simp only [isTightMeasureSet_iff_exists_isCompact_measure_compl_le, forall_mem_image]
  refine forall₂_congr fun ε _ ↦ ⟨fun ⟨R, hR⟩ ↦ ⟨Metric.closedBall 0 R,
    isCompact_closedBall _ _, fun f hf ↦ ?_⟩, fun ⟨K, hK, H⟩ ↦ ?_⟩
  · rw [Measure.map_apply_of_aemeasurable (hC f hf) measurableSet_closedBall.compl]
    refine (measure_mono fun ω hω ↦ ?_).trans (hR f hf)
    simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hω)).le
  · obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨r.toNNReal + 1, fun f hf ↦ (measure_mono fun ω hω ↦ ?_).trans
      ((Measure.le_map_apply (hC f hf) _).trans (H hf))⟩
    refine fun hfK ↦ (lt_add_one r).not_ge ?_
    have h1 : |f ω| ≤ r := by simpa using hr hfK
    have h2 : (r.toNNReal : ℝ) + 1 ≤ |f ω| := by exact_mod_cast hω
    exact (add_le_add_left (Real.le_coe_toNNReal r) 1).trans (h2.trans h1)

/-- Markov's inequality: a set which is bounded in `L¹` is bounded in measure. -/
theorem boundedInMeasure_of_lintegral_le (hC : C ⊆ nonnegL0 μ) {K : ℝ≥0}
    (hK : ∀ f ∈ C, ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ K) : BoundedInMeasure μ C := by
  intro ε hε
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top ENNReal.coe_ne_top hε.ne')
  refine ⟨n + 1, fun f hf ↦ ?_⟩
  calc μ {ω | ((n + 1 : ℝ≥0) : ℝ) ≤ |f ω|}
      ≤ μ {ω | (n + 1 : ℝ≥0∞) ≤ ENNReal.ofReal (f ω)} := by
        refine measure_mono_ae ?_
        filter_upwards [(hC hf).2] with ω h0 (hω : _ ≤ |f ω|)
        rw [abs_of_nonneg h0] at hω
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hω)
        rw [ENNReal.ofReal_coe_nnreal]
        norm_cast
    _ ≤ (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) / (n + 1) :=
        meas_ge_le_lintegral_div (hC hf).1.ennreal_ofReal (by simp) (by finiteness)
    _ ≤ K / (n + 1) := by gcongr; exact hK f hf
    _ ≤ ε := by
        refine ENNReal.div_le_of_le_mul (((ENNReal.div_le_iff_le_mul (.inl hε.ne')
          (.inr (bot_le.trans_lt hn).ne')).1 hn.le).trans ?_)
        rw [mul_comm]
        gcongr
        exact le_self_add

/-- The mean of a nonnegative random variable under a nonnegative density. -/
theorem lintegral_ofReal_withDensity (hf : f ∈ nonnegL0 μ) (hh : h ∈ nonnegL0 μ) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) =
      ∫⁻ ω, ENNReal.ofReal (f ω * h ω) ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ hh.1.ennreal_ofReal hf.1.ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.2] with ω hω
  rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul hω]

/-- A set with a strictly positive element in its polar is bounded in measure. -/
theorem boundedInMeasure_of_pos_mem_polarL0 [IsFiniteMeasure μ] (hC : C ⊆ nonnegL0 μ)
    (hh : h ∈ polarL0 μ C) (hpos : ∀ᵐ ω ∂μ, 0 < h ω) : BoundedInMeasure μ C :=
  (boundedInMeasure_of_lintegral_le (K := 1)
    (hC.trans (nonnegL0_mono_ac (withDensity_absolutelyContinuous μ _)))
    fun f hf ↦ (lintegral_ofReal_withDensity (hC hf) hh.1).trans_le (hh.2 f hf)).mono_ac
    (absolutelyContinuous_withDensity_ofReal μ hh.1.1 hpos)

/-- **The bounded part exists**: for each set `C` of random variables on a finite measure space,
`Ω` splits into an event on which `C` is bounded in measure and one on which `C` is hereditarily
unbounded. -/
theorem exists_isBoundedPart [IsFiniteMeasure μ] (C : Set (Ω → ℝ)) :
    ∃ B, IsBoundedPart μ C B := by
  suffices H : ∀ B : ℕ → Set Ω, (∀ n, MeasurableSet (B n) ∧ BoundedInMeasure (μ.restrict (B n)) C) →
      BoundedInMeasure (μ.restrict (⋃ n, B n)) C by
    obtain ⟨B, ⟨hB, hb⟩, hmax⟩ := exists_mem_forall_ae_le (μ := μ)
      (𝒮 := {B | MeasurableSet B ∧ BoundedInMeasure (μ.restrict B) C})
      ⟨∅, .empty, by simp [BoundedInMeasure]⟩ (fun _ h ↦ h.1)
      fun B hB ↦ ⟨.iUnion fun n ↦ (hB n).1, H B hB⟩
    exact ⟨B, hB, hb, fun A hAB hA hA' ↦ measure_eq_zero_iff_ae_notMem.2 <| by
      filter_upwards [hmax A ⟨hA, hA'⟩] with ω h hω using hAB hω (h hω)⟩
  intro B hB ε hε
  -- all but a small part of the union is covered by finitely many of the sets
  obtain ⟨m, hm⟩ := exists_measure_iInter_lt (μ := μ) (s := fun n ↦ (⋃ i, B i) \ B n)
    (fun n ↦ ((MeasurableSet.iUnion fun i ↦ (hB i).1).diff (hB n).1).nullMeasurableSet)
    (ENNReal.half_pos hε.ne') ⟨0, measure_ne_top _ _⟩ (by
      rw [← sdiff_iUnion, Set.sdiff_self])
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hε.ne').ne' ℕ
  choose R hR using fun n ↦ (hB n).2 (δ n) (hδ n)
  refine ⟨(Finset.range (m + 1)).sup R, fun f hf ↦ ?_⟩
  rw [Measure.restrict_apply' (.iUnion fun n ↦ (hB n).1)]
  calc μ ({ω | (((Finset.range (m + 1)).sup R : ℝ≥0) : ℝ) ≤ |f ω|} ∩ ⋃ n, B n)
      ≤ μ ((⋂ n ≤ m, (⋃ i, B i) \ B n) ∪
          ⋃ n ∈ Finset.range (m + 1), {ω | (R n : ℝ) ≤ |f ω|} ∩ B n) := by
        refine measure_mono fun ω ⟨h₁, h₂⟩ ↦ ?_
        by_cases h : ∃ n ≤ m, ω ∈ B n
        · obtain ⟨n, hn, hω⟩ := h
          have hn' := Finset.mem_range_succ_iff.2 hn
          exact .inr (mem_biUnion hn'
            ⟨(NNReal.coe_le_coe.2 (Finset.le_sup hn')).trans h₁, hω⟩)
        · push Not at h
          exact .inl (mem_iInter₂.2 fun n hn ↦ ⟨h₂, h n hn⟩)
    _ ≤ ε / 2 + ∑ n ∈ Finset.range (m + 1), δ n := by
        refine (measure_union_le _ _).trans (add_le_add hm.le
          ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)))
        rw [← Measure.restrict_apply' (hB n).1]
        exact hR n f hf
    _ ≤ ε / 2 + ε / 2 := by gcongr; exact (sum_le_tsum _).trans hsum.le
    _ = ε := ENNReal.add_halves ε

/-- The bounded part is unique up to null sets. -/
theorem IsBoundedPart.ae_eq (hA : IsBoundedPart μ C A) (hB : IsBoundedPart μ C B) :
    A =ᵐ[μ] B := by
  have key {A B : Set Ω} (hA : IsBoundedPart μ C A) (hB : IsBoundedPart μ C B) : μ (A \ B) = 0 :=
    hB.unbounded _ (fun _ h ↦ h.2) (hA.measurableSet.diff hB.measurableSet) fun ε hε ↦
      (hA.bounded ε hε).imp fun R hR f hf ↦
        (Measure.restrict_mono_set μ sdiff_subset _).trans (hR f hf)
  exact ae_eq_set.2 ⟨key hA hB, key hB hA⟩

/-! ### The polar and the bounded part -/

/-- The elements of the polar vanish almost everywhere where the set is hereditarily unbounded. -/
theorem HereditarilyUnbounded.ae_eq_zero_of_mem_polarL0 [IsFiniteMeasure μ]
    (hA : HereditarilyUnbounded μ C A) (hAm : MeasurableSet A) (hC : C ⊆ nonnegL0 μ)
    (hh : h ∈ polarL0 μ C) : ∀ᵐ ω ∂μ, ω ∈ A → h ω = 0 := by
  have hm : MeasurableSet (A ∩ {ω | 0 < hh.1.1.mk h ω}) :=
    hAm.inter (measurableSet_lt measurable_const hh.1.1.measurable_mk)
  have h0 := hA _ inter_subset_left hm (boundedInMeasure_of_pos_mem_polarL0
    (hC.trans (nonnegL0_mono_ac Measure.restrict_le_self.absolutelyContinuous))
    (polarL0_mono_measure Measure.restrict_le_self hh) (by
      filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hh.1.1.ae_eq_mk] with ω h₁ h₂
      exact h₂.symm ▸ h₁.2))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hh.1.1.ae_eq_mk, hh.1.2] with ω h₁ h₂ h₃ h₄
  exact le_antisymm (not_lt.1 fun h' ↦ h₁ ⟨h₄, h'.trans_eq h₂⟩) h₃

/-- On an event where the elements of the polar vanish, single elements of a convex set are large.
-/
private lemma exists_measure_lt_le_of_ae_eq_zero [IsFiniteMeasure μ] (hC : C ⊆ nonnegL0 μ)
    (hconv : Convex ℝ C) (hne : C.Nonempty) (hA : MeasurableSet A)
    (hvan : ∀ k ∈ polarL0 μ C, ∀ᵐ ω ∂μ, ω ∈ A → k ω = 0) (R : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f ∈ C, μ (A ∩ {ω | f ω < R}) ≤ ε := by
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ENNReal.ofReal δ ≤ ε := by
    have hm : min ε 1 ≠ ∞ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top |>.ne
    exact ⟨(min ε 1).toReal, ENNReal.toReal_pos (lt_min hε one_pos).ne' hm,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp),
      (ENNReal.ofReal_toReal hm).trans_le (min_le_left _ _)⟩
  -- every constant multiple of the indicator of `A` is in the bipolar
  have hf : A.indicator (fun _ ↦ |R| + 1) ∈ polarL0 μ (polarL0 μ C) := by
    refine ⟨⟨(measurable_const.indicator hA).aemeasurable,
      ae_of_all _ fun ω ↦ indicator_nonneg (fun _ _ ↦ by positivity) ω⟩, fun k hk ↦ ?_⟩
    refine (lintegral_congr_ae ?_).trans_le (lintegral_zero.trans_le zero_le_one)
    filter_upwards [hvan k hk] with ω hω
    by_cases h : ω ∈ A <;> simp [h, hω]
  obtain ⟨c, hc, hc'⟩ := ((mem_polarL0_polarL0_iff hC hne).1 hf).2 δ hδ0
  rw [hconv.convexHull_eq] at hc
  refine ⟨c, hc, (measure_mono fun ω hω ↦ ?_).trans (hc'.trans hδε)⟩
  have h1 : c ω < R := hω.2
  simp only [mem_ofPred_eq, indicator_of_mem hω.1]
  linarith [le_abs_self R]

private lemma hereditarilyUnbounded_of_exists_measure_lt_le [IsFiniteMeasure μ]
    (hlarge : ∀ (R : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ f ∈ C, μ (A ∩ {ω | f ω < R}) ≤ ε) :
    HereditarilyUnbounded μ C A := by
  intro B hBA hB hb
  by_contra h0
  obtain ⟨ε, hε, hεB⟩ : ∃ ε : ℝ≥0∞, 0 < ε ∧ ε + ε < μ B :=
    ⟨μ B / 2 / 2, ENNReal.half_pos (ENNReal.half_pos h0).ne', by
      rw [ENNReal.add_halves]
      exact ENNReal.half_lt_self h0 (measure_ne_top μ B)⟩
  obtain ⟨R, hR⟩ := hb ε hε
  obtain ⟨f, hf, hf'⟩ := hlarge R ε hε
  refine hεB.not_ge ((measure_mono fun ω hω ↦ ?_).trans
    ((measure_union_le _ _).trans (add_le_add
      ((Measure.restrict_apply' hB).symm.trans_le (hR f hf)) hf')))
  by_cases h : f ω < R
  · exact .inr ⟨hBA hω, h⟩
  · exact .inl ⟨(not_lt.1 h).trans (le_abs_self _), hω⟩

/-- **Single elements of a hereditarily unbounded convex set are large.** A nonempty convex set of
nonnegative random variables on a finite measure space is hereditarily unbounded on `A` exactly when
for each level `R` and each `ε > 0` one of its elements stays below `R` on a part of `A` of measure
at most `ε`. -/
theorem hereditarilyUnbounded_iff_exists_measure_lt_le [IsFiniteMeasure μ] (hC : C ⊆ nonnegL0 μ)
    (hconv : Convex ℝ C) (hne : C.Nonempty) (hA : MeasurableSet A) :
    HereditarilyUnbounded μ C A ↔
      ∀ (R : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ f ∈ C, μ (A ∩ {ω | f ω < R}) ≤ ε :=
  ⟨fun h R _ hε ↦ exists_measure_lt_le_of_ae_eq_zero hC hconv hne hA
    (fun _ hk ↦ h.ae_eq_zero_of_mem_polarL0 hA hC hk) R hε,
    hereditarilyUnbounded_of_exists_measure_lt_le⟩

/-- Weighted sums of elements of the polar with values in `[0, 1]` cover the supports of countably
many of them. -/
private lemma exists_mem_polarL0_iUnion (hC : C ⊆ nonnegL0 μ) {k : ℕ → Ω → ℝ}
    (hk : ∀ n, k n ∈ polarL0 μ C) (hkm : ∀ n, Measurable (k n))
    (hk01 : ∀ n ω, 0 ≤ k n ω ∧ k n ω ≤ 1) :
    ∃ h ∈ polarL0 μ C, Measurable h ∧ (∀ ω, 0 ≤ h ω ∧ h ω ≤ 1) ∧
      {ω | 0 < h ω} = ⋃ n, {ω | 0 < k n ω} := by
  let H (ω : Ω) : ℝ≥0∞ := ∑' n, 2⁻¹ ^ (n + 1) * ENNReal.ofReal (k n ω)
  have hsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hH1 (ω : Ω) : H ω ≤ 1 := hsum ▸ tsum_le_tsum fun n ↦
    mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (hk01 n ω).2)
  have hHt (ω : Ω) : H ω ≠ ∞ := ((hH1 ω).trans_lt ENNReal.one_lt_top).ne
  have hHm : Measurable H := Measurable.tsum fun n ↦ (hkm n).ennreal_ofReal.const_mul _
  refine ⟨fun ω ↦ (H ω).toReal, ⟨⟨hHm.ennreal_toReal.aemeasurable,
    ae_of_all _ fun ω ↦ ENNReal.toReal_nonneg⟩, fun g hg ↦ ?_⟩, hHm.ennreal_toReal,
    fun ω ↦ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using hH1 ω)⟩, ?_⟩
  · have hm (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (g ω * k n ω)) μ :=
      ((hC hg).1.mul (hkm n).aemeasurable).ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal (g ω * (H ω).toReal) ∂μ
        = ∫⁻ ω, ∑' n, 2⁻¹ ^ (n + 1) * ENNReal.ofReal (g ω * k n ω) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [(hC hg).2] with ω hω
          rw [ENNReal.ofReal_mul hω, ENNReal.ofReal_toReal (hHt ω), ← ENNReal.tsum_mul_left]
          exact tsum_congr fun n ↦ by rw [ENNReal.ofReal_mul hω, mul_left_comm]
      _ = ∑' n, 2⁻¹ ^ (n + 1) * ∫⁻ ω, ENNReal.ofReal (g ω * k n ω) ∂μ := by
          rw [lintegral_tsum fun n ↦ (hm n).const_mul _]
          exact tsum_congr fun n ↦ lintegral_const_mul'' _ (hm n)
      _ ≤ ∑' n : ℕ, 2⁻¹ ^ (n + 1) := tsum_le_tsum fun n ↦
          mul_le_of_le_one_right' ((hk n).2 g hg)
      _ = 1 := hsum
  · ext ω
    simp only [mem_ofPred_eq, mem_iUnion, ENNReal.toReal_pos_iff, (hHt ω).lt_top, and_true,
      pos_iff_ne_zero, H, ne_eq, tsum_eq_zero_iff, not_forall, mul_eq_zero, not_or]
    simp

/-- The support of some element of the polar with values in `[0, 1]` contains the support of every
other one up to a null set. -/
private lemma exists_mem_polarL0_forall_ae_eq_zero [IsFiniteMeasure μ] (hC : C ⊆ nonnegL0 μ) :
    ∃ h ∈ polarL0 μ C, Measurable h ∧ (∀ ω, 0 ≤ h ω ∧ h ω ≤ 1) ∧
      ∀ k ∈ polarL0 μ C, ∀ᵐ ω ∂μ, ω ∈ {ω | 0 < h ω}ᶜ → k ω = 0 := by
  have hP := isConvexSolidClosed_polarL0 hC
  obtain ⟨_, ⟨h, hh, hm, h01, rfl⟩, hmax⟩ := exists_mem_forall_ae_le (μ := μ)
    (𝒮 := {B | ∃ h ∈ polarL0 μ C, Measurable h ∧ (∀ ω, 0 ≤ h ω ∧ h ω ≤ 1) ∧ {ω | 0 < h ω} = B})
    ⟨_, 0, ⟨⟨aemeasurable_const, .rfl⟩, by simp⟩, measurable_const, by simp, rfl⟩
    (fun _ ⟨h, _, hm, _, e⟩ ↦ e ▸ measurableSet_lt measurable_const hm) fun B hB ↦ by
      choose k hk hkm hk01 hkB using hB
      exact iUnion_congr hkB ▸ exists_mem_polarL0_iUnion hC hk hkm hk01
  refine ⟨h, hh, hm, h01, fun k hk ↦ ?_⟩
  -- a bounded measurable version of `min k 1`
  let l (ω : Ω) : ℝ := max (min (hk.1.1.mk k ω) 1) 0
  have hlm : Measurable l := (hk.1.1.measurable_mk.min measurable_const).max measurable_const
  have hl0 (ω : Ω) : 0 ≤ l ω := le_max_right _ _
  have hl : l ∈ polarL0 μ C := by
    refine hP.solid k hk l ⟨hlm.aemeasurable, ae_of_all _ hl0⟩ ?_
    filter_upwards [hk.1.1.ae_eq_mk, hk.1.2] with ω h₁ h₂
    exact max_le (h₁ ▸ min_le_left _ _) h₂
  filter_upwards [hmax _ ⟨l, hl, hlm, fun ω ↦ ⟨hl0 ω, max_le (min_le_right _ _) zero_le_one⟩, rfl⟩,
    hk.1.1.ae_eq_mk, hk.1.2] with ω h₁ h₂ h₃ h₄
  refine le_antisymm (not_lt.1 fun h' ↦ h₄ (h₁ ?_)) h₃
  exact lt_max_of_lt_left (lt_min (h'.trans_eq h₂) one_pos)

/-- **One density for the bounded part.** Let `B` be a bounded part for a convex set `C` of
nonnegative random variables. Some element of the polar has values in `[0, 1]` and is strictly
positive exactly on `B`: with this density `C` is bounded in `L¹`. -/
theorem IsBoundedPart.exists_mem_polarL0 [IsFiniteMeasure μ] (hB : IsBoundedPart μ C B)
    (hC : C ⊆ nonnegL0 μ) (hconv : Convex ℝ C) :
    ∃ h ∈ polarL0 μ C, Measurable h ∧ (∀ ω, 0 ≤ h ω ∧ h ω ≤ 1) ∧ {ω | 0 < h ω} = B := by
  classical
  obtain ⟨h, hh, hm, h01, hmax⟩ := exists_mem_polarL0_forall_ae_eq_zero hC
  have hS : MeasurableSet {ω | 0 < h ω} := measurableSet_lt measurable_const hm
  -- the support of `h` is a bounded part
  have hae := hB.ae_eq (B := {ω | 0 < h ω}) ⟨hS, boundedInMeasure_of_pos_mem_polarL0
    (hC.trans (nonnegL0_mono_ac Measure.restrict_le_self.absolutelyContinuous))
    (polarL0_mono_measure Measure.restrict_le_self hh) (ae_restrict_mem hS), by
      rcases C.eq_empty_or_nonempty with rfl | hne
      · -- the constant `1` belongs to the polar of the empty set
        have h1 := hmax (fun _ ↦ 1) ⟨⟨aemeasurable_const, ae_of_all _ fun _ ↦ zero_le_one⟩, by simp⟩
        exact fun A hA _ _ ↦ measure_mono_null (fun ω hω ↦ by simpa using hA hω) (ae_iff.1 h1)
      · exact hereditarilyUnbounded_of_exists_measure_lt_le fun R _ hε ↦
          exists_measure_lt_le_of_ae_eq_zero hC hconv hne hS.compl hmax R hε⟩
  refine ⟨B.indicator fun ω ↦ if h ω = 0 then 1 else h ω,
    (isConvexSolidClosed_polarL0 hC).congr_ae hh ?_,
    (Measurable.ite (hm (measurableSet_singleton 0)) measurable_const hm).indicator
      hB.measurableSet, fun ω ↦ ?_, ext fun ω ↦ ?_⟩
  · filter_upwards [hae] with ω hω
    have hω' : ω ∈ B ↔ 0 < h ω := hω
    by_cases h0 : h ω = 0
    · simp [indicator, hω', h0]
    · simp [indicator, hω', h0, (h01 ω).1.lt_of_ne' h0]
  · by_cases hω : ω ∈ B <;> by_cases h0 : h ω = 0 <;> simp [indicator, hω, h0, h01 ω]
  · by_cases hω : ω ∈ B <;> by_cases h0 : h ω = 0 <;>
      simp [indicator, hω, h0, (h01 ω).1.lt_iff_ne']

/-- **The bipolar is unrestricted off the bounded part**: a nonnegative random variable belongs to
the bipolar of `C` exactly when its restriction to the bounded part does. -/
theorem IsBoundedPart.mem_polarL0_polarL0_iff [IsFiniteMeasure μ] (hB : IsBoundedPart μ C B)
    (hC : C ⊆ nonnegL0 μ) (hf : f ∈ nonnegL0 μ) :
    f ∈ polarL0 μ (polarL0 μ C) ↔ B.indicator f ∈ polarL0 μ (polarL0 μ C) := by
  have hi : B.indicator f ∈ nonnegL0 μ := ⟨hf.1.indicator hB.measurableSet, by
    filter_upwards [hf.2] with ω hω using indicator_nonneg (fun _ _ ↦ hω) ω⟩
  refine and_congr (iff_of_true hf hi) (forall₂_congr fun k hk ↦ ?_)
  rw [lintegral_congr_ae]
  filter_upwards [hB.unbounded.ae_eq_zero_of_mem_polarL0 hB.measurableSet.compl hC hk] with ω hω
  by_cases h : ω ∈ B <;> simp [h, hω]

/-- If a convex set is bounded in measure, then its polar has an element with values in `(0, 1]`.
-/
theorem BoundedInMeasure.exists_mem_polarL0 [IsFiniteMeasure μ] (hb : BoundedInMeasure μ C)
    (hC : C ⊆ nonnegL0 μ) (hconv : Convex ℝ C) :
    ∃ h ∈ polarL0 μ C, Measurable h ∧ ∀ ω, 0 < h ω ∧ h ω ≤ 1 := by
  have hB : IsBoundedPart μ C univ := ⟨.univ, by rwa [Measure.restrict_univ], fun A hA _ _ ↦
    measure_mono_null hA (by simp)⟩
  obtain ⟨h, hh, hm, h01, hu⟩ := hB.exists_mem_polarL0 hC hconv
  exact ⟨h, hh, hm, fun ω ↦ ⟨hu.symm.subset (mem_univ ω), (h01 ω).2⟩⟩

/-- **A convex set is bounded in measure exactly when its polar has a strictly positive element.**
-/
theorem boundedInMeasure_iff_exists_pos_mem_polarL0 [IsFiniteMeasure μ] (hC : C ⊆ nonnegL0 μ)
    (hconv : Convex ℝ C) : BoundedInMeasure μ C ↔ ∃ h ∈ polarL0 μ C, ∀ᵐ ω ∂μ, 0 < h ω :=
  ⟨fun hb ↦ let ⟨h, hh, _, h01⟩ := hb.exists_mem_polarL0 hC hconv
    ⟨h, hh, ae_of_all _ fun ω ↦ (h01 ω).1⟩,
  fun ⟨_, hh, hpos⟩ ↦ boundedInMeasure_of_pos_mem_polarL0 hC hh hpos⟩

/-- **Boundedness in measure is boundedness in `L¹` after a change of measure.** For a finite
measure `μ ≠ 0`, a convex set of nonnegative random variables is bounded in measure exactly when it
is bounded in `L¹(Q)` for some probability measure `Q` equivalent to `μ` with bounded density. -/
theorem boundedInMeasure_iff_exists_isEquivProbMeasure [IsFiniteMeasure μ] [NeZero μ]
    (hC : C ⊆ nonnegL0 μ) (hconv : Convex ℝ C) :
    BoundedInMeasure μ C ↔ ∃ Q : Measure Ω, IsEquivProbMeasure μ Q ∧ (∃ c : ℝ≥0, Q ≤ c • μ) ∧
      ∃ K : ℝ≥0, ∀ f ∈ C, ∫⁻ ω, ENNReal.ofReal (f ω) ∂Q ≤ K := by
  constructor
  · intro hb
    obtain ⟨h, hh, hm, h01⟩ := hb.exists_mem_polarL0 hC hconv
    have hi : Integrable h μ := .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (h01 ω).1.le]; exact (h01 ω).2)
    set a := ∫ ω, h ω ∂μ
    have ha : 0 ≤ a⁻¹ := inv_nonneg.2 (integral_nonneg fun ω ↦ (h01 ω).1.le)
    refine ⟨_, (isEquivProbMeasure_withDensity_div_integral_iff fun ω ↦ (h01 ω).1).2 hi,
      ⟨a⁻¹.toNNReal, ?_⟩, a⁻¹.toNNReal, fun f hf ↦ ?_⟩
    · refine (withDensity_mono (ae_of_all _ fun ω ↦ ?_)).trans_eq (withDensity_const _)
      rw [div_eq_inv_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ha (h01 ω).2)
    · calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (h ω / a))
          = ∫⁻ ω, ENNReal.ofReal (f ω * (h ω / a)) ∂μ := lintegral_ofReal_withDensity (hC hf)
            ⟨(hm.div_const _).aemeasurable, ae_of_all _ fun ω ↦
              div_nonneg (h01 ω).1.le (inv_nonneg.1 ha)⟩
        _ = ∫⁻ ω, ENNReal.ofReal a⁻¹ * ENNReal.ofReal (f ω * h ω) ∂μ :=
            lintegral_congr fun ω ↦ by
              rw [← ENNReal.ofReal_mul ha]
              congr 1
              ring
        _ = ENNReal.ofReal a⁻¹ * ∫⁻ ω, ENNReal.ofReal (f ω * h ω) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal a⁻¹ := mul_le_of_le_one_right' (hh.2 f hf)
  · rintro ⟨Q, hQ, -, K, hK⟩
    exact (boundedInMeasure_of_lintegral_le (hC.trans (nonnegL0_mono_ac hQ.ac)) hK).mono_ac hQ.ac'

/-- **Convex combinations of a sequence whose convex hull is bounded in measure.** Let `f₀, f₁, …`
be nonnegative random variables on a finite measure space whose convex combinations are bounded in
measure. Then some convex combinations `gₙ` of `fₙ, fₙ₊₁, …` converge almost everywhere to a finite
limit. -/
theorem BoundedInMeasure.exists_convexHull_tendsto_ae [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hb : BoundedInMeasure μ (convexHull ℝ (range f))) (hf : ∀ n, f n ∈ nonnegL0 μ) :
    ∃ (g : ℕ → Ω → ℝ) (W : Ω → ℝ), (∀ n, g n ∈ convexHull ℝ (range fun m ↦ f (n + m))) ∧
      Measurable W ∧ 0 ≤ᵐ[μ] W ∧ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (W ω)) := by
  obtain ⟨h, hh, hm, h01⟩ := hb.exists_mem_polarL0
    (convexHull_min (range_subset_iff.2 hf) convex_nonnegL0) (convex_convexHull ℝ _)
  have hi : Integrable h μ := .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (h01 ω).1.le]; exact (h01 ω).2)
  have h₁ : μ.withDensity (fun ω ↦ ENNReal.ofReal (h ω)) ≪ μ := withDensity_absolutelyContinuous _ _
  have h₂ := absolutelyContinuous_withDensity_ofReal μ hm.aemeasurable
    (ae_of_all _ fun ω ↦ (h01 ω).1)
  have : IsFiniteMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  have hle (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (f n ω)
      ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) ≤ 1 :=
    (lintegral_ofReal_withDensity (hf n) hh.1).trans_le
      (hh.2 (f n) (subset_convexHull ℝ _ (mem_range_self n)))
  have h0 (n : ℕ) := h₁.ae_le (hf n).2
  have hsm (n : ℕ) := ((hf n).1.mono_ac h₁).aestronglyMeasurable
  have hfi (n : ℕ) : Integrable (f n) (μ.withDensity fun ω ↦ ENNReal.ofReal (h ω)) :=
    ⟨hsm n, (hasFiniteIntegral_iff_ofReal (h0 n)).2 ((hle n).trans_lt ENNReal.one_lt_top)⟩
  obtain ⟨g, W, hg, hW, hW0, hlim⟩ := exists_convexHull_tendsto_ae_of_integral_le h0 hfi
    (C := 1) fun n ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae (h0 n) (hsm n)]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle n)
  exact ⟨g, W, hg, hW, h₂.ae_le hW0, h₂.ae_le hlim⟩

/-- **Compactness of a set which is bounded in measure, convex, solid and closed**: suitable convex
combinations of the tails of a sequence in it converge almost everywhere to an element of it. -/
theorem IsConvexSolidClosed.exists_convexHull_tendsto_ae [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ}
    (hD : IsConvexSolidClosed μ D) (hb : BoundedInMeasure μ D) (hf : ∀ n, f n ∈ D) :
    ∃ g : ℕ → Ω → ℝ, ∃ W ∈ D, (∀ n, g n ∈ convexHull ℝ (range fun m ↦ f (n + m))) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (W ω)) := by
  obtain ⟨g, W, hg, -, -, hlim⟩ :=
    (hb.mono (convexHull_min (range_subset_iff.2 hf) hD.convex)).exists_convexHull_tendsto_ae
      fun n ↦ hD.subset (hf n)
  exact ⟨g, W, hD.closed g W (fun n ↦ convexHull_min
    (range_subset_iff.2 fun m ↦ hf (n + m)) hD.convex (hg n)) hlim, hg, hlim⟩

end MathFinLib
