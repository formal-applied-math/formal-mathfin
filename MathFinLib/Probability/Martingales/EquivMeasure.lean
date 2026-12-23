/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Equivalent probability measures, and the one from a positive normalised density

`IsEquivProbMeasure P Q` (`Q` a probability measure with `Q ≪ P` and `P ≪ Q`) is the prefix every
equivalent-martingale-measure structure of the library extends.

A strictly-positive, `P`-integrable density `g` with `∫ g ∂P = 1` defines an
**equivalent probability measure** `P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))`: it is a
probability measure (total mass `∫ g = 1`) and mutually absolutely continuous with `P`
(`withDensity` is always `≪ P`, and `P ≪` it because the density is a.e. nonzero).

This is the change-of-measure ritual shared by the equivalent-martingale-measure constructions
in the one-period FTAP files (`FTAPOnePeriod.lean`, `FTAPOnePeriodVector.lean`): each builds its
fair density (a logistic Esscher weight, or a `(1+‖Y‖)⁻¹` tempering for the `L¹` reduction),
normalises it, and then needs exactly `IsEquivProbMeasure P Q`.

An equivalence on a sub-σ-algebra `m` extends to the whole space: `P` weighted by the density
`d(Q|m)/d(P|m)` of the restrictions is equivalent to `P` everywhere and is `Q` on `m`
(`exists_isEquivProbMeasure_trim_eq`). A pricing measure up to a horizon `T` need only be equivalent
to the reference measure on the information `𝓕 T`, and this is how it meets the theorems stated for
measures equivalent on the whole space.

## Main definitions

* `IsEquivProbMeasure`: `Q` is a probability measure with `Q ≪ P` and `P ≪ Q`.

## Main results

* `IsEquivProbMeasure.comp` composes changes of law.
* `exists_isProbabilityMeasure_ae_iff`: two probability measures have a common one whose null sets
  are the events that are null for both.
* `StronglyMeasurable.integral_eq_of_trim_eq` transfers integrals on common information.
* `absolutelyContinuous_withDensity_ofReal`: an a.e. strictly positive density makes `P`
  absolutely continuous with respect to `P.withDensity (ofReal g)`.
* `isEquivProbMeasure_withDensity_of_isProbabilityMeasure`: `P.withDensity (ofReal g)` for an a.e.
  strictly positive density `g` is equivalent to `P` as soon as it is a probability measure.
* `isEquivProbMeasure_withDensity`: for a strictly positive, `P`-integrable `g` with `∫ g ∂P = 1`,
  `P.withDensity (ofReal g)` is an equivalent probability measure.
* `trim_withDensity_rnDeriv_trim`: `P` weighted by `d(Q|m)/d(P|m)` restricts to `Q|m` on `m`, when
  `Q|m ≪ P|m`.
* `integral_rnDeriv_trim_mul`: `∫ (d(Q|m)/d(P|m)) * g ∂P = ∫ g ∂Q` for `m`-measurable `g`, when
  `Q|m ≪ P|m`.
* `exists_isEquivProbMeasure_trim_eq`: a probability measure equivalent to `P` on a sub-σ-algebra
  agrees there with one equivalent to `P` on the whole space.
* `exists_memLp_two_withDensity_of_bdd`: for `Z > 0` with `1/Z` integrable, a bounded density `D`
  against `μ` is the square-integrable density `D/Z` against `Z·μ`.

## Tags

equivalent probability measure, mutual absolute continuity, density, withDensity,
equivalent martingale measure, MSC 28A25, MSC 91G20
-/

@[expose] public section

namespace MeasureTheory

/-- A measurable observation has the same integral under laws that agree on
its information. This includes the totalized value zero off integrability. -/
theorem StronglyMeasurable.integral_eq_of_trim_eq {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E} {Q R : Measure Ω}
    (hf : StronglyMeasurable[m] f) {hm : m ≤ m₀} (he : Q.trim hm = R.trim hm) :
    (∫ ω, f ω ∂Q) = ∫ ω, f ω ∂R := by
  rw [integral_trim hm hf, he, ← integral_trim _ hf]

end MeasureTheory

namespace MathFinLib

open MeasureTheory

/-- A density that is a.e. strictly positive makes `P` absolutely continuous with respect to
`P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))`: the density vanishes only on a `P`-null set.
(The other direction, `withDensity ≪ P`, is `withDensity_absolutelyContinuous` and needs
nothing.) -/
theorem absolutelyContinuous_withDensity_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {g : Ω → ℝ} (hmeas : AEMeasurable g P) (hpos : ∀ᵐ ω ∂P, 0 < g ω) :
    P ≪ P.withDensity (fun ω ↦ ENNReal.ofReal (g ω)) :=
  withDensity_absolutelyContinuous' hmeas.ennreal_ofReal
    (hpos.mono fun _ hω ↦ ENNReal.ofReal_pos.mpr hω |>.ne')

/-- `Q` is an **equivalent probability measure** for `P`: a probability measure with the same null
sets, `Q ≪ P` and `P ≪ Q`. The prefix shared by every equivalent-martingale-measure structure of
the library (`IsEMM`, at every time index, and `OnePeriodVector.IsCentringMeasure`), which
`extend` it. -/
structure IsEquivProbMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} (P Q : Measure Ω) : Prop where
  isProb : IsProbabilityMeasure Q
  ac : Q ≪ P
  ac' : P ≪ Q

/-- An equivalent probability for `Q` is also one for any equivalent reference `P`. -/
theorem IsEquivProbMeasure.comp {Ω : Type*} {m : MeasurableSpace Ω} {P Q R : Measure Ω}
    (hR : IsEquivProbMeasure Q R) (hQ : IsEquivProbMeasure P Q) : IsEquivProbMeasure P R :=
  ⟨hR.isProb, hR.ac.trans hQ.ac, hQ.ac'.trans hR.ac'⟩

/-- Two probability measures have a mean. What holds almost surely under it holds almost surely
under both. -/
theorem exists_isProbabilityMeasure_ae_iff {Ω : Type*} {m : MeasurableSpace Ω} (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ∃ R : Measure Ω, IsProbabilityMeasure R ∧
      ∀ p : Ω → Prop, (∀ᵐ ω ∂R, p ω) ↔ (∀ᵐ ω ∂P, p ω) ∧ ∀ᵐ ω ∂Q, p ω := by
  refine ⟨(2⁻¹ : ENNReal) • (P + Q), ⟨?_⟩, fun p ↦ ?_⟩
  · simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rw [Measure.ae_ennreal_smul_measure_iff (by simp), ae_add_measure_iff]

/-- `Q = P.withDensity (ofReal g)` for an a.e. strictly positive density `g` is an equivalent
probability measure as soon as it is a probability measure: `≪ P` holds for every density
(`withDensity_absolutelyContinuous`), `P ≪` by positivity
(`absolutelyContinuous_withDensity_ofReal`). -/
theorem isEquivProbMeasure_withDensity_of_isProbabilityMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) {g : Ω → ℝ} (hmeas : AEMeasurable g P)
    (hpos : ∀ᵐ ω ∂P, 0 < g ω)
    (hQ : IsProbabilityMeasure (P.withDensity (fun ω ↦ ENNReal.ofReal (g ω)))) :
    IsEquivProbMeasure P (P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))) :=
  ⟨hQ, withDensity_absolutelyContinuous _ _, absolutelyContinuous_withDensity_ofReal P hmeas hpos⟩

/-- A strictly-positive, `P`-integrable density `g` with `∫ g ∂P = 1` makes
`Q = P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))` a probability measure equivalent to `P`.
(Measurability is not assumed: the integrability of `g` already makes it a.e.-measurable, which
is all `withDensity` needs.) -/
theorem isEquivProbMeasure_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {g : Ω → ℝ} (hpos : ∀ ω, 0 < g ω) (hint : Integrable g P)
    (hsum : ∫ ω, g ω ∂P = 1) :
    IsEquivProbMeasure P (P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))) :=
  isEquivProbMeasure_withDensity_of_isProbabilityMeasure P hint.aemeasurable (ae_of_all _ hpos)
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ (hpos ω).le), hsum,
        ENNReal.ofReal_one]⟩

/-- **Weighting `P` by the density of the restrictions reproduces `Q` on `m`.** If `Q|m ≪ P|m`, the
measure `P.withDensity (d(Q|m)/d(P|m))` restricts to `Q|m` on `m ≤ m0`. -/
theorem trim_withDensity_rnDeriv_trim {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hQP : Q.trim hm ≪ P.trim hm) :
    (P.withDensity ((Q.trim hm).rnDeriv (P.trim hm))).trim hm = Q.trim hm := by
  rw [trim_withDensity hm (Measure.measurable_rnDeriv _ _), Measure.withDensity_rnDeriv_eq _ _ hQP]

/-- **Change of measure on a sub-σ-algebra.** If `Q|m ≪ P|m`, an `m`-measurable `g` has
`P`-expectation against the density `d(Q|m)/d(P|m)` of the restrictions equal to its
`Q`-expectation. -/
theorem integral_rnDeriv_trim_mul {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] (hQP : Q.trim hm ≪ P.trim hm)
    {g : Ω → ℝ} (hg : StronglyMeasurable[m] g) :
    ∫ ω, ((Q.trim hm).rnDeriv (P.trim hm) ω).toReal * g ω ∂P = ∫ ω, g ω ∂Q := by
  have hf : Measurable[m] ((Q.trim hm).rnDeriv (P.trim hm)) := Measure.measurable_rnDeriv _ _
  calc ∫ ω, ((Q.trim hm).rnDeriv (P.trim hm) ω).toReal * g ω ∂P
      = ∫ ω, g ω ∂P.withDensity ((Q.trim hm).rnDeriv (P.trim hm)) :=
        (integral_withDensity_eq_integral_toReal_smul (hf.mono hm le_rfl)
          (ae_of_ae_trim hm (Measure.rnDeriv_lt_top _ _)) g).symm
    _ = ∫ ω, g ω ∂(P.withDensity ((Q.trim hm).rnDeriv (P.trim hm))).trim hm :=
        integral_trim hm hg
    _ = ∫ ω, g ω ∂Q := by rw [trim_withDensity_rnDeriv_trim hm hQP, ← integral_trim hm hg]

/-- **An equivalence on a sub-σ-algebra extends to the whole space.** If the probability measure `Q`
has the null sets of `P` among the events of `m ≤ m0`, then `P` weighted by the density
`d(Q|m)/d(P|m)` of the restrictions is a probability measure equivalent to `P` on all of `m0` that
is `Q` on `m`. The density is positive `P`-almost everywhere because `P|m ≪ Q|m`. -/
theorem exists_isEquivProbMeasure_trim_eq {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsProbabilityMeasure Q] (hQP : Q.trim hm ≪ P.trim hm)
    (hPQ : P.trim hm ≪ Q.trim hm) :
    ∃ Q' : Measure Ω, IsEquivProbMeasure P Q' ∧ Q'.trim hm = Q.trim hm := by
  have hf : Measurable[m] ((Q.trim hm).rnDeriv (P.trim hm)) := Measure.measurable_rnDeriv _ _
  have htrim := trim_withDensity_rnDeriv_trim hm hQP
  refine ⟨P.withDensity ((Q.trim hm).rnDeriv (P.trim hm)),
    ⟨⟨?_⟩, withDensity_absolutelyContinuous _ _, ?_⟩, htrim⟩
  · rw [← trim_measurableSet_eq hm (@MeasurableSet.univ _ m), htrim,
      trim_measurableSet_eq hm (@MeasurableSet.univ _ m), measure_univ]
  · exact withDensity_absolutelyContinuous' (hf.mono hm le_rfl).aemeasurable
      ((ae_of_ae_trim hm (hPQ.ae_le (Measure.rnDeriv_pos hQP))).mono fun _ h ↦ h.ne')

/-- **A bounded density against `μ` is a square-integrable density against `Z·μ`.** For a positive
density `Z` with `1/Z` integrable, a measure `Q = D·μ` with `0 ≤ D ≤ C` is `Q = D'·ν` with
`ν = Z·μ` and `D' = D/Z ∈ L²(ν)`: `𝔼_ν[D'²] = 𝔼_μ[D²/Z] ≤ C² 𝔼_μ[1/Z] < ∞`. -/
theorem exists_memLp_two_withDensity_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z μ) (hZpos : ∀ ω, 0 < Z ω)
    (hZinv : Integrable (fun ω ↦ (Z ω)⁻¹) μ) {D : Ω → ℝ} (hDm : Measurable D)
    (hD0 : ∀ ω, 0 ≤ D ω) {C : ℝ} (hDC : ∀ ω, D ω ≤ C) {Q : Measure Ω}
    (hQD : Q = μ.withDensity fun ω ↦ ENNReal.ofReal (D ω)) :
    ∃ D' : Lp ℝ 2 (μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)),
      (∀ᵐ ω ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)), 0 ≤ D' ω) ∧
      Q = (μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)).withDensity
        fun ω ↦ ENNReal.ofReal (D' ω) := by
  have hD'm : AEMeasurable (fun ω ↦ D ω / Z ω) μ := hDm.aemeasurable.div hZ.aemeasurable
  have hac : (μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) ≪ μ :=
    withDensity_absolutelyContinuous _ _
  have hQD' : Q = (μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)).withDensity
      fun ω ↦ ENNReal.ofReal (D ω / Z ω) := by
    rw [hQD, ← withDensity_mul₀ hZ.aemeasurable.ennreal_ofReal hD'm.ennreal_ofReal]
    congr 1
    funext ω
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hZpos ω).le, mul_div_cancel₀ _ (hZpos ω).ne']
  have hmem : MemLp (fun ω ↦ D ω / Z ω) 2 (μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) := by
    rw [memLp_two_iff_integrable_sq (hD'm.aestronglyMeasurable.mono_ac hac)]
    refine (integrable_withDensity_iff_integrable_smul₀' hZ.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
    refine (hZinv.const_mul (C ^ 2)).mono' ?_ ?_
    · exact (hZ.aemeasurable.ennreal_ofReal.ennreal_toReal.smul
        (hD'm.pow_const 2)).aestronglyMeasurable
    · refine .of_forall fun ω ↦ ?_
      rw [ENNReal.toReal_ofReal (hZpos ω).le, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hZpos ω).le (sq_nonneg _)), div_pow,
        show Z ω * (D ω ^ 2 / Z ω ^ 2) = D ω ^ 2 * (Z ω)⁻¹ by field_simp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hD0 ω) (hDC ω) 2)
        (inv_nonneg.2 (hZpos ω).le)
  refine ⟨hmem.toLp _, ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with ω hω
    rw [hω]
    exact div_nonneg (hD0 ω) (hZpos ω).le
  · rw [hQD']
    exact withDensity_congr_ae (hmem.coeFn_toLp.mono fun ω hω ↦ congrArg ENNReal.ofReal hω.symm)

end MathFinLib
