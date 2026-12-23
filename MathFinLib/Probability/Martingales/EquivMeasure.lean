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
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Equivalent probability measures, and the one from a positive normalised density

`IsEquivProbMeasure P Q` (`Q` a probability measure with `Q ≪ P` and `P ≪ Q`) is the prefix every
equivalent-martingale-measure structure of the library extends.

A strictly-positive, `P`-integrable density `g` with `∫ g ∂P = 1` defines an
**equivalent probability measure** `P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))`: it is a
probability measure (total mass `∫ g = 1`) and mutually absolutely continuous with `P`
(`withDensity` is always `≪ P`, and `P ≪` it because the density is a.e. nonzero).

A strictly positive weight `g` that is not normalised is divided by its integral. The measure
`P.withDensity (fun ω ↦ ENNReal.ofReal (g ω / ∫ x, g x ∂P))` is Mathlib's `P.tilted (log ∘ g)`
(`withDensity_div_integral_eq_tilted`), so its integrals are those of `g • f` under `P`, divided by
`∫ g ∂P`. This is the change of measure shared by the equivalent-martingale-measure constructions of
the one-period market: the weight is the marginal utility of an optimal wealth
(`Pricing/FTAP/OnePeriodUtility.lean`), or the `(1+‖Y‖)⁻¹` tempering of the `L¹` reduction
(`Pricing/FTAP/FTAPOnePeriodVector.lean`).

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
* `isEquivProbMeasure_withDensity_div_integral_iff`: for a strictly positive `g` and `P ≠ 0`,
  `P.withDensity (ofReal (g / ∫ g ∂P))` is an equivalent probability measure iff `g` is integrable.
* `integrable_withDensity_div_integral_iff`, `integral_withDensity_div_integral`: integrability and
  integrals under that measure.
* `trim_withDensity_rnDeriv_trim`: `P` weighted by `d(Q|m)/d(P|m)` restricts to `Q|m` on `m`, when
  `Q|m ≪ P|m`.
* `integral_rnDeriv_trim_mul`: `∫ (d(Q|m)/d(P|m)) * g ∂P = ∫ g ∂Q` for `m`-measurable `g`, when
  `Q|m ≪ P|m`.
* `exists_isEquivProbMeasure_trim_eq`: a probability measure equivalent to `P` on a sub-σ-algebra
  agrees there with one equivalent to `P` on the whole space.
* `exists_memLp_two_withDensity_of_bdd`: for `Z > 0` with `1/Z` integrable, a bounded density `D`
  against `μ` is the square-integrable density `D/Z` against `Z·μ`.
* `exists_forall_measure_le_of_absolutelyContinuous`: for a finite `Q ≪ P`, events of small
  `P`-measure have small `Q`-measure.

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

open Filter MeasureTheory
open scoped ENNReal Topology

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

section Normalised

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {g : Ω → ℝ}

/-- A strictly positive weight divided by its integral is Mathlib's exponential tilt by the
logarithm of the weight. For a weight that is not integrable both sides are `0`. -/
theorem withDensity_div_integral_eq_tilted (hpos : ∀ ω, 0 < g ω) :
    P.withDensity (fun ω ↦ ENNReal.ofReal (g ω / ∫ x, g x ∂P)) =
      P.tilted fun ω ↦ Real.log (g ω) := by
  simp only [Measure.tilted, Real.exp_log (hpos _)]

/-- **Normalising a positive weight.** For `P ≠ 0` and a strictly positive `g`, the measure with
density `g / ∫ g ∂P` is a probability measure equivalent to `P` if and only if `g` is
`P`-integrable. (Without integrability `∫ g ∂P = 0` in Lean, and the measure is `0`.) -/
theorem isEquivProbMeasure_withDensity_div_integral_iff [NeZero P] (hpos : ∀ ω, 0 < g ω) :
    IsEquivProbMeasure P (P.withDensity fun ω ↦ ENNReal.ofReal (g ω / ∫ x, g x ∂P)) ↔
      Integrable g P := by
  refine ⟨fun h ↦ by_contra fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have := h.isProb
    exact IsProbabilityMeasure.ne_zero (P.withDensity fun ω ↦ ENNReal.ofReal (g ω / ∫ x, g x ∂P))
      (by simp [integral_undef hg])
  · have hexp : Integrable (fun ω ↦ Real.exp (Real.log (g ω))) P := by
      simpa only [Real.exp_log (hpos _)] using hg
    rw [withDensity_div_integral_eq_tilted hpos]
    exact ⟨isProbabilityMeasure_tilted hexp, tilted_absolutelyContinuous P _,
      absolutelyContinuous_tilted hexp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f` is integrable under the measure with density `g / ∫ g ∂P` iff `g • f` is `P`-integrable,
for a strictly positive integrable weight `g`. -/
theorem integrable_withDensity_div_integral_iff (hpos : ∀ ω, 0 < g ω) (hg : Integrable g P)
    {f : Ω → E} :
    Integrable f (P.withDensity fun ω ↦ ENNReal.ofReal (g ω / ∫ x, g x ∂P)) ↔
      Integrable (fun ω ↦ g ω • f ω) P := by
  rw [withDensity_div_integral_eq_tilted hpos,
    integrable_tilted_iff (by simpa only [Real.exp_log (hpos _)] using hg)]
  simp only [Real.exp_log (hpos _)]

/-- The integral of `f` under the measure with density `g / ∫ g ∂P`, for a strictly positive
weight `g`, is `(∫ g ∂P)⁻¹ • ∫ g • f ∂P`. -/
theorem integral_withDensity_div_integral (hpos : ∀ ω, 0 < g ω) (f : Ω → E) :
    ∫ ω, f ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (g ω / ∫ x, g x ∂P)) =
      (∫ ω, g ω ∂P)⁻¹ • ∫ ω, g ω • f ω ∂P := by
  rw [withDensity_div_integral_eq_tilted hpos, integral_tilted, ← integral_smul]
  simp only [Real.exp_log (hpos _), div_eq_inv_mul, mul_smul]

end Normalised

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

/-- If `Q` is finite and `Q ≪ P`, every event of small `P`-measure has small `Q`-measure. Nothing
is assumed about the size of `P`, and the events need not be measurable. -/
theorem exists_forall_measure_le_of_absolutelyContinuous {Ω : Type*} {_ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsFiniteMeasure Q] (h : Q ≪ P) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ s, P s ≤ δ → Q s ≤ ε := by
  by_contra! hcon
  choose s hsP hsQ using fun n : ℕ ↦ hcon (2⁻¹ ^ n) (ENNReal.pow_pos (by simp) n)
  have h1 : ∑' n, P (toMeasurable P (s n)) ≠ ∞ := by
    simp only [measure_toMeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hsP)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have h2 : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ω ∉ toMeasurable P (s n) := h.ae_le (ae_eventually_notMem h1)
  have h3 : Tendsto (fun n ↦ Q (toMeasurable P (s n))) atTop (𝓝 (Q ∅)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun n ↦ measurableSet_toMeasurable P (s n))
      (h2.mono fun ω hω ↦ hω.mono fun n hn ↦ by simp [hn])
  rw [measure_empty] at h3
  obtain ⟨n, hn⟩ := (h3.eventually_lt_const hε).exists
  exact absurd ((hsQ n).trans_le (measure_mono (subset_toMeasurable P (s n)))) hn.not_gt

end MathFinLib
