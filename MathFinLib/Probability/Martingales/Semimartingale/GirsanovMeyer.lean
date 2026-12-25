/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.BichtelerDellacherie
public import MathFinLib.Probability.Martingales.Semimartingale.DensityProcess
public import MathFinLib.Probability.Martingales.Semimartingale.OptionalIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.Special
public import MathFinLib.Probability.Martingales.Semimartingale.StochasticExponential

/-!
# Change of measure for semimartingales with jumps

Let `P` and `Q` be finite measures with `Q ≪ P`, and let `Z` be the density process of `Q` for `P`
(`IsDensityProcess`). What becomes of a local martingale `M` for `P` when the measure changes to
`Q`? It gets a drift, and the drift is read off the bracket `[M, Z]`. The processes may have jumps.

**The theorem of Girsanov and Meyer.**

* For equivalent measures `M - ∫ (1 / Z) d[M, Z]` is a local martingale for `Q`
  (`IsDensityProcess.isLocalMartingale_sub_integral_inv`).
* For `Q ≪ P` the density process may reach zero. If it can jump to zero, a correction is due: let
  `U` be the jump of `M` at the time at which `Z` jumps to zero, and `C` its compensator for `P`.
  This is Lenglart's form. If `1 / Z` is bounded on bounded time intervals along `P`-almost every
  path (with `0⁻¹ = 0`), then `M - ∫ (1 / Z) d[M, Z] + C` is a local martingale for `Q`
  (`IsDensityProcess.isLocalMartingale_sub_integral_inv_add`). It is so bounded if `Z` does not
  reach zero continuously (`IsDensityProcess.ae_isPathBounded_inv`).
* If `[M, Z]` has a compensator `C` for `P`, then under the same condition `M - ∫ (1 / Z₋) dC` is a
  local martingale for `Q`, also if `Z` jumps to zero
  (`IsDensityProcess.isLocalMartingale_sub_integral_inv_leftProcess`).

**When `Z` reaches zero continuously.** Without the bound on `1 / Z` the statements are about
versions: every adapted càdlàg process equal to `M - ∫ (1 / Z) d[M, Z] + C` for `Q`-almost every
path is a local martingale for `Q` (`IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_add`;
without a jump to zero `IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral`; for the
predictable form `IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_compensator`). That such
a process exists is not proved, and it need not: the filtration is complete for `P` and not for `Q`,
and the integral can diverge at the time at which `Z` reaches zero, an event of `Q`-mass zero which
can have a positive mass for `P`. What holds without such a process is the local form: there are
stopping times which localise for `Q` up to which the corrected process is a local martingale for
`Q` (`IsDensityProcess.exists_isLocalizingSequence_isLocalMartingale_sub_integral_add` and
`..._sub_integral_compensator`).

**Equivalent measures.** Then `Z = Z₀ ℰ(L)` for a local martingale `L` for `P`
(`IsDensityProcess.exists_eq_mul_stochasticExp`), and the statements become equivalences.

* `X` is a local martingale for `Q` if and only if `X + [X, L]` is one for `P`
  (`IsDensityProcess.isLocalMartingale_iff_add_covariation`). The same holds up to a stopping time
  `σ` if only `Z` stopped at `σ` is the density process
  (`IsDensityProcess.isLocalMartingale_stoppedProcess_iff`); with `σ = T` this is the measure of a
  model with the horizon `T`.
* For a predictable process `B` of finite variation, `M - B` is a local martingale for `Q` if and
  only if `B` is the compensator of `[M, L]` for `P`
  (`IsDensityProcess.isLocalMartingale_sub_iff_isCompensator`).
* If `X = X₀ + M + A` is the canonical decomposition for `P` and `C` the compensator of `[M, L]`,
  then `X = X₀ + (M - C) + (A + C)` is the one for `Q`
  (`IsDensityProcess.isCanonicalDecomposition_of_isCompensator`). So `X` is a local martingale for
  `Q` exactly if `A = -C` (`IsDensityProcess.isLocalMartingale_iff_isCompensator_neg`).

Integrators, integrals and brackets are the same for both measures up to null sets. For the
integrals this is `IsIntegralOperator.ae_eq_of_le_of_absolutelyContinuous`; for the brackets it is
`covariation_ae_eq_of_absolutelyContinuous` here.

The filtration is complete and right-continuous where compensators or the paths of `1 / Z` enter.
The equivalence with `X + [X, L]` needs completeness alone.

## Main results

* `IsDensityProcess.exists_isLocalizingSequence_isLocalMartingale_sub_integral_add`,
  `IsDensityProcess.exists_isLocalizingSequence_isLocalMartingale_sub_integral_compensator`: the
  local forms for `Q ≪ P`.
* `IsDensityProcess.isLocalMartingale_sub_integral_inv`,
  `IsDensityProcess.isLocalMartingale_sub_integral_inv_add`,
  `IsDensityProcess.exists_isLocalMartingale_sub_integral_inv_add`,
  `IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_add`: Girsanov and Meyer, Lenglart.
* `IsDensityProcess.isLocalMartingale_sub_integral_inv_leftProcess`,
  `IsDensityProcess.isLocalMartingale_of_ae_eq_sub_integral_compensator`: the predictable form for
  `Q ≪ P`.
* `IsDensityProcess.isLocalMartingale_iff_add_covariation`,
  `IsDensityProcess.isLocalMartingale_stoppedProcess_iff`: the criterion with `X + [X, L]`.
* `IsDensityProcess.isLocalMartingale_sub_iff_isCompensator`,
  `IsDensityProcess.isCanonicalDecomposition_of_isCompensator`: the predictable form for equivalent
  measures.
* `covariation_ae_eq_of_absolutelyContinuous`: the bracket does not depend on the measure.

## References

* [É. Lenglart, *Transformation des martingales locales par changement absolument continu de
  probabilités*][Lenglart1977]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter III
* [Jacod and Shiryaev, *Limit Theorems for Stochastic Processes*][JacodShiryaev2003], section III.3

## Tags

change of measure, Girsanov theorem, Girsanov-Meyer theorem, Lenglart, density process,
semimartingale, canonical decomposition, MSC 60G48, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {A B C F L M N U V X Y Z : ℝ≥0 → Ω → ℝ} {D G I I' J J' K : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
  {H : ℝ≥0 × Ω → ℝ} {σ : Ω → WithTop ℝ≥0}

/-! ### Stopped local martingales and bounded paths -/

/-- If the reciprocal of a càdlàg path is bounded on bounded time intervals, so is the reciprocal
of its left limits. -/
theorem IsPathBounded.inv_leftProcess {ω : Ω} (hZ : IsCadlag (Z · ω))
    (hb : IsPathBounded (fun z ↦ (Z z.1 z.2)⁻¹) ω) :
    IsPathBounded (fun z ↦ (leftProcess Z z)⁻¹) ω := fun T ↦ by
  obtain ⟨c, hc⟩ := hb T
  refine ⟨c, fun s hs ↦ ?_⟩
  by_cases h : leftProcess Z (s, ω) = 0
  · simpa [h] using (abs_nonneg _).trans (hc s hs)
  · have := neBot_nhdsLT_of_pos hs.1
    refine le_of_tendsto ((tendsto_leftProcess (hZ.tendsto_nhdsLT s)).inv₀ h).abs ?_
    filter_upwards [Ioo_mem_nhdsLT hs.1] with u hu using hc u ⟨hu.1, hu.2.le.trans hs.2⟩

/-! ### The bracket under two measures -/

/-- **The bracket does not depend on the measure**: for `Q ≪ P` the covariations formed with
integrals for `P` and with integrals for `Q` agree, almost surely for `Q`. -/
theorem covariation_ae_eq_of_absolutelyContinuous (hQP : Q ≪ P) (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P Y J) (hI' : IsIntegralOperator 𝓕 Q X I')
    (hJ' : IsIntegralOperator 𝓕 Q Y J') (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂Q, ∀ t, covariation I' J' X Y t ω = covariation I J X Y t ω := by
  filter_upwards [hI.ae_eq_of_le_of_absolutelyContinuous hI' le_rfl hQP
      (stronglyMeasurable_leftProcess hY hYc) (isLocallyBounded_leftProcess hY hYc)
      (isLocallyBounded_leftProcess hY hYc),
    hJ.ae_eq_of_le_of_absolutelyContinuous hJ' le_rfl hQP
      (stronglyMeasurable_leftProcess hX hXc) (isLocallyBounded_leftProcess hX hXc)
      (isLocallyBounded_leftProcess hX hXc)] with ω h1 h2 t
  rw [covariation, covariation, h1 t, h2 t]

/-! ### The density as a stochastic exponential -/

/-- Let `Z = Z₀ ℰ(L)`. Then `[X, Z] = ∫ Z₋ d[X, L]`. -/
theorem covariation_ae_eq_integral_of_eq_mul_stochasticExp [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Z J)
    (hK : IsIntegralOperator 𝓕 P L K) (hD : IsIntegralOperator 𝓕 P (covariation I K X L) D)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hZ : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    ∀ᵐ ω ∂P, ∀ t, covariation I J X Z t ω = D (leftProcess Z) t ω := by
  have h1 := (eq_add_integral_iff_eq_mul_stochasticExp hK hL hLc hZ hZc).2 h
  have hs := stronglyMeasurable_leftProcess hZ hZc
  have hb := isLocallyBounded_leftProcess (P := P) hZ hZc
  have h2 := covariation_ae_eq_of_sub_zero hI hI hJ (hK.assoc hs hb) hX hXc hX hXc hZ hZc
    (hK.adapted _ hs hb) (hK.cadlag _ hs hb) (.of_forall fun _ _ ↦ rfl) (by
      filter_upwards [h1, hK.zero_ae_eq hs hb] with ω h h' t
      rw [h t, h']
      ring)
  have h3 := covariation_integral_left_ae_eq hK hI (covariation_comm I K X L ▸ hD) hL hLc hX hXc
    hs hb
  filter_upwards [h2, h3] with ω h2 h3 t
  rw [h2 t, covariation_comm, h3 t]

/-! ### Up to a stopping time -/

namespace IsDensityProcess

variable [IsFiniteMeasure P] [IsFiniteMeasure Q] (hZ : IsDensityProcess 𝓕 P Q Z)

include hZ

/-- The density process is an integrator for `P`. -/
theorem exists_isIntegralOperator [𝓕.IsComplete P] : ∃ J, IsIntegralOperator 𝓕 P Z J :=
  (isSemimartingale_of_isLocalMartingale hZ.isLocalMartingale hZ.adapted
    hZ.cadlag).isIntegrator.exists_isIntegralOperator

/-- **The product rule for a local martingale of the new measure.** Let `P` and `Q` be equivalent.
An adapted càdlàg process `X` is a local martingale for `Q` if and only if `∫ Z₋ dX + [X, Z]` is one
for `P`. Here `I` stands for the integral `∫ · dX` in both terms. -/
theorem isLocalMartingale_iff_integral_add_covariation (hQP : Q ≪ P) (hPQ : P ≪ Q)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hJ : IsIntegralOperator 𝓕 P Z J) :
    IsLocalMartingale X 𝓕 Q ↔
      IsLocalMartingale (I (leftProcess Z) + covariation I J X Z) 𝓕 P := by
  rw [hZ.isLocalMartingale_iff hQP hPQ hX hXc]
  have h1 := isLocalMartingale_add (isLocalMartingale_const (P := P) ((hX 0).mul (hZ.adapted 0)))
    (hJ.isLocalMartingale hZ.isLocalMartingale (stronglyMeasurable_leftProcess hX hXc)
      (isLocallyBounded_leftProcess hX hXc))
  constructor
  · intro h
    convert isLocalMartingale_sub h h1 using 1
    ext t ω
    simp only [covariation, Pi.add_apply, Pi.mul_apply]
    ring
  · intro h
    convert isLocalMartingale_add h h1 using 1
    ext t ω
    simp only [covariation, Pi.add_apply, Pi.mul_apply]
    ring

section Exponential

variable [𝓕.IsComplete P]

/-- If `P` and `Q` are equivalent and `Z = Z₀ ℰ(L)`, then `L` is a local martingale for `P`. -/
theorem isLocalMartingale_log (hPQ : P ≪ Q) (hK : IsIntegralOperator 𝓕 P L K)
    (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) : IsLocalMartingale L 𝓕 P :=
  (isLocalMartingale_iff_of_eq_mul_stochasticExp hZ.adapted hZ.cadlag (hZ.ae_forall_ne_zero hPQ) hK
    hL hLc h).1 hZ.isLocalMartingale

/-- **The density process is a stochastic exponential.** If `P` and `Q` are equivalent, then
`Z = Z₀ ℰ(L)` for a local martingale `L` for `P`. -/
theorem exists_eq_mul_stochasticExp (hPQ : P ≪ Q) : ∃ L K, IsIntegralOperator 𝓕 P L K ∧
    StronglyAdapted 𝓕 L ∧ (∀ ω, IsCadlag (L · ω)) ∧ IsLocalMartingale L 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω := by
  obtain ⟨J, hJ⟩ := hZ.exists_isIntegralOperator
  have h0 := hZ.ae_forall_ne_zero hPQ
  have h1 := isIntegralOperator_stochasticLog hJ hZ.adapted hZ.cadlag h0
  have h2 := stronglyAdapted_stochasticLog hJ hZ.adapted hZ.cadlag h0
  have h3 := isCadlag_stochasticLog hJ hZ.adapted hZ.cadlag h0
  have h4 := eq_mul_stochasticExp_stochasticLog hJ hZ.adapted hZ.cadlag h0
  exact ⟨_, _, h1, h2, h3, hZ.isLocalMartingale_log hPQ h1 h2 h3 h4, h4⟩

/-- **Local martingales of the new measure.** Let `P` and `Q` be equivalent with the density process
`Z = Z₀ ℰ(L)`. An adapted càdlàg process `X` with an integral is a local martingale for `Q` if and
only if `X + [X, L]` is one for `P`. -/
theorem isLocalMartingale_iff_add_covariation (hPQ : P ≪ Q)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) (hI : IsIntegralOperator 𝓕 P X I)
    (hK : IsIntegralOperator 𝓕 P L K) (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    IsLocalMartingale X 𝓕 Q ↔ IsLocalMartingale (X + covariation I K X L) 𝓕 P := by
  obtain ⟨J, hJ⟩ := hZ.exists_isIntegralOperator
  obtain ⟨D, hD⟩ := exists_isIntegralOperator_covariation hI hK hX hXc hL hLc
  have hs := stronglyMeasurable_leftProcess hZ.adapted hZ.cadlag
  have hb := isLocallyBounded_leftProcess (P := P) hZ.adapted hZ.cadlag
  have hE := hI.add hD
  have e := covariation_ae_eq_integral_of_eq_mul_stochasticExp hI hJ hK hD hX hXc hZ.adapted
    hZ.cadlag hL hLc h
  have h1 : IsLocalMartingale (I (leftProcess Z) + covariation I J X Z) 𝓕 P ↔
      IsLocalMartingale (I (leftProcess Z) + D (leftProcess Z)) 𝓕 P := by
    refine ⟨fun h' ↦ isLocalMartingale_congr_ae h' (hE.adapted _ hs hb) (hE.cadlag _ hs hb) ?_,
      fun h' ↦ isLocalMartingale_congr_ae h' ((hI.adapted _ hs hb).add
        (stronglyAdapted_covariation hI hJ hX hXc hZ.adapted hZ.cadlag))
        (fun ω ↦ (hI.cadlag _ hs hb ω).add
          (isCadlag_covariation hI hJ hX hXc hZ.adapted hZ.cadlag ω)) ?_⟩
    · filter_upwards [e] with ω h t
      simp only [Pi.add_apply, h t]
    · filter_upwards [e] with ω h t
      simp only [Pi.add_apply, h t]
  rw [hZ.isLocalMartingale_iff_integral_add_covariation hZ.absolutelyContinuous hPQ hX hXc hJ, h1]
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ hE.isLocalMartingale h2 hs hb⟩
  have h0 := hZ.ae_forall_ne_zero hPQ
  have hs' := stronglyMeasurable_inv_leftProcess hZ.adapted hZ.cadlag
  have hb' := isLocallyBounded_inv_leftProcess (P := P) hZ.adapted hZ.cadlag h0
  have ha := hX.add (stronglyAdapted_covariation hI hK hX hXc hL hLc)
  refine isLocalMartingale_congr_ae (isLocalMartingale_add
    ((hE.assoc hs hb).isLocalMartingale h2 hs' hb') (isLocalMartingale_const (P := P) (ha 0))) ha
    (fun ω ↦ (hXc ω).add (isCadlag_covariation hI hK hX hXc hL hLc ω)) ?_
  filter_upwards [hE.ae_eq_of_indistinguishable (hs'.mul hs) (hb'.mul hb) stronglyMeasurable_one
    (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp)
    (h0.mono fun ω h t _ ↦ inv_mul_cancel₀ (h t).2), hE.one_ae_eq] with ω h5 h6 t
  have h7 := (h5 t).trans (h6 t)
  simp only [Pi.add_apply] at h7 ⊢
  linarith

omit hZ in
/-- **The new measure up to a stopping time.** Let `Z = Z₀ ℰ(L)` be a process whose stopped process
`Z^σ` is the density process of `Q`, for equivalent measures `P` and `Q`. Then a stopped process
`X^σ` is a local martingale for `Q` if and only if `X + [X, L]`, stopped at `σ`, is one for `P`.
With `σ = T` this is the measure `Q = Z_T P` of a market with the horizon `T`. -/
theorem isLocalMartingale_stoppedProcess_iff (hZ : IsDensityProcess 𝓕 P Q (stoppedProcess Z σ))
    (hPQ : P ≪ Q) (hσ : IsStoppingTime 𝓕 σ) (hZa : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsCadlag (Z · ω)) (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hI : IsIntegralOperator 𝓕 P X I) (hK : IsIntegralOperator 𝓕 P L K)
    (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    IsLocalMartingale (stoppedProcess X σ) 𝓕 Q ↔
      IsLocalMartingale (stoppedProcess (X + covariation I K X L) σ) 𝓕 P := by
  have hs {U : ℝ≥0 → Ω → ℝ} (hU : StronglyAdapted 𝓕 U) (hUc : ∀ ω, IsCadlag (U · ω)) :
      StronglyAdapted 𝓕 (stoppedProcess U σ) :=
    stronglyAdapted_stoppedProcess hU (fun ω ↦ (hUc ω).isRightContinuous) hσ
  have hc {U : ℝ≥0 → Ω → ℝ} (hUc : ∀ ω, IsCadlag (U · ω)) (ω : Ω) :
      IsCadlag (stoppedProcess U σ · ω) := (hUc ω).stoppedProcess σ
  have hV := hX.add (stronglyAdapted_covariation hI hK hX hXc hL hLc)
  have hVc (ω : Ω) := (hXc ω).add (isCadlag_covariation hI hK hX hXc hL hLc ω)
  rw [hZ.isLocalMartingale_iff_add_covariation hPQ (hs hX hXc) (hc hXc) (hI.stopped hσ)
    (hK.stopped hσ) (hs hL hLc) (hc hLc) (stoppedProcess_eq_mul_stochasticExp hK hL hLc hZa hZc h
      hσ)]
  have e := covariation_stoppedProcess_ae_eq hI hK hX hXc hL hLc hσ
  constructor <;> refine fun h1 ↦ isLocalMartingale_congr_ae h1 ?_ ?_ ?_
  · exact hs hV hVc
  · exact hc hVc
  · filter_upwards [e] with ω h2 t
    rw [Pi.add_apply, Pi.add_apply, h2 t]
    rfl
  · exact (hs hX hXc).add (stronglyAdapted_covariation (hI.stopped hσ) (hK.stopped hσ) (hs hX hXc)
      (hc hXc) (hs hL hLc) (hc hLc))
  · exact fun ω ↦ (hc hXc ω).add (isCadlag_covariation (hI.stopped hσ) (hK.stopped hσ) (hs hX hXc)
      (hc hXc) (hs hL hLc) (hc hLc) ω)
  · filter_upwards [e] with ω h2 t
    rw [Pi.add_apply, Pi.add_apply, h2 t]
    rfl

variable [𝓕.IsRightContinuous]

/-- **The predictable form of Girsanov's theorem, as an equivalence.** Let `P` and `Q` be equivalent
with the density process `Z = Z₀ ℰ(L)`, let `M` be a local martingale for `P` and `B` a predictable
process of finite variation. Then `M - B` is a local martingale for `Q` if and only if `B` is the
compensator of `[M, L]` for `P`. -/
theorem isLocalMartingale_sub_iff_isCompensator (hPQ : P ≪ Q)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hI : IsIntegralOperator 𝓕 P M I) (hK : IsIntegralOperator 𝓕 P L K)
    (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω)
    (hB : IsCadlagFiniteVariation 𝓕 B) (hBp : IsStronglyPredictable 𝓕 B) :
    IsLocalMartingale (M - B) 𝓕 Q ↔ IsCompensator 𝓕 P (covariation I K M L) B := by
  have hBo := hB.isIntegralOperator (P := P)
  have hX := hI.add (hBo.const_smul (-1))
  have e : M - B = M + (-1 : ℝ) • B := by
    ext t ω
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hBc := hB.const_smul (-1)
  rw [e, hZ.isLocalMartingale_iff_add_covariation hPQ (hMa.add hBc.adapted)
    (fun ω ↦ (hMc ω).add (hBc.cadlag ω)) hX hK hL hLc h]
  have h1 := covariation_add_smul_ae_eq hX hI hBo hK hMa hMc hB.adapted hB.cadlag hL hLc
  have h2 : IsLocalMartingale (covariation hB.stieltjesOperator K B L) 𝓕 P := by
    rw [covariation_comm]
    exact isLocalMartingale_covariation hK hBo (hZ.isLocalMartingale_log hPQ hK hL hLc h) hL hLc hB
      hBp
  have ha := stronglyAdapted_covariation hI hK hMa hMc hL hLc
  have hc := isCadlag_covariation hI hK hMa hMc hL hLc
  constructor
  · intro h3
    refine ⟨hB, hBp, isLocalMartingale_congr_ae
      (isLocalMartingale_add (isLocalMartingale_sub h3 hM) h2) (ha.sub hB.adapted)
      (fun ω ↦ (hc ω).sub (hB.cadlag ω)) ?_⟩
    filter_upwards [h1] with ω h1 t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1 t]
    ring
  · intro h3
    refine isLocalMartingale_congr_ae
      (isLocalMartingale_sub (isLocalMartingale_add h3.isLocalMartingale hM) h2)
      ((hMa.add hBc.adapted).add (stronglyAdapted_covariation hX hK (hMa.add hBc.adapted)
        (fun ω ↦ (hMc ω).add (hBc.cadlag ω)) hL hLc))
      (fun ω ↦ ((hMc ω).add (hBc.cadlag ω)).add (isCadlag_covariation hX hK (hMa.add hBc.adapted)
        (fun ω ↦ (hMc ω).add (hBc.cadlag ω)) hL hLc ω)) ?_
    filter_upwards [h1] with ω h1 t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1 t]
    ring

/-- **The canonical decomposition under the new measure.** Let `P` and `Q` be equivalent with the
density process `Z = Z₀ ℰ(L)`, let `X = X₀ + M + A` be the canonical decomposition of `X` for `P`
and let `C` be the compensator of `[M, L]` for `P`. Then `X = X₀ + (M - C) + (A + C)` is the
canonical decomposition of `X` for `Q`. -/
theorem isCanonicalDecomposition_of_isCompensator (hPQ : P ≪ Q)
    (hX : IsCanonicalDecomposition 𝓕 P X M A) (hI : IsIntegralOperator 𝓕 P M I)
    (hK : IsIntegralOperator 𝓕 P L K) (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω)
    (hC : IsCompensator 𝓕 P (covariation I K M L) C) :
    IsCanonicalDecomposition 𝓕 Q X (M - C) (A + C) where
  isLocalMartingale := (hZ.isLocalMartingale_sub_iff_isCompensator hPQ hX.isLocalMartingale
    hX.adapted hX.cadlag hI hK hL hLc h hC.finiteVariation hC.predictable).2 hC
  adapted := hX.adapted.sub hC.finiteVariation.adapted
  cadlag ω := (hX.cadlag ω).sub (hC.finiteVariation.cadlag ω)
  zero ω := by simp only [Pi.sub_apply, hX.zero, hC.finiteVariation.zero, sub_zero]
  finiteVariation := hX.finiteVariation.add hC.finiteVariation
  predictable := hX.predictable.add hC.predictable
  eq_add t ω := by
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hX.eq_add t ω]
    ring

/-- **Which local martingales stay special.** Let `P` and `Q` be equivalent with the density process
`Z = Z₀ ℰ(L)`. A local martingale `M` for `P` is a special semimartingale for `Q` if and only if
`[M, L]` has a compensator for `P`. -/
theorem isSpecialSemimartingale_iff_exists_isCompensator (hPQ : P ≪ Q)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hI : IsIntegralOperator 𝓕 P M I) (hK : IsIntegralOperator 𝓕 P L K)
    (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    IsSpecialSemimartingale 𝓕 Q M ↔ ∃ C, IsCompensator 𝓕 P (covariation I K M L) C := by
  constructor
  · rintro ⟨-, N, B, hN⟩
    refine ⟨B, (hZ.isLocalMartingale_sub_iff_isCompensator hPQ hM hMa hMc hI hK hL hLc h
      hN.finiteVariation hN.predictable).1 ?_⟩
    convert isLocalMartingale_add (isLocalMartingale_const (P := Q) (hMa 0))
      hN.isLocalMartingale using 1
    ext t ω
    rw [Pi.sub_apply, Pi.sub_apply, hN.eq_add t ω, add_sub_cancel_right]
  · rintro ⟨C, hC⟩
    have h1 := (hZ.isLocalMartingale_sub_iff_isCompensator hPQ hM hMa hMc hI hK hL hLc h
      hC.finiteVariation hC.predictable).2 hC
    refine ⟨hMa 0, fun t ω ↦ (M - C) t ω - M 0 ω, C, ⟨isLocalMartingale_sub h1
      (isLocalMartingale_const (hMa 0)), fun t ↦ ((hMa.sub hC.finiteVariation.adapted) t).sub
        ((hMa 0).mono (𝓕.mono zero_le)), fun ω ↦ ((hMc ω).sub (hC.finiteVariation.cadlag ω)).sub
        .const, fun ω ↦ ?_, hC.finiteVariation, hC.predictable, fun t ω ↦ ?_⟩⟩
    · simp only [Pi.sub_apply, hC.finiteVariation.zero, sub_zero, sub_self]
    · simp only [Pi.sub_apply]
      ring

/-- **The martingale condition for a special semimartingale.** Let `P` and `Q` be equivalent with
the density process `Z = Z₀ ℰ(L)` and let `X = X₀ + M + A` be the canonical decomposition of `X` for
`P`. Then `X` is a local martingale for `Q` if and only if `-A` is the compensator of `[M, L]` for
`P`. -/
theorem isLocalMartingale_iff_isCompensator_neg (hPQ : P ≪ Q)
    (hX : IsCanonicalDecomposition 𝓕 P X M A) (hX0 : StronglyMeasurable[𝓕 0] (X 0))
    (hI : IsIntegralOperator 𝓕 P M I) (hK : IsIntegralOperator 𝓕 P L K)
    (hL : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω))
    (h : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω * stochasticExp K L t ω) :
    IsLocalMartingale X 𝓕 Q ↔ IsCompensator 𝓕 P (covariation I K M L) (-A) := by
  rw [← hZ.isLocalMartingale_sub_iff_isCompensator hPQ hX.isLocalMartingale hX.adapted
    hX.cadlag hI hK hL hLc h hX.finiteVariation.neg hX.predictable.neg]
  have h0 := isLocalMartingale_const (P := Q) hX0
  constructor
  · intro h1
    convert isLocalMartingale_sub h1 h0 using 1
    ext t ω
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [hX.eq_add t ω]
    ring
  · intro h1
    convert isLocalMartingale_add h1 h0 using 1
    ext t ω
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [hX.eq_add t ω]
    ring

end Exponential

/-! ### A density process which can reach zero -/

section AbsolutelyContinuous

/-- **The product rule up to a stopping time**, for `Q ≪ P`. Let `M` be a local martingale for `P`
and `F` a process of finite variation. If `[M, Z] - ∫ Z₋ dF - [F, Z]` stopped at `σ` is a local
martingale for `P`, then `M - F` stopped at `σ` is one for `Q`. -/
theorem isLocalMartingale_stoppedProcess_sub (hQP : Q ≪ P) (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P Z J) (hF : IsCadlagFiniteVariation 𝓕 F) (hσ : IsStoppingTime 𝓕 σ)
    (h : IsLocalMartingale (stoppedProcess
      (covariation I J M Z - G (leftProcess Z) - covariation G J F Z) σ) 𝓕 P) :
    IsLocalMartingale (stoppedProcess (M - F) σ) 𝓕 Q := by
  refine hZ.isLocalMartingale_stoppedProcess_of_mul hQP (hMa.sub hF.adapted)
    (fun ω ↦ (hMc ω).sub (hF.cadlag ω)) hσ ?_
  have hs := stronglyMeasurable_leftProcess hZ.adapted hZ.cadlag
  have hb := isLocallyBounded_leftProcess (P := P) hZ.adapted hZ.cadlag
  have hMs := stronglyMeasurable_leftProcess hMa hMc
  have hMb := isLocallyBounded_leftProcess (P := P) hMa hMc
  have hFs := stronglyMeasurable_leftProcess hF.adapted hF.cadlag
  have hFb := isLocallyBounded_leftProcess (P := P) hF.adapted hF.cadlag
  have h1 := isLocalMartingale_add (isLocalMartingale_add
    (isLocalMartingale_const (P := P) ((hMa 0).mul (hZ.adapted 0))) (hI.isLocalMartingale hM hs hb))
    (isLocalMartingale_sub (hJ.isLocalMartingale hZ.isLocalMartingale hMs hMb)
      (hJ.isLocalMartingale hZ.isLocalMartingale hFs hFb))
  convert isLocalMartingale_add h (isLocalMartingale_stoppedProcess h1
    ((((hMa 0).mul (hZ.adapted 0)).add (hI.adapted _ hs hb 0)).add
      ((hJ.adapted _ hMs hMb 0).sub (hJ.adapted _ hFs hFb 0))) hσ) using 1
  ext t ω
  simp only [stoppedProcess, Pi.sub_apply, Pi.mul_apply, covariation, hF.zero]
  ring

/-- **`1 / Z` is bounded on bounded time intervals if `Z` does not reach zero continuously**: it is
enough that almost surely for `P` every time `t > 0` at which the left limit of `Z` is zero comes
after a time at which `Z` itself is zero. This covers equivalent measures and a density process
which jumps to zero. After the jump `1 / Z` is zero, by `0⁻¹ = 0`. -/
theorem ae_isPathBounded_inv
    (h : ∀ᵐ ω ∂P, ∀ t, 0 < t → leftProcess Z (t, ω) = 0 → ∃ s < t, Z s ω = 0) :
    ∀ᵐ ω ∂P, IsPathBounded (fun z : ℝ≥0 × Ω ↦ (Z z.1 z.2)⁻¹) ω := by
  filter_upwards [h, hZ.ae_forall_eq_zero] with ω h h0
  -- the path of `1 / Z` is càdlàg, since zero is absorbing
  refine isPathBounded_of_isCadlag (A := fun t ω ↦ (Z t ω)⁻¹) ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : Z t ω = 0
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ ?_) (by rw [ht, inv_zero])
      rw [h0 t (.inl ht) s (le_of_lt hs), inv_zero]
    · exact ((hZ.cadlag ω).isRightContinuous t).inv₀ ht
  · rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨0, by simp⟩
    by_cases h1 : leftProcess Z (t, ω) = 0
    · obtain ⟨s, hs, hs0⟩ := h t ht h1
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hs] with u hu
      rw [h0 s (.inl hs0) u hu.1.le, inv_zero]
    · exact ⟨_, (tendsto_leftProcess ((hZ.cadlag ω).tendsto_nhdsLT t)).inv₀ h1⟩

variable [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- **The predictable form of Girsanov's theorem, locally**, for `Q ≪ P`. Let `M` be a local
martingale for `P` such that `[M, Z]` has a compensator `C` for `P`. There are stopping times `τₙ`
which localise for `Q` such that up to each `τₙ` the process `M - ∫ (1 / Z₋) dC` is a local
martingale for `Q`. No process equal to `M - ∫ (1 / Z₋) dC` at all times is assumed. -/
theorem exists_isLocalizingSequence_isLocalMartingale_sub_integral_compensator
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hI : IsIntegralOperator 𝓕 P M I) (hJ : IsIntegralOperator 𝓕 P Z J)
    (hC : IsCompensator 𝓕 P (covariation I J M Z) C) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ Q ∧ ∀ n, ∃ R : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale R 𝓕 Q ∧ ∀ ω, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω →
        R t ω = M t ω - hC.finiteVariation.integral (fun z ↦ (leftProcess Z z)⁻¹) t ω := by
  obtain ⟨τ, hτ, hτZ⟩ := hZ.exists_isLocalizingSequence_inv_le
  have hs := stronglyMeasurable_leftProcess hZ.adapted hZ.cadlag
  have hb := isLocallyBounded_leftProcess (P := P) hZ.adapted hZ.cadlag
  have hle (n : ℕ) (ω : Ω) (t : ℝ≥0) (h0 : 0 < t) (ht : (t : WithTop ℝ≥0) ≤ τ n ω) :
      ((n : ℝ) + 1)⁻¹ ≤ leftProcess Z (t, ω) := (hτZ n ω t).2 h0 ht
  have hpos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  set H : ℕ → ℝ≥0 × Ω → ℝ := fun n ↦ cutIoc (τ n) fun z ↦ (leftProcess Z z)⁻¹
  have hHs (n : ℕ) : StronglyMeasurable[𝓕.predictable] (H n) :=
    stronglyMeasurable_cutIoc (hτ.isStoppingTime n)
      (stronglyMeasurable_inv_leftProcess hZ.adapted hZ.cadlag)
  have hHe (n : ℕ) (ω : Ω) (t : ℝ≥0) (h0 : 0 < t) (ht : (t : WithTop ℝ≥0) ≤ τ n ω) :
      H n (t, ω) = (leftProcess Z (t, ω))⁻¹ := cutIoc_of_le h0 ht
  have hHb (n : ℕ) (z : ℝ≥0 × Ω) : |H n z| ≤ max ((n : ℝ) + 1) 0 :=
    abs_cutIoc_le_max (fun ω t h0 ht ↦ by
      have h1 := hle n ω t h0 ht
      rw [abs_inv, abs_of_pos ((hpos n).trans_le h1)]
      exact inv_le_of_inv_le₀ (by positivity) h1) z
  have hHb' (n : ℕ) : IsLocallyBounded 𝓕 P (H n) := isLocallyBounded_of_bounded (hHb n)
  have hCo := hC.finiteVariation.isIntegralOperator (P := P)
  have hF (n : ℕ) := hC.finiteVariation.isCadlagFiniteVariation_stieltjesOperator (hHs n) (hHb' n)
  have hFp (n : ℕ) := hC.finiteVariation.isStronglyPredictable_stieltjesOperator hC.predictable
    (hHs n) (hHb' n)
  refine ⟨τ, hτ, fun n ↦ ⟨stoppedProcess (M - hC.finiteVariation.stieltjesOperator (H n)) (τ n),
    ?_, fun ω t ht ↦ ?_⟩⟩
  · have hG := hCo.assoc (hHs n) (hHb' n)
    refine hZ.isLocalMartingale_stoppedProcess_sub hZ.absolutelyContinuous hM hMa hMc hI hJ (hF n)
      (G := fun K ↦ hC.finiteVariation.stieltjesOperator (K * H n)) (hτ.isStoppingTime n) ?_
    have h1 : IsLocalMartingale (covariation (fun K ↦ hC.finiteVariation.stieltjesOperator
        (K * H n)) J (hC.finiteVariation.stieltjesOperator (H n)) Z) 𝓕 P := by
      rw [covariation_comm]
      exact isLocalMartingale_covariation hJ hG hZ.isLocalMartingale hZ.adapted hZ.cadlag (hF n)
        (hFp n)
    have ha := stronglyAdapted_covariation hI hJ hMa hMc hZ.adapted hZ.cadlag
    have hc := isCadlag_covariation hI hJ hMa hMc hZ.adapted hZ.cadlag
    have ha' := stronglyAdapted_covariation hG hJ (hF n).adapted (hF n).cadlag hZ.adapted hZ.cadlag
    have hc' := isCadlag_covariation hG hJ (hF n).adapted (hF n).cadlag hZ.adapted hZ.cadlag
    refine isLocalMartingale_stoppedProcess_congr (hτ.isStoppingTime n)
      (isLocalMartingale_stoppedProcess (isLocalMartingale_sub hC.isLocalMartingale h1)
        (((ha.sub hC.finiteVariation.adapted) 0).sub (ha' 0)) (hτ.isStoppingTime n))
      ((ha.sub (hG.adapted _ hs hb)).sub ha')
      (fun ω ↦ ((hc ω).sub (hG.cadlag _ hs hb ω)).sub (hc' ω)) ?_
    filter_upwards [hCo.ae_eq_of_eqOn (hτ.isStoppingTime n) (hs.mul (hHs n)) (hb.mul (hHb' n))
      stronglyMeasurable_one (isLocallyBounded_of_bounded (c := 1) fun _ ↦ by simp)
      (fun ω t h0 ht ↦ by
        rw [Pi.mul_apply, hHe n ω t h0 ht, Pi.one_apply,
          mul_inv_cancel₀ ((hpos n).trans_le (hle n ω t h0 ht)).ne']), hCo.one_ae_eq]
      with ω h2 h3 t ht
    simp only [Pi.sub_apply]
    rw [h2 t ht, h3 t, hC.finiteVariation.zero, sub_zero]
  · rw [stoppedProcess_eq_of_le ht, Pi.sub_apply, Pi.sub_apply,
      hC.finiteVariation.stieltjesOperator_of_isPathBounded fun T ↦ ⟨_, fun s _ ↦ hHb n (s, ω)⟩]
    congr 1
    exact hC.finiteVariation.integral_congr_integrand fun s hs ↦
      hHe n ω s hs.1 ((WithTop.coe_le_coe.2 hs.2).trans ht)

/-- **The predictable form of Girsanov's theorem** for `Q ≪ P`. Let `M` be a local martingale for
`P` such that `[M, Z]` has a compensator `C` for `P`. Every adapted càdlàg process `N` with
`N = M - ∫ (1 / Z₋) dC` almost surely for `Q` is a local martingale for `Q`. The density process can
reach zero, also by a jump. -/
theorem isLocalMartingale_of_ae_eq_sub_integral_compensator
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hI : IsIntegralOperator 𝓕 P M I) (hJ : IsIntegralOperator 𝓕 P Z J)
    (hC : IsCompensator 𝓕 P (covariation I J M Z) C) (hN : StronglyAdapted 𝓕 N)
    (hNc : ∀ ω, IsCadlag (N · ω)) (h : ∀ᵐ ω ∂Q, ∀ t, N t ω
      = M t ω - hC.finiteVariation.integral (fun z ↦ (leftProcess Z z)⁻¹) t ω) :
    IsLocalMartingale N 𝓕 Q := by
  obtain ⟨τ, hτ, h1⟩ := hZ.exists_isLocalizingSequence_isLocalMartingale_sub_integral_compensator
    hM hMa hMc hI hJ hC
  choose R hR hRe using h1
  refine isLocalMartingale_of_forall_ae_eq (P := Q) hτ hR hN hNc fun n ↦ ?_
  filter_upwards [h] with ω h t ht
  rw [h t, hRe n ω t ht]

/-! ### The jump of the density process to zero -/

/-- The integrand `-1{Z = 0} / Z₋`. Its integral with respect to `[M, Z]` is the jump of `M` at the
time at which `Z` jumps to zero. -/
private noncomputable def zeroIntegrand (Z : ℝ≥0 → Ω → ℝ) (z : ℝ≥0 × Ω) : ℝ :=
  if Z z.1 z.2 = 0 then -(leftProcess Z z)⁻¹ else 0

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] [IsFiniteMeasure P] [IsFiniteMeasure Q] in
private lemma isStronglyProgressive_zeroIntegrand :
    IsStronglyProgressive 𝓕 (curry (zeroIntegrand Z)) := fun t ↦ by
  have h1 := hZ.adapted.isStronglyProgressive_of_rightContinuous
    (fun ω ↦ (hZ.cadlag ω).isRightContinuous) t
  have h2 := (show IsStronglyPredictable 𝓕 (curry (leftProcess Z)) from
    stronglyMeasurable_leftProcess hZ.adapted hZ.cadlag).isStronglyProgressive t
  exact (Measurable.ite (h1.measurable (measurableSet_singleton 0)) h2.measurable.inv.neg
    measurable_const).stronglyMeasurable

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- Almost surely the density process jumps to zero at most once. -/
private lemma ae_hasSum_zeroIntegrand (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hI : IsIntegralOperator 𝓕 P M I) (hJ : IsIntegralOperator 𝓕 P Z J)
    (hV : IsCadlagFiniteVariation 𝓕 V) (hVe : ∀ᵐ ω ∂P, ∀ t, covariation I J M Z t ω = V t ω) :
    ∀ᵐ ω ∂P, IsPathBounded (zeroIntegrand Z) ω ∧
      (∀ s, zeroIntegrand Z (s, ω) * (V s ω - leftProcess V (s, ω)) =
        if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0) ∧
      ∀ t, HasSum (fun s : Ioc 0 t ↦
        if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0)
          (hV.integral (zeroIntegrand Z) t ω) := by
  filter_upwards [hZ.ae_forall_eq_zero, jump_covariation_ae_eq hI hJ hMa hMc hZ.adapted hZ.cadlag,
    hVe] with ω habs hj hVe
  have key (s r : ℝ≥0) (hs : Z s ω = 0) (hr : leftProcess Z (r, ω) ≠ 0) : r ≤ s := by
    by_contra! h
    have := neBot_nhdsLT_of_pos (zero_le.trans_lt h)
    refine hr (tendsto_nhds_unique (tendsto_leftProcess ((hZ.cadlag ω).tendsto_nhdsLT r))
      (tendsto_const_nhds.congr' ?_))
    filter_upwards [Ioo_mem_nhdsLT h] with u hu using (habs s (.inl hs) u hu.1.le).symm
  have h1 : {s | zeroIntegrand Z (s, ω) ≠ 0}.Subsingleton := by
    have h2 (s) (hs : zeroIntegrand Z (s, ω) ≠ 0) : Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 := by
      by_cases h : Z s ω = 0
      · simp only [zeroIntegrand, ite_eq_left h] at hs
        exact ⟨h, fun h' ↦ hs (by rw [h', inv_zero, neg_zero])⟩
      · simp only [zeroIntegrand, ite_eq_right h, ne_eq, not_true_eq_false] at hs
    exact fun s hs r hr ↦ le_antisymm (key r s (h2 r hr).1 (h2 s hs).2)
      (key s r (h2 s hs).1 (h2 r hr).2)
  have hb := isPathBounded_of_subsingleton h1
  have h3 (s : ℝ≥0) : zeroIntegrand Z (s, ω) * (V s ω - leftProcess V (s, ω)) =
      if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0 := by
    have h4 : V s ω - leftProcess V (s, ω)
        = (M s ω - leftProcess M (s, ω)) * (Z s ω - leftProcess Z (s, ω)) := by
      rw [← hVe s, ← leftProcess_congr hVe s]
      exact hj s
    rw [h4, zeroIntegrand]
    by_cases h : Z s ω = 0
    · by_cases h' : leftProcess Z (s, ω) = 0
      · simp [h, h']
      · simp only [ite_eq_left h, ite_eq_left (And.intro h h')]
        rw [h]
        field_simp
        ring
    · simp [h]
  refine ⟨hb, h3, fun t ↦ ?_⟩
  simp only [← h3]
  exact hV.hasSum_integral_of_countable
    ((hZ.isStronglyProgressive_zeroIntegrand).measurable_path ω) hb
    (h1.countable.mono fun s h ↦ h.2)

/-- **The jump of a local martingale at the time at which the density process jumps to zero** is a
process of finite variation with a compensator. -/
theorem exists_isCompensator_jump_zero (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) :
    ∃ U C, IsCadlagFiniteVariation 𝓕 U ∧ (∀ᵐ ω ∂P, ∀ t, HasSum (fun s : Ioc 0 t ↦
      if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0)
        (U t ω)) ∧ IsCompensator 𝓕 P U C := by
  obtain ⟨I, hI⟩ := (isSemimartingale_of_isLocalMartingale hM hMa hMc
    ).isIntegrator.exists_isIntegralOperator
  obtain ⟨J, hJ⟩ := hZ.exists_isIntegralOperator
  obtain ⟨V, hV, hVe⟩ := exists_isCadlagFiniteVariation_covariation hI hJ hMa hMc hZ.adapted
    hZ.cadlag
  have h1 := hZ.ae_hasSum_zeroIntegrand hMa hMc hI hJ hV hVe
  have hHp := hZ.isStronglyProgressive_zeroIntegrand
  have hU := hV.isCadlagFiniteVariation_stieltjesOperator_of_isStronglyProgressive (P := P) hHp
    (h1.mono fun ω h ↦ h.1)
  have hd : IsLocallyDominated 𝓕 P (hV.stieltjesOperator (zeroIntegrand Z)) := by
    rw [isLocallyDominated_iff_jump hU.adapted hU.cadlag]
    refine ((isLocallyDominated_iff_jump hMa hMc).1
      (isLocallyDominated_of_isLocalMartingale hM)).mono_ae ?_
    filter_upwards [h1] with ω ⟨hb, h2, _⟩ t
    have h3 : hV.stieltjesOperator (zeroIntegrand Z) t ω
        - leftLim (hV.stieltjesOperator (zeroIntegrand Z) · ω) t
        = if Z t ω = 0 ∧ leftProcess Z (t, ω) ≠ 0 then M t ω - leftProcess M (t, ω) else 0 := by
      simp only [hV.stieltjesOperator_of_isPathBounded hb]
      exact (hV.integral_sub_leftProcess (hHp.measurable_path ω) hb t).trans (h2 t)
    rw [h3]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  obtain ⟨C, hC⟩ := hU.exists_isCompensator_iff.2 hd
  refine ⟨_, C, hU, ?_, hC⟩
  filter_upwards [h1] with ω ⟨hb, _, h2⟩ t
  rw [hV.stieltjesOperator_of_isPathBounded hb]
  exact h2 t

omit [𝓕.IsRightContinuous] in
/-- The product rule for the integral of `W` with respect to `[M, Z]`, up to a time `σ` before which
`W = 1 / Z`. What remains is the jump of `M` at the time at which `Z` jumps to zero. -/
private lemma ae_covariation_sub_eq_jump_zero (hMa : StronglyAdapted 𝓕 M)
    (hMc : ∀ ω, IsCadlag (M · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P Z J) (hV : IsCadlagFiniteVariation 𝓕 V)
    (hVe : ∀ᵐ ω ∂P, ∀ t, covariation I J M Z t ω = V t ω) (hU : IsCadlagFiniteVariation 𝓕 U)
    (hUe : ∀ᵐ ω ∂P, ∀ t, HasSum (fun s : Ioc 0 t ↦
      if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0) (U t ω))
    {W : ℝ≥0 × Ω → ℝ} (hWm : ∀ ω, Measurable fun s ↦ W (s, ω)) (hWb : ∀ ω, IsPathBounded W ω)
    (hA : IsCadlagFiniteVariation 𝓕 (hV.integral W))
    (hW : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ σ ω → W (t, ω) = (Z t ω)⁻¹)
    (hσ : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ σ ω → 0 < leftProcess Z (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ ω → covariation I J M Z t ω
      - hA.stieltjesOperator (leftProcess Z) t ω
      - covariation hA.stieltjesOperator J (hV.integral W) Z t ω
        = -hU.stieltjesOperator (leftProcess Z) t ω := by
  have hs := stronglyMeasurable_leftProcess hZ.adapted hZ.cadlag
  filter_upwards [hZ.ae_hasSum_zeroIntegrand hMa hMc hI hJ hV hVe,
    ae_hasSum_covariation (hA.isIntegralOperator (P := P)) hJ hA.adapted hA.cadlag
      (.of_forall hA.boundedVariation) hZ.adapted hZ.cadlag, hVe, hUe,
    (isLocallyBounded_leftProcess (P := P) hZ.adapted hZ.cadlag).ae_isPathBounded]
    with ω ⟨hHb, _, hHs⟩ hcov hVe hUe hZb t ht
  have hZm : Measurable fun s ↦ leftProcess Z (s, ω) :=
    ((hs.mono 𝓕.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable
  have hZm' : Measurable fun s ↦ Z s ω :=
    (hZ.adapted.isStronglyProgressive_of_rightContinuous
      fun ω ↦ (hZ.cadlag ω).isRightContinuous).measurable_path (H := uncurry Z) ω
  have hHm := hZ.isStronglyProgressive_zeroIntegrand.measurable_path ω
  have hUt (t : ℝ≥0) : U t ω = hV.integral (zeroIntegrand Z) t ω := (hUe t).unique (hHs t)
  -- the integrand of `[∫ W d[M, Z], Z]`
  set R : ℝ≥0 × Ω → ℝ := W * (uncurry Z + (-1 : ℝ) • leftProcess Z) with hR
  have hRb : IsPathBounded R ω :=
    (hWb ω).mul ((isPathBounded_of_isCadlag (hZ.cadlag ω)).add (hZb.const_smul (-1)))
  have hRm : Measurable fun s ↦ R (s, ω) := (hWm ω).mul (hZm'.add (hZm.const_smul (-1 : ℝ)))
  have hRc : {s ∈ Ioc 0 t | R (s, ω) ≠ 0}.Countable := by
    refine (countable_leftJumpSet_of_isCadlag (hZ.cadlag ω)).mono fun s hs ↦ ?_
    refine show leftProcess Z (s, ω) ≠ Z s ω from fun h ↦ hs.2 ?_
    simp [hR, h]
  have m1 : hA.stieltjesOperator (leftProcess Z) t ω = hV.integral (leftProcess Z * W) t ω := by
    rw [hA.stieltjesOperator_of_isPathBounded hZb, hV.integral_integral hA (hWm ω) (hWb ω)
      (fun _ ↦ rfl) hZm hZb]
  have m2 : covariation hA.stieltjesOperator J (hV.integral W) Z t ω = hV.integral R t ω := by
    refine (hcov t).unique ?_
    have h1 (s : ℝ≥0) : (hV.integral W s ω - leftLim (hV.integral W · ω) s)
        * (Z s ω - leftLim (Z · ω) s) = R (s, ω) * (V s ω - leftProcess V (s, ω)) := by
      rw [show hV.integral W s ω - leftLim (hV.integral W · ω) s = _ from
        hV.integral_sub_leftProcess (hWm ω) (hWb ω) s, hR]
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, uncurry_apply_pair, smul_eq_mul,
        leftProcess]
      ring
    simp only [h1]
    exact hV.hasSum_integral_of_countable hRm hRb hRc
  have m3 : hU.stieltjesOperator (leftProcess Z) t ω
      = hV.integral (leftProcess Z * zeroIntegrand Z) t ω := by
    rw [hU.stieltjesOperator_of_isPathBounded hZb, hV.integral_integral hU hHm hHb hUt hZm hZb]
  have m4 := hV.integral_one t ω
  have h1 := hV.integral_add_smul_of_measurable 1 (hZm.mul (hWm ω)) hRm (hZb.mul (hWb ω)) hRb t
  have h2 := hV.integral_add_smul_of_measurable (H := 1) 1 measurable_const (hZm.mul hHm)
    (fun _ ↦ ⟨1, fun _ _ ↦ by simp⟩) (hZb.mul hHb) t
  have h3 : hV.integral (leftProcess Z * W + (1 : ℝ) • R) t ω
      = hV.integral (1 + (1 : ℝ) • (leftProcess Z * zeroIntegrand Z)) t ω := by
    refine hV.integral_congr_integrand fun s hs ↦ ?_
    have hsσ := (WithTop.coe_le_coe.2 hs.2).trans ht
    have h4 := (hσ ω s hs.1 hsσ).ne'
    simp only [hR, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, uncurry_apply_pair, smul_eq_mul,
      Pi.one_apply, hW ω s hsσ, zeroIntegrand]
    by_cases h : Z s ω = 0
    · simp only [h, ite_true]
      field_simp
      ring
    · simp only [h, ite_false]
      field_simp
      ring
  rw [hVe t, m1, m2, m3]
  linarith

/-- **The theorem of Girsanov and Meyer in the form of Lenglart, locally**, for `Q ≪ P`. Let `M`
be a local martingale for `P`, let `V` be the bracket `[M, Z]` and `U` the jump of `M` at the time
at which `Z` jumps to zero, with the compensator `C` for `P`. There are stopping times `τₙ` which
localise for `Q` such that up to each `τₙ` the process `M - ∫ (1 / Z) dV + C` is a local martingale
for `Q`. No process equal to `M - ∫ (1 / Z) dV + C` at all times is assumed. For the existence of
`U` and `C` see `exists_isCompensator_jump_zero`. -/
theorem exists_isLocalizingSequence_isLocalMartingale_sub_integral_add
    (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P Z J) (hV : IsCadlagFiniteVariation 𝓕 V)
    (hVe : ∀ᵐ ω ∂P, ∀ t, covariation I J M Z t ω = V t ω) (hU : IsCadlagFiniteVariation 𝓕 U)
    (hUe : ∀ᵐ ω ∂P, ∀ t, HasSum (fun s : Ioc 0 t ↦
      if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0) (U t ω))
    (hC : IsCompensator 𝓕 P U C) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ Q ∧ ∀ n, ∃ R : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale R 𝓕 Q ∧ ∀ ω, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω →
        R t ω = M t ω - hV.integral (fun z ↦ (Z z.1 z.2)⁻¹) t ω + C t ω := by
  obtain ⟨τ, hτ, hτZ⟩ := hZ.exists_isLocalizingSequence_inv_le
  have hs := stronglyMeasurable_leftProcess hZ.adapted hZ.cadlag
  have hb := isLocallyBounded_leftProcess (P := P) hZ.adapted hZ.cadlag
  have hpos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  set W : ℕ → ℝ≥0 × Ω → ℝ := fun n z ↦ (stoppedProcess Z (τ n) z.1 z.2)⁻¹
  have hWp (n : ℕ) : IsStronglyProgressive 𝓕 (curry (W n)) := fun t ↦
    (((hZ.adapted.isStronglyProgressive_of_rightContinuous fun ω ↦
      (hZ.cadlag ω).isRightContinuous).stoppedProcess
        (hτ.isStoppingTime n)) t).measurable.inv.stronglyMeasurable
  have hWe (n : ℕ) (ω : Ω) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ τ n ω) :
      W n (t, ω) = (Z t ω)⁻¹ := congrArg (·⁻¹) (stoppedProcess_eq_of_le ht)
  have hWb (n : ℕ) (ω : Ω) : IsPathBounded (W n) ω := fun T ↦
    ⟨max ((n : ℝ) + 1) |(Z (τ n ω).untopA ω)⁻¹|, fun s _ ↦ by
      rcases lt_or_ge (s : WithTop ℝ≥0) (τ n ω) with h | h
      · have h1 := (hτZ n ω s).1 h
        rw [hWe n ω s h.le, abs_inv, abs_of_pos ((hpos n).trans_le h1)]
        exact (inv_le_of_inv_le₀ (by positivity) h1).trans (le_max_left _ _)
      · exact (congrArg (|·⁻¹|) (stoppedProcess_eq_of_ge h)).le.trans (le_max_right _ _)⟩
  have hA (n : ℕ) := hV.isCadlagFiniteVariation_integral (hWp n) (hWb n)
  have hCo := hC.finiteVariation.isIntegralOperator (P := P)
  refine ⟨τ, hτ, fun n ↦ ⟨stoppedProcess (M - (hV.integral (W n) + (-1 : ℝ) • C)) (τ n),
    ?_, fun ω t ht ↦ ?_⟩⟩
  · have hAo := (hA n).isIntegralOperator (P := P)
    have hF := (hA n).add (hC.finiteVariation.const_smul (-1))
    have hG := hAo.add (hCo.const_smul (-1))
    refine hZ.isLocalMartingale_stoppedProcess_sub hZ.absolutelyContinuous hM hMa hMc hI hJ hF
      (G := fun K ↦ (hA n).stieltjesOperator K
        + (-1 : ℝ) • hC.finiteVariation.stieltjesOperator K) (hτ.isStoppingTime n) ?_
    have h1 : IsLocalMartingale (covariation hC.finiteVariation.stieltjesOperator J C Z) 𝓕 P := by
      rw [covariation_comm]
      exact isLocalMartingale_covariation hJ hCo hZ.isLocalMartingale hZ.adapted hZ.cadlag
        hC.finiteVariation hC.predictable
    have h2 := hC.integral hU hs hb
    have h0 := (stronglyAdapted_covariation hCo hJ hC.finiteVariation.adapted
      hC.finiteVariation.cadlag hZ.adapted hZ.cadlag 0).sub
        (((hU.isIntegralOperator (P := P)).adapted _ hs hb 0).sub (hCo.adapted _ hs hb 0))
    refine isLocalMartingale_stoppedProcess_congr (hτ.isStoppingTime n)
      (isLocalMartingale_stoppedProcess (isLocalMartingale_sub h1 h2.isLocalMartingale) h0
        (hτ.isStoppingTime n))
      (((stronglyAdapted_covariation hI hJ hMa hMc hZ.adapted hZ.cadlag).sub
        (hG.adapted _ hs hb)).sub
          (stronglyAdapted_covariation hG hJ hF.adapted hF.cadlag hZ.adapted hZ.cadlag))
      (fun ω ↦ ((isCadlag_covariation hI hJ hMa hMc hZ.adapted hZ.cadlag ω).sub
        (hG.cadlag _ hs hb ω)).sub
          (isCadlag_covariation hG hJ hF.adapted hF.cadlag hZ.adapted hZ.cadlag ω)) ?_
    filter_upwards [covariation_add_smul_ae_eq hG hAo hCo hJ (hA n).adapted (hA n).cadlag
        hC.finiteVariation.adapted hC.finiteVariation.cadlag hZ.adapted hZ.cadlag,
      hZ.ae_covariation_sub_eq_jump_zero hMa hMc hI hJ hV hVe hU hUe
        (fun ω ↦ (hWp n).measurable_path ω) (hWb n) (hA n) (hWe n)
        fun ω t h0 ht ↦ (hpos n).trans_le ((hτZ n ω t).2 h0 ht)] with ω h3 h4 t ht
    have h5 := h4 t ht
    have h6 := h3 t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h6 ⊢
    linarith
  · rw [stoppedProcess_eq_of_le ht, hV.integral_congr_integrand
      (H := fun z ↦ (Z z.1 z.2)⁻¹) (G := W n) (t := t) (ω := ω)
      fun s hs ↦ (hWe n ω s ((WithTop.coe_le_coe.2 hs.2).trans ht)).symm]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The theorem of Girsanov and Meyer in the form of Lenglart**, for `Q ≪ P`. Let `M` be a local
martingale for `P`, let `V` be the bracket `[M, Z]` and `U` the jump of `M` at the time at which `Z`
jumps to zero, with the compensator `C` for `P`. Every adapted càdlàg process `N` with
`N = M - ∫ (1 / Z) dV + C` almost surely for `Q` is a local martingale for `Q`. It is the local form
`exists_isLocalizingSequence_isLocalMartingale_sub_integral_add`, glued. -/
theorem isLocalMartingale_of_ae_eq_sub_integral_add (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P Z J) (hV : IsCadlagFiniteVariation 𝓕 V)
    (hVe : ∀ᵐ ω ∂P, ∀ t, covariation I J M Z t ω = V t ω) (hU : IsCadlagFiniteVariation 𝓕 U)
    (hUe : ∀ᵐ ω ∂P, ∀ t, HasSum (fun s : Ioc 0 t ↦
      if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0) (U t ω))
    (hC : IsCompensator 𝓕 P U C) (hN : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω))
    (h : ∀ᵐ ω ∂Q, ∀ t, N t ω
      = M t ω - hV.integral (fun z ↦ (Z z.1 z.2)⁻¹) t ω + C t ω) :
    IsLocalMartingale N 𝓕 Q := by
  obtain ⟨τ, hτ, h1⟩ := hZ.exists_isLocalizingSequence_isLocalMartingale_sub_integral_add
    hM hMa hMc hI hJ hV hVe hU hUe hC
  choose R hR hRe using h1
  refine isLocalMartingale_of_forall_ae_eq (P := Q) hτ hR hN hNc fun n ↦ ?_
  filter_upwards [h] with ω h t ht
  rw [h t, hRe n ω t ht]

omit hZ [IsFiniteMeasure P] [IsFiniteMeasure Q] [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- Without a jump of the density process to zero there is nothing to correct. -/
private lemma isCompensator_zero : IsCompensator 𝓕 P (0 : ℝ≥0 → Ω → ℝ) 0 :=
  ⟨⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ .const, fun _ ↦ rfl, fun _ ↦
    (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩, stronglyMeasurable_zero, by
      simpa using Martingale.IsLocalMartingale (martingale_zero ℝ 𝓕 P) fun _ ↦ .const⟩

/-- **The theorem of Girsanov and Meyer** for `Q ≪ P`, if the density process does not jump to
zero. Let `M` be a local martingale for `P` and `V` the bracket `[M, Z]`. Every adapted càdlàg
process `N` with `N = M - ∫ (1 / Z) dV` almost surely for `Q` is a local martingale for `Q`. -/
theorem isLocalMartingale_of_ae_eq_sub_integral (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P Z J) (hV : IsCadlagFiniteVariation 𝓕 V)
    (hVe : ∀ᵐ ω ∂P, ∀ t, covariation I J M Z t ω = V t ω)
    (h0 : ∀ᵐ ω ∂P, ∀ t, Z t ω = 0 → leftProcess Z (t, ω) = 0) (hN : StronglyAdapted 𝓕 N)
    (hNc : ∀ ω, IsCadlag (N · ω))
    (h : ∀ᵐ ω ∂Q, ∀ t, N t ω = M t ω - hV.integral (fun z ↦ (Z z.1 z.2)⁻¹) t ω) :
    IsLocalMartingale N 𝓕 Q := by
  refine hZ.isLocalMartingale_of_ae_eq_sub_integral_add hM hMa hMc hI hJ hV hVe
    (isCompensator_zero (P := P)).finiteVariation ?_ isCompensator_zero hN hNc (by simpa using h)
  filter_upwards [h0] with ω h0 t
  convert (hasSum_zero : HasSum (fun _ : Ioc 0 t ↦ (0 : ℝ)) 0) using 2 with s
  exact ite_eq_right fun h ↦ h.2 (h0 s h.1)

/-- **The theorem of Girsanov and Meyer in the form of Lenglart, for the process itself.** Let `M`
be a local martingale for `P`, let `V` be the bracket `[M, Z]` and `U` the jump of `M` at the time
at which `Z` jumps to zero, with the compensator `C` for `P`. If `1 / Z` is bounded on bounded time
intervals along `P`-almost every path, then `M - ∫ (1 / Z) dV + C` is a local martingale for `Q`.
The bound holds if `Z` does not reach zero continuously, see `ae_isPathBounded_inv`. -/
theorem isLocalMartingale_sub_integral_inv_add (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P Z J) (hV : IsCadlagFiniteVariation 𝓕 V)
    (hVe : ∀ᵐ ω ∂P, ∀ t, covariation I J M Z t ω = V t ω) (hU : IsCadlagFiniteVariation 𝓕 U)
    (hUe : ∀ᵐ ω ∂P, ∀ t, HasSum (fun s : Ioc 0 t ↦
      if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0) (U t ω))
    (hC : IsCompensator 𝓕 P U C)
    (hb : ∀ᵐ ω ∂P, IsPathBounded (fun z : ℝ≥0 × Ω ↦ (Z z.1 z.2)⁻¹) ω) :
    IsLocalMartingale (M - hV.stieltjesOperator (fun z ↦ (Z z.1 z.2)⁻¹) + C) 𝓕 Q := by
  have hp : IsStronglyProgressive 𝓕 (curry fun z : ℝ≥0 × Ω ↦ (Z z.1 z.2)⁻¹) := fun t ↦
    ((hZ.adapted.isStronglyProgressive_of_rightContinuous
      fun ω ↦ (hZ.cadlag ω).isRightContinuous) t).measurable.inv.stronglyMeasurable
  have hA := hV.isCadlagFiniteVariation_stieltjesOperator_of_isStronglyProgressive (P := P) hp hb
  refine hZ.isLocalMartingale_of_ae_eq_sub_integral_add hM hMa hMc hI hJ hV hVe hU hUe hC
    ((hMa.sub hA.adapted).add hC.finiteVariation.adapted)
    (fun ω ↦ ((hMc ω).sub (hA.cadlag ω)).add (hC.finiteVariation.cadlag ω)) ?_
  filter_upwards [hZ.absolutelyContinuous.ae_le hb] with ω h t
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hV.stieltjesOperator_of_isPathBounded h]

/-- **Lenglart's form with everything it needs.** Let `M` be a local martingale for `P`, and let
`1 / Z` be bounded on bounded time intervals along `P`-almost every path. Then there are a version
`V` of finite variation of the bracket `[M, Z]`, the jump `U` of `M` at the time at which `Z` jumps
to zero and its compensator `C` for `P`, and `M - ∫ (1 / Z) dV + C` is a local martingale for
`Q`. -/
theorem exists_isLocalMartingale_sub_integral_inv_add (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hb : ∀ᵐ ω ∂P, IsPathBounded (fun z : ℝ≥0 × Ω ↦ (Z z.1 z.2)⁻¹) ω) :
    ∃ V U C, ∃ hV : IsCadlagFiniteVariation 𝓕 V,
      (∀ᵐ ω ∂P, ∀ t, covariation (stochInt 𝓕 P M) (stochInt 𝓕 P Z) M Z t ω = V t ω) ∧
      IsCadlagFiniteVariation 𝓕 U ∧ (∀ᵐ ω ∂P, ∀ t, HasSum (fun s : Ioc 0 t ↦
        if Z s ω = 0 ∧ leftProcess Z (s, ω) ≠ 0 then M s ω - leftProcess M (s, ω) else 0)
          (U t ω)) ∧
      IsCompensator 𝓕 P U C ∧
      IsLocalMartingale (M - hV.stieltjesOperator (fun z ↦ (Z z.1 z.2)⁻¹) + C) 𝓕 Q := by
  have hI := isIntegralOperator_stochInt (isSemimartingale_of_isLocalMartingale hM hMa hMc
    ).isIntegrator.exists_isIntegralOperator
  have hJ := isIntegralOperator_stochInt hZ.exists_isIntegralOperator
  obtain ⟨V, hV, hVe⟩ := exists_isCadlagFiniteVariation_covariation hI hJ hMa hMc hZ.adapted
    hZ.cadlag
  obtain ⟨U, C, hU, hUe, hC⟩ := hZ.exists_isCompensator_jump_zero hM hMa hMc
  exact ⟨V, U, C, hV, hVe, hU, hUe, hC,
    hZ.isLocalMartingale_sub_integral_inv_add hM hMa hMc hI hJ hV hVe hU hUe hC hb⟩

/-- **The predictable form of Girsanov's theorem, for the process itself.** Let `M` be a local
martingale for `P` such that `[M, Z]` has a compensator `C` for `P`. If `1 / Z` is bounded on
bounded time intervals along `P`-almost every path, then `M - ∫ (1 / Z₋) dC` is a local martingale
for `Q`. The density process can jump to zero. -/
theorem isLocalMartingale_sub_integral_inv_leftProcess (hM : IsLocalMartingale M 𝓕 P)
    (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω)) (hI : IsIntegralOperator 𝓕 P M I)
    (hJ : IsIntegralOperator 𝓕 P Z J) (hC : IsCompensator 𝓕 P (covariation I J M Z) C)
    (hb : ∀ᵐ ω ∂P, IsPathBounded (fun z : ℝ≥0 × Ω ↦ (Z z.1 z.2)⁻¹) ω) :
    IsLocalMartingale (M - hC.finiteVariation.stieltjesOperator fun z ↦ (leftProcess Z z)⁻¹)
      𝓕 Q := by
  have hb' : ∀ᵐ ω ∂P, IsPathBounded (fun z ↦ (leftProcess Z z)⁻¹) ω :=
    hb.mono fun ω h ↦ h.inv_leftProcess (hZ.cadlag ω)
  have hA := hC.finiteVariation.isCadlagFiniteVariation_stieltjesOperator_of_isStronglyProgressive
    (P := P) (show IsStronglyPredictable 𝓕 (curry fun z ↦ (leftProcess Z z)⁻¹) from
      stronglyMeasurable_inv_leftProcess hZ.adapted hZ.cadlag).isStronglyProgressive hb'
  refine hZ.isLocalMartingale_of_ae_eq_sub_integral_compensator hM hMa hMc hI hJ hC
    (hMa.sub hA.adapted) (fun ω ↦ (hMc ω).sub (hA.cadlag ω)) ?_
  filter_upwards [hZ.absolutelyContinuous.ae_le hb'] with ω h t
  rw [Pi.sub_apply, Pi.sub_apply, hC.finiteVariation.stieltjesOperator_of_isPathBounded h]

/-- **The theorem of Girsanov and Meyer** for equivalent measures. Let `M` be a local martingale for
`P` and `V` the bracket `[M, Z]`. Then `M - ∫ (1 / Z) dV` is a local martingale for `Q`. -/
theorem isLocalMartingale_sub_integral_inv (hPQ : P ≪ Q)
    (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))
    (hI : IsIntegralOperator 𝓕 P M I) (hJ : IsIntegralOperator 𝓕 P Z J)
    (hV : IsCadlagFiniteVariation 𝓕 V) (hVe : ∀ᵐ ω ∂P, ∀ t, covariation I J M Z t ω = V t ω) :
    IsLocalMartingale (M - hV.stieltjesOperator fun z ↦ (Z z.1 z.2)⁻¹) 𝓕 Q := by
  have h0 := hZ.ae_forall_ne_zero hPQ
  simpa using hZ.isLocalMartingale_sub_integral_inv_add hM hMa hMc hI hJ hV hVe
    (isCompensator_zero (P := P)).finiteVariation
    (h0.mono fun ω h t ↦ by simp [(h _).1, hasSum_zero]) isCompensator_zero
    (hZ.ae_isPathBounded_inv (h0.mono fun ω h t _ h' ↦ absurd h' (h t).2))

end AbsolutelyContinuous

end IsDensityProcess

end MathFinLib
