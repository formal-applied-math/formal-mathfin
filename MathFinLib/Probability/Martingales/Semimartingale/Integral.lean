/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegrator
public import MathFinLib.Probability.Martingales.SemimartingaleIntegral
public import BrownianMotion.StochasticIntegral.StochasticIntegral
import MathFinLib.Probability.Brownian.Ito.StochasticIntegralCharacterisation

/-!
# The stochastic integral of a semimartingale with jumps

A semimartingale is a process `X = X₀ + M + A` with a càdlàg local martingale `M` and an adapted
càdlàg process `A` of locally bounded variation. Both parts may jump. For a finite measure `P` and a
filtration complete for `P`, every semimartingale has exactly one integral `H ↦ ∫ H dX` of the
locally bounded predictable processes (`IsSemimartingale.exists_isIntegralOperator`).
Right-continuity of the filtration is not needed. Without it, however, locally bounded means more
than bounded on each path, because `IsLocallyBounded` asks for stopping times of the filtration; an
example is given there. A general local martingale need not be locally square integrable, and no
decomposition of it is used.

The integral agrees with the integrals which are built in another way.

* Against a process of finite variation it is the Stieltjes integral along the paths. For
  `X = X₀ + M + A` it is `∫ H dM + ∫ H dA`, whatever the decomposition.
* Against a continuous semimartingale it is `IsSemimartingaleIntegral`, and against a continuous
  local martingale `IsLocalMartingaleIntegral`, which is built from the bracket.
* At each time it is a stochastic integral in the sense of BrownianMotion's `IsStochasticIntegral`,
  which describes the integral at one time. `IsIntegralOperator` describes it as a process.

The integral against a local martingale with jumps is a local martingale
(`IsIntegralOperator.isLocalMartingale`), the integration by parts formula is the definition of
`covariation`, and Itô's formula with jumps is `ito_formula_cadlag`. What is not here: integrands
which are not locally bounded, for which see `IsVectorIntegral`, and the converse that every
integrator is a semimartingale, for which see `isIntegrator_iff_isSemimartingale`.

## Main definitions

* `IsSemimartingale`: semimartingales, jumps allowed.

## Main results

* `isSemimartingale_of_isLocalMartingale`: adapted càdlàg local martingales are semimartingales.
* `IsSemimartingale.add`: the sum of two semimartingales is a semimartingale.
* `IsSemimartingale.isIntegrator`: a semimartingale is an integrator, for every filtration.
* `IsSemimartingale.exists_isIntegralOperator`: existence and uniqueness of the integral.
* `IsIntegralOperator.ae_eq_stieltjes`, `IsIntegralOperator.ae_eq_setIntegral_vectorMeasure`: the
  integral against a process of finite variation, along the paths.
* `IsIntegralOperator.time_ae_eq`: the integral against the time `t` is the Lebesgue integral.
* `IsIntegralOperator.ae_eq_add_integral`: the integral as a sum over a decomposition.
* `IsIntegralOperator.isStochasticIntegral`: BrownianMotion's characterisation at one time.
* `IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff`: agreement for continuous
  semimartingales.
* `IsLocalMartingaleIntegral.ae_eq_of_isIntegralOperator`: agreement for continuous local
  martingales.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapters II–IV
* [K. Bichteler, *Stochastic Integration and Lᵖ-Theory of Semimartingales*][Bichteler1981]
* [M. Métivier and J. Pellaumail, *Mesures stochastiques à valeurs dans des espaces
  L⁰*][MetivierPellaumail1977]
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], IV.2

## Tags

semimartingale, stochastic integral, jumps, local martingale, finite variation, uniqueness,
MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X Y M A F N : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ} {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}

/-! ### Semimartingales -/

/-- A **semimartingale**: `X = X₀ + M + A` with `M` a càdlàg local martingale and `A` càdlàg,
adapted and of locally bounded variation, both from `0`. Jumps are allowed in both. Textbooks ask
for the equation and for the path properties almost surely. Here they hold at every `ω`, and that
`M` is adapted is a condition of its own. -/
def IsSemimartingale (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyMeasurable[𝓕 0] (X 0) ∧ ∃ M A : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P ∧
    StronglyAdapted 𝓕 M ∧ (∀ ω, IsCadlag (M · ω)) ∧ (∀ ω, M 0 ω = 0) ∧
    IsCadlagFiniteVariation 𝓕 A ∧ ∀ t ω, X t ω = X 0 ω + M t ω + A t ω

/-- **Every semimartingale is an integrator**, for a finite measure and any filtration. -/
theorem IsSemimartingale.isIntegrator [IsFiniteMeasure P] (hX : IsSemimartingale 𝓕 P X) :
    IsIntegrator 𝓕 P X := by
  obtain ⟨h0, M, A, hMl, hMa, hMc, -, hAv, h⟩ := hX
  have e : X = (fun _ ↦ X 0) + M + A := funext₂ h
  rw [e]
  exact ((isIntegrator_const h0).add (isIntegrator_of_isLocalMartingale hMl hMa hMc)).add
    hAv.isIntegrator

/-- **An adapted càdlàg local martingale is a semimartingale.** Its value at the time `0` need not
be integrable. -/
theorem isSemimartingale_of_isLocalMartingale [IsFiniteMeasure P] (hM : IsLocalMartingale M 𝓕 P)
    (ha : StronglyAdapted 𝓕 M) (hc : ∀ ω, IsCadlag (M · ω)) : IsSemimartingale 𝓕 P M := by
  have h0 (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (M 0) := (ha 0).mono (𝓕.mono zero_le)
  have hc' (ω : Ω) : IsCadlag fun t ↦ M t ω - M 0 ω := (hc ω).sub IsCadlag.const
  refine ⟨ha 0, fun t ω ↦ M t ω - M 0 ω, 0, ?_, fun t ↦ (ha t).sub (h0 t), hc',
    fun ω ↦ sub_self _, ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ IsCadlag.const, fun _ ↦ rfl,
      fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn⟩, fun t ω ↦ by simp⟩
  obtain ⟨τ, hτ, h⟩ := hM
  refine ⟨τ, hτ, fun n ↦ ⟨?_, isStable_isCadlag _ hc' _ (hτ.isStoppingTime n)⟩⟩
  convert (h n).1.sub (martingale_const_fun 𝓕 P ((h n).1.stronglyAdapted 0)
    ((h n).1.integrable 0)) using 1
  ext t ω
  by_cases hω : ⊥ < τ n ω
  · simp only [stoppedProcess, indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hω), Pi.sub_apply,
      untopA_min_zero]
  · simp only [stoppedProcess, indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from hω), Pi.sub_apply,
      sub_zero]

/-- The sum of two semimartingales is a semimartingale. -/
theorem IsSemimartingale.add [IsFiniteMeasure P] (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y) : IsSemimartingale 𝓕 P (X + Y) := by
  obtain ⟨hX0, M, A, hM, hMa, hMc, hM0, hA, h⟩ := hX
  obtain ⟨hY0, N, B, hN, hNa, hNc, hN0, hB, h'⟩ := hY
  exact ⟨hX0.add hY0, M + N, A + B, isLocalMartingale_add hM hN, hMa.add hNa,
    fun ω ↦ (hMc ω).add (hNc ω), fun ω ↦ by simp [hM0, hN0], hA.add hB,
    fun t ω ↦ by simp only [Pi.add_apply]; linarith [h t ω, h' t ω]⟩

/-- An adapted càdlàg process which is indistinguishable from a semimartingale is one. -/
theorem IsSemimartingale.congr_ae (hX : IsSemimartingale 𝓕 P X) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) (hXY : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    IsSemimartingale 𝓕 P Y := by
  obtain ⟨-, M, A, hM, -, -, -, hA, h⟩ := hX
  have hNa : StronglyAdapted 𝓕 fun t ω ↦ Y t ω - Y 0 ω - A t ω := fun t ↦
    ((hY t).sub ((hY 0).mono (𝓕.mono zero_le))).sub (hA.adapted t)
  have hNc (ω : Ω) : IsCadlag fun t ↦ Y t ω - Y 0 ω - A t ω :=
    ((hYc ω).sub .const).sub (hA.cadlag ω)
  refine ⟨hY 0, _, A, isLocalMartingale_congr_ae hM hNa hNc ?_, hNa, hNc,
    fun ω ↦ by simp [hA.zero], hA, fun t ω ↦ by ring⟩
  filter_upwards [hXY] with ω h1 t
  linarith [h t ω, h1 t, h1 0]

section Complete

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- The function `stochInt` is an integral operator of every semimartingale. -/
theorem IsSemimartingale.isIntegralOperator_stochInt (hX : IsSemimartingale 𝓕 P X) :
    IsIntegralOperator 𝓕 P X (stochInt 𝓕 P X) :=
  MathFinLib.isIntegralOperator_stochInt hX.isIntegrator.exists_isIntegralOperator

/-- **Every semimartingale has exactly one stochastic integral.** Let `P` be a finite measure, `𝓕` a
filtration complete for `P` and `X` a semimartingale, jumps allowed. There is a map
`H ↦ ∫ H dX` on the locally bounded predictable processes, with adapted càdlàg values, which is
linear, equals the elementary integral on simple integrands and is continuous under dominated
convergence. Any other such map gives indistinguishable processes.

Completeness asks that every subset of a `P`-null set lies in `𝓕 0`, so the σ-algebra of the
probability space is itself complete for `P`. The filtration need not be right-continuous, but the
stopping times in `IsLocallyBounded` are those of `𝓕`. -/
theorem IsSemimartingale.exists_isIntegralOperator (hX : IsSemimartingale 𝓕 P X) :
    ∃ I, IsIntegralOperator 𝓕 P X I ∧ ∀ J, IsIntegralOperator 𝓕 P X J →
      ∀ H, StronglyMeasurable[𝓕.predictable] H → IsLocallyBounded 𝓕 P H →
        ∀ᵐ ω ∂P, ∀ t, J H t ω = I H t ω :=
  ⟨_, hX.isIntegralOperator_stochInt, fun _ hJ _ hH hb ↦
    hJ.ae_eq hX.isIntegralOperator_stochInt hH hb⟩

/-! ### The part of finite variation -/

/-- **The integral as a sum.** Let `X = X₀ + M + A` with `A` of finite variation. Integrals `I`
against `X` and `J` against `M` satisfy `∫ H dX = ∫ H dM + ∫ H dA`, where the last integral is
taken along the paths, for a finite measure `P`, a complete filtration and a locally bounded
predictable `H`. In particular the sum does not depend on the decomposition. -/
theorem IsIntegralOperator.ae_eq_add_integral (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P M J) (hA : IsCadlagFiniteVariation 𝓕 A)
    (h : ∀ t ω, X t ω = X 0 ω + M t ω + A t ω) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, I H t ω = J H t ω + hA.integral H t ω := by
  have hS := ((hJ.add hA.isIntegralOperator).iff_of_sub_zero (Y := X)).2 (.of_forall fun ω t ↦ by
    simp only [Pi.add_apply]
    linarith [h t ω, h 0 ω])
  filter_upwards [hI.ae_eq hS hH hb, hA.stieltjesOperator_ae_eq hb] with ω h1 h2 t
  rw [h1 t, Pi.add_apply, Pi.add_apply, h2 t]

/-- **Every integral against a process of finite variation is the Stieltjes integral** along the
paths, for a finite measure `P`, a complete filtration and a locally bounded predictable `H`. -/
theorem IsIntegralOperator.ae_eq_stieltjes
    (hI : IsIntegralOperator 𝓕 P A I) (hA : IsCadlagFiniteVariation 𝓕 A)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, I H t ω = hA.integral H t ω := by
  filter_upwards [hI.ae_eq hA.isIntegralOperator hH hb,
    hA.stieltjesOperator_ae_eq hb] with ω h1 h2 t
  rw [h1 t, h2 t]

/-- **The integral against the time is the Lebesgue integral**: `∫₀ᵗ H dX = ∫₀ᵗ H ds` if `X t = t`
for all `t`, almost surely, for a finite measure `P`, a complete filtration and a locally bounded
predictable `H`. -/
theorem IsIntegralOperator.time_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = t) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, I H t ω = ∫ s in Ioc 0 t, H (s, ω) ∂ItoIntegralL2.timeMeasure := by
  have hA := isCadlagIncreasing_time (𝓕 := 𝓕)
  have hI' : IsIntegralOperator 𝓕 P (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) I :=
    hI.iff_of_sub_zero.2 (hX.mono fun ω h t ↦ by rw [h, h])
  filter_upwards [hI'.ae_eq_stieltjes hA.isCadlagFiniteVariation hH hb] with ω h t
  rw [h t, hA.integral_eq_pathIntegral, IsCadlagIncreasing.pathIntegral,
    hA.pathMeasure_eq_timeMeasureT t fun _ ↦ rfl]
  rfl

/-- Every integral against a process of finite variation is, on `[0, T]`, the integral against the
vector measure of the path stopped at `T`, for a finite measure `P`, a complete filtration and a
locally bounded predictable `H`. -/
theorem IsIntegralOperator.ae_eq_setIntegral_vectorMeasure
    (hI : IsIntegralOperator 𝓕 P A I) (hA : IsCadlagFiniteVariation 𝓕 A)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ T, ∀ t ≤ T, I H t ω
      = ∫ᵛ s in Ioc 0 t, H (s, ω) ∂•(hA.boundedVariationOn_stopped T ω).vectorMeasure := by
  filter_upwards [hI.ae_eq_stieltjes hA hH hb, hb.ae_isPathBounded] with ω h1 h2 T t ht
  rw [h1 t, hA.integral_eq_setIntegral_stopped ht hH h2]

/-! ### BrownianMotion's characterisation at one time -/

omit [IsFiniteMeasure P] in
/-- **The integral is a stochastic integral in BrownianMotion's sense.** Let `P` be a measure, `𝓕`
a filtration complete for `P` and `I` an integral operator for `X`. For each time `t` the map
`H ↦ ∫₀ᵗ H dX`, on the processes which are indistinguishable from a predictable, locally bounded
one, satisfies `IsStochasticIntegral` for the integrator `X` stopped at `t`. -/
theorem IsIntegralOperator.isStochasticIntegral
    (hI : IsIntegralOperator 𝓕 P X I) (t : ℝ≥0) :
    ∃ J : (ℝ≥0 → Ω → ℝ) → Ω → ℝ,
      IsStochasticIntegral P (fun s ↦ X (min s t)) 𝓕 J
        {H | ∃ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G ∧ IsLocallyBounded 𝓕 P G ∧
          ∀ᵐ ω ∂P, ∀ s, H s ω = G (s, ω)} ∧
      ∀ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G → IsLocallyBounded 𝓕 P G →
        J (fun s ω ↦ G (s, ω)) =ᵐ[P] I G t := by
  -- the value does not depend on the predictable version
  have h (H : ℝ≥0 → Ω → ℝ) : ∃ Y : Ω → ℝ, ∀ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G →
      IsLocallyBounded 𝓕 P G → (∀ᵐ ω ∂P, ∀ s, H s ω = G (s, ω)) → Y =ᵐ[P] I G t := by
    by_cases h : ∃ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G ∧
      IsLocallyBounded 𝓕 P G ∧ ∀ᵐ ω ∂P, ∀ s, H s ω = G (s, ω)
    · obtain ⟨G, hG, hGb, h⟩ := h
      refine ⟨I G t, fun G' hG' hGb' h' ↦ ?_⟩
      filter_upwards [hI.ae_eq_of_indistinguishable hG hGb hG' hGb'
        (by filter_upwards [h, h'] with ω h1 h2 s _ using (h1 s).symm.trans (h2 s))] with ω h1
      exact h1 t
    · exact ⟨0, fun G hG hGb h' ↦ absurd ⟨G, hG, hGb, h'⟩ h⟩
  choose J hJ using h
  refine ⟨J, StochasticIntegralCharacterisation.General.isStochasticIntegral_of_predictable_versions
    (FilteredIto.CommonPredictable.generateFrom_predictableRectangles 𝓕) ?_
      fun H ⟨G, hG, _, h⟩ ↦ ⟨fun s ω ↦ G (s, ω), hG, h⟩,
    fun G hG hGb ↦ hJ _ G hG hGb (.of_forall fun _ _ ↦ rfl)⟩
  -- on a band the integral is the elementary one
  have simple (V : SimpleProcess ℝ 𝓕) {a b : ℝ≥0} {W : Ω → ℝ} (hV : V.value = .single (a, b) W)
      {H : ℝ≥0 → Ω → ℝ} (h : ∀ s ω, H s ω = V s ω) :
      (∃ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G ∧ IsLocallyBounded 𝓕 P G ∧
        ∀ᵐ ω ∂P, ∀ s, H s ω = G (s, ω)) ∧ J H =ᵐ[P] W * (X (min b t) - X (min a t)) := by
    refine ⟨⟨Function.uncurry ⇑V, V.isStronglyPredictable, isLocallyBounded_simpleProcess V,
      .of_forall fun ω s ↦ h s ω⟩, ?_⟩
    filter_upwards [hI.simple V, hJ H _ V.isStronglyPredictable (isLocallyBounded_simpleProcess V)
      (.of_forall fun ω s ↦ h s ω)] with ω h1 h2
    rw [h2, h1 t, simpleInt, simpleIntegral_apply]
    change V.value.sum (fun p v ↦ v ω * (X (min p.2 t) ω - X (min p.1 t) ω)) = _
    rw [hV, Finsupp.sum_single_index (by simp)]
    rfl
  refine ⟨fun H ⟨G, hG, hGb, h⟩ ↦ ?_, fun i j hij W ↦ ?_, fun i W ↦ ?_,
    fun H₁ H₂ ⟨G₁, hG₁, hb₁, h₁⟩ ⟨G₂, hG₂, hb₂, h₂⟩ ↦ ?_, fun H a ⟨G, hG, hGb, h⟩ ↦ ?_,
    fun H₁ H₂ ⟨G, hG, hGb, h⟩ h' ↦ ?_, fun Hn Hd Hl hn ⟨D, hD, hDb, hd⟩ hdom hlim ↦ ?_⟩
  · exact ((hI.adapted G hG hGb t).mono (𝓕.le t)).aestronglyMeasurable.congr (hJ H G hG hGb h).symm
  · refine simple (bandProcess i j hij W (@SimpleFunc.measurable _ _ (𝓕 i) _ W)
      (@SimpleFunc.exists_forall_norm_le _ _ (𝓕 i) _ W)) rfl fun s ω ↦ ?_
    rw [coe_bandProcess, indicator_apply]
  · have hW := @SimpleFunc.measurable _ _ (𝓕 ⊥) _ W
    have hWb := @SimpleFunc.exists_forall_norm_le _ _ (𝓕 ⊥) _ W
    refine simple { bandProcess 0 i zero_le W hW hWb with
      valueBot := W, measurable_valueBot := hW, bounded_valueBot := hWb } rfl
      fun s ω ↦ ?_
    rw [SimpleProcess.apply_eq]
    change _ = _ + (Finsupp.single (0, i) (W : Ω → ℝ)).sum
      (fun p v ↦ (Ioc p.1 p.2).indicator (fun _ ↦ v ω) s)
    rw [Finsupp.sum_single_index (by simp)]
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [indicator_apply, hs, pos_iff_ne_zero.2 hs]
  · have hG := hG₁.add (hG₂.const_smul (1 : ℝ))
    have hGb := hb₁.add (hb₂.const_mul 1)
    have h : ∀ᵐ ω ∂P, ∀ s, (H₁ + H₂) s ω = (G₁ + (1 : ℝ) • G₂) (s, ω) := by
      filter_upwards [h₁, h₂] with ω h1 h2 s
      simp [h1 s, h2 s]
    refine ⟨⟨_, hG, hGb, h⟩, ?_⟩
    filter_upwards [hJ _ _ hG hGb h, hJ _ _ hG₁ hb₁ h₁, hJ _ _ hG₂ hb₂ h₂,
      hI.add_smul 1 G₁ G₂ hG₁ hb₁ hG₂ hb₂] with ω h1 h2 h3 h4
    rw [h1, h4 t, Pi.add_apply, h2, h3, one_mul]
  · have hG' := hG.add (hG.const_smul (a - 1))
    have hGb' := hGb.add (hGb.const_mul (a - 1))
    have h' : ∀ᵐ ω ∂P, ∀ s, (a • H) s ω = (G + (a - 1) • G) (s, ω) := by
      filter_upwards [h] with ω h1 s
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h1 s]
      ring
    refine ⟨⟨_, hG', hGb', h'⟩, ?_⟩
    filter_upwards [hJ _ _ hG' hGb' h', hJ _ _ hG hGb h, hI.add_smul (a - 1) G G hG hGb hG hGb]
      with ω h1 h2 h3
    rw [h1, h3 t, Pi.smul_apply, h2, smul_eq_mul]
    ring
  · have h2 : ∀ᵐ ω ∂P, ∀ s, H₂ s ω = G (s, ω) := by
      filter_upwards [h, h'] with ω h1 h2 s using (h2 s).symm.trans (h1 s)
    exact ⟨⟨G, hG, hGb, h2⟩, (hJ _ _ hG hGb h).trans (hJ _ _ hG hGb h2).symm⟩
  · choose G hG hGb hGn using hn
    -- cut the versions off outside the event on which all of them agree with the integrands
    set S : Set Ω := {ω | (∀ s, Hd s ω = D (s, ω)) ∧ ∀ n s, Hn n s ω = G n (s, ω)} with hS
    have hSae : ∀ᵐ ω ∂P, ω ∈ S := hd.and (ae_all_iff.2 hGn)
    have hSc : MeasurableSet[𝓕 ⊥] Sᶜ :=
      Filtration.IsComplete.measurableSet_of_null (ae_iff.1 hSae) ⊥
    have hSm : MeasurableSet[𝓕.predictable] ((univ : Set ℝ≥0) ×ˢ S) :=
      measurableSet_predictable_univ_prod (compl_compl S ▸ hSc.compl)
    have hmem {ω : Ω} (hω : ω ∈ S) (s : ℝ≥0) : (s, ω) ∈ (univ : Set ℝ≥0) ×ˢ S := ⟨mem_univ s, hω⟩
    set G' : ℕ → ℝ≥0 × Ω → ℝ := fun n ↦ ((univ : Set ℝ≥0) ×ˢ S).indicator (G n) with hG'
    set L : ℝ≥0 × Ω → ℝ := ((univ : Set ℝ≥0) ×ˢ S).indicator fun z ↦ Hl z.1 z.2 with hL
    have hGm (n : ℕ) : StronglyMeasurable[𝓕.predictable] (G' n) := (hG n).indicator hSm
    have hle (n : ℕ) (z : ℝ≥0 × Ω) : |G' n z| ≤ |D z| := by
      by_cases hz : z ∈ (univ : Set ℝ≥0) ×ˢ S
      · simp only [hG', indicator_of_mem hz]
        rw [← hz.2.1 z.1, ← hz.2.2 n z.1]
        exact hdom n z.1 z.2
      · simp only [hG', indicator_of_notMem hz, abs_zero]
        exact abs_nonneg _
    have hl (z : ℝ≥0 × Ω) : Tendsto (fun n ↦ G' n z) atTop (𝓝 (L z)) := by
      by_cases hz : z ∈ (univ : Set ℝ≥0) ×ˢ S
      · simp only [hG', hL, indicator_of_mem hz]
        exact (hlim z.1 z.2).congr fun n ↦ hz.2.2 n z.1
      · simp only [hG', hL, indicator_of_notMem hz]
        exact tendsto_const_nhds
    have hLm : StronglyMeasurable[𝓕.predictable] L :=
      stronglyMeasurable_of_tendsto atTop hGm (tendsto_pi_nhds.2 hl)
    have hLb : IsLocallyBounded 𝓕 P L :=
      hDb.of_abs_le fun z ↦ le_of_tendsto' (hl z).abs fun n ↦ hle n z
    have hLl : ∀ᵐ ω ∂P, ∀ s, Hl s ω = L (s, ω) := by
      filter_upwards [hSae] with ω hω s
      rw [hL, indicator_of_mem (hmem hω s)]
    refine ⟨⟨L, hLm, hLb, hLl⟩, ?_⟩
    have ht : TendstoInMeasure P (fun n ↦ I (G' n) t) atTop (I L t) := fun ε hε ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hI.tendsto G' L (fun z ↦ |D z|) hGm hLm (hDb.of_abs_le fun z ↦ (abs_abs _).le) hle hl t ε
          hε) (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
      refine le_trans (show ε ≤ _ from hω) ?_
      rw [eDist_eq_eNorm_sub]
      exact enorm_le_supUpTo (I (G' n) - I L) le_rfl ω
    refine ht.congr (fun n ↦ (hJ _ _ (hGm n) (hDb.of_abs_le (hle n)) ?_).symm)
      (hJ _ _ hLm hLb hLl).symm
    filter_upwards [hSae] with ω hω s
    simp only [hG', indicator_of_mem (hmem hω s), hω.2 n s]

end Complete

/-! ### Continuous semimartingales -/

/-- A continuous semimartingale with a starting value known at time `0` is a semimartingale. -/
theorem IsSemimartingaleDecomposition.isSemimartingale
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F) (h0 : StronglyMeasurable[𝓕 0] (X 0)) :
    IsSemimartingale 𝓕 P X :=
  ⟨h0, M, F, hX.localMartingale, hX.adapted, fun ω ↦ (hX.continuous ω).isCadlag, hX.zero,
    hX.finiteVariation.toIsCadlagFiniteVariation, hX.eq_add⟩

section Continuous

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

/-- **The integral against a continuous semimartingale is an integral operator.** Let `P` be a
probability measure and `𝓕` complete. If `I H` is `∫ H dX` in the sense of
`IsSemimartingaleIntegral` for every locally bounded predictable `H`, then `I` satisfies the
conditions of `IsIntegralOperator`. -/
theorem IsSemimartingaleDecomposition.isIntegralOperator
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F)
    (hI : ∀ H, StronglyMeasurable[𝓕.predictable] H → IsLocallyBounded 𝓕 P H →
      IsSemimartingaleIntegral 𝓕 P X H (I H)) : IsIntegralOperator 𝓕 P X I where
  adapted H hH hb := (hI H hH hb).adapted
  cadlag H hH hb ω := ((hI H hH hb).continuous ω).isCadlag
  simple V := (hI _ V.isStronglyPredictable (isLocallyBounded_simpleProcess V)).ae_eq
    (IsSemimartingaleIntegral.of_simple hX V)
  add_smul a H G hH hHb hG hGb :=
    (hI _ (hH.add (hG.const_smul a)) (hHb.add (hGb.const_mul a))).ae_eq
      ((hI H hH hHb).add_smul (hI G hG hGb))
  tendsto Hn H K hHn hH hK hle hlim := by
    have hle' (z : ℝ≥0 × Ω) : |H z| ≤ K z := le_of_tendsto' (hlim z).abs fun n ↦ hle n z
    have hbn (n : ℕ) : IsLocallyBounded 𝓕 P (Hn n) :=
      hK.of_abs_le fun z ↦ (hle n z).trans (le_abs_self _)
    have hb : IsLocallyBounded 𝓕 P H := hK.of_abs_le fun z ↦ (hle' z).trans (le_abs_self _)
    obtain ⟨ρ, c, hρ, hc⟩ := hK
    exact tendstoUcp_iff_forall_exists_le.2 fun T ε hε ↦
      IsSemimartingaleIntegral.tendsto_measure_sub hX (fun n ↦ hI _ (hHn n) (hbn n)) (hI H hH hb) hρ
        (fun k n ω t h0 ht ↦ (hle k _).trans ((le_abs_self _).trans (hc n ω t h0 ht)))
        (fun n ω t h0 ht ↦ (hle' _).trans ((le_abs_self _).trans (hc n ω t h0 ht)))
        (fun ω t _ ↦ hlim (t, ω)) T hε

/-- For a probability measure and a complete filtration a continuous semimartingale has an integral
operator whose values are the integrals `IsSemimartingaleIntegral`. -/
theorem IsSemimartingaleDecomposition.exists_isIntegralOperator
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F) :
    ∃ I, IsIntegralOperator 𝓕 P X I ∧ ∀ H, StronglyMeasurable[𝓕.predictable] H →
      IsLocallyBounded 𝓕 P H → IsSemimartingaleIntegral 𝓕 P X H (I H) := by
  have h (H : ℝ≥0 × Ω → ℝ) : ∃ Y, StronglyMeasurable[𝓕.predictable] H →
      IsLocallyBounded 𝓕 P H → IsSemimartingaleIntegral 𝓕 P X H Y := by
    by_cases hH : StronglyMeasurable[𝓕.predictable] H ∧ IsLocallyBounded 𝓕 P H
    · obtain ⟨Y, _, _, hY, _⟩ := hX.exists_integral hH.1 hH.2
      exact ⟨Y, fun _ _ ↦ hY⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hH⟩
  choose I hI using h
  exact ⟨I, hX.isIntegralOperator hI, hI⟩

/-- **The two integrals against a continuous semimartingale agree.** Let `P` be a probability
measure, `𝓕` complete, `I` an integral operator for `X`, and `H` predictable and locally bounded. A
process is `∫ H dX` in the sense of `IsSemimartingaleIntegral` if and only if it is adapted,
continuous and indistinguishable from `I H`. -/
theorem IsSemimartingaleDecomposition.isSemimartingaleIntegral_iff
    (hX : IsSemimartingaleDecomposition 𝓕 P X M F) (hI : IsIntegralOperator 𝓕 P X I)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    IsSemimartingaleIntegral 𝓕 P X H Y ↔ StronglyAdapted 𝓕 Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = I H t ω := by
  obtain ⟨J, hJ, hJs⟩ := hX.exists_isIntegralOperator
  have hIJ := hI.ae_eq hJ hH hb
  refine ⟨fun hY ↦ ⟨hY.adapted, hY.continuous, ?_⟩, fun ⟨ha, hc, h⟩ ↦ ⟨ha, hc, ?_⟩⟩
  · filter_upwards [hY.ae_eq (hJs H hH hb), hIJ] with ω h1 h2 t
    rw [h1 t, h2 t]
  · obtain ⟨M', F', A', N', hX', hI', hN', h'⟩ := (hJs H hH hb).parts
    refine ⟨M', F', A', N', hX', hI', hN', ?_⟩
    filter_upwards [h, hIJ, h'] with ω h1 h2 h3 t
    rw [h1 t, h2 t, h3 t]

/-- **The integral against a continuous local martingale** built from its bracket
(`IsLocalMartingaleIntegral`) is the one of every integral operator, for a probability measure and
a complete filtration. -/
theorem IsLocalMartingaleIntegral.ae_eq_of_isIntegralOperator {hH : IsIntegrandFor 𝓕 P M A H}
    (hN : IsLocalMartingaleIntegral hH N) (hI : IsIntegralOperator 𝓕 P M I) :
    ∀ᵐ ω ∂P, ∀ t, N t ω = I H t ω := by
  have h0 : IsFiniteVariationProcess 𝓕 (0 : ℝ≥0 → Ω → ℝ) :=
    { adapted := fun _ ↦ stronglyMeasurable_const
      continuous := fun _ ↦ continuous_const
      zero := fun _ ↦ rfl
      boundedVariation := fun _ ↦ (monotone_const.monotoneOn _).locallyBoundedVariationOn }
  have hX : IsSemimartingaleDecomposition 𝓕 P M M 0 :=
    ⟨hH.localMartingale, hH.adapted, hH.continuous, hH.zero, h0, fun t ω ↦ by simp [hH.zero]⟩
  refine ((hX.isSemimartingaleIntegral_iff hI hH.predictable hH.locallyBounded).1
    ⟨hN.adapted, hN.continuous, M, 0, A, N, hX, hH, hN, ?_⟩).2.2
  filter_upwards [hH.locallyBounded.ae_isPathBounded] with ω hb t
  rw [h0.integral_eq_sub h0.variation.toIsCadlagIncreasing h0.variation.toIsCadlagIncreasing
    (fun _ ↦ (sub_self _).symm) hH.predictable hb, sub_self, add_zero]

end Continuous

end MathFinLib
