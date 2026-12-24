/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.OptionalSection
public import MathFinLib.Probability.Martingales.RobustSnell.RightLimit
import MathFinLib.Probability.Analysis.CountableSpanning
import MathFinLib.Probability.Martingales.EquivMeasure

/-!
# The Snell envelope of an American payoff for a family of laws

Let `ξ` be a payoff that may be exercised at any time up to `T`, and `𝒫` a family of laws that no
single law need dominate. A process `V` is a *Snell envelope* of `ξ` for the family if its value at
each stopping time is, under each law, the essential supremum of what can still be expected
(`IsSnellEnvelope`). One process has to serve all laws. This file shows that `V = max ξ W` does,
where `W` is the right limit of the conditional value (`ConditionalLaws.envelope`). Nothing is
assumed about the paths of `ξ`.

`V` is a strong supermartingale under every law. Among the optional processes it is the smallest one
above `ξ`, and it is the only Snell envelope, up to `T` and up to the null sets of every law. Almost
every path of `V` has one-sided limits, because `ξ` exceeds `W` by `ε` only finitely often.

## The excess of the payoff over the right limit

No theorem on the paths of strong supermartingales is used.

* `ConditionalLaws.ae_lt_debut`. Suppose that with positive probability there are times of excess
  just after the stopping time `σ`. The section theorem gives stopping times that decrease to `σ`
  and at which `ξ` exceeds `W` by `ε`. The expectation of `W` falls by a fixed amount between `σ`
  and each of them. But `W` is right-continuous and has a uniformly integrable lower bound, so by
  Fatou's lemma nothing is lost in the limit.
* `ConditionalLaws.ae_finite_lt`. So the first time of excess is attained, and so is the next one
  after any stopping time. This gives an increasing list of stopping times. From one to the next
  the expectation of `V` falls by `ε` times the probability that the list has not ended, and it
  stays above the expectation of `ξ T`. So almost surely the list ends.

## Main definitions

* `IsStrongSupermartingale`: a supermartingale at stopping times, without regular paths.
* `IsEssSup`: the essential supremum of a set of random variables.
* `IsSnellEnvelope`: the Snell envelope of a payoff for a family of laws.
* `ConditionalLaws.envelope`: the process `V = max ξ W`.

## Main results

* `exists_isEssSup`: a family of random variables known in a σ-algebra and below one random variable
  has an essential supremum known in this σ-algebra.
* `ConditionalLaws.isSnellEnvelope_envelope`, `ConditionalLaws.isSnellEnvelope_iff`: `V` is a Snell
  envelope, and an optional process is one if and only if it is equal to `V` up to `T`, almost
  surely under every law.
* `ConditionalLaws.isStrongSupermartingale_envelope`: `V` is a strong supermartingale under every
  law.
* `ConditionalLaws.ae_envelope_le`: `V` is the smallest optional strong supermartingale above `ξ`.
* `ConditionalLaws.ae_tendsto_envelope`: the one-sided limits of `V`.
* `ConditionalLaws.ae_envelope_eq_rightValue`: if the paths of `ξ` are right-continuous, then `V` is
  equal to `W`, and so it is càdlàg up to null sets.
* `ConditionalLaws.isLUB_integral_envelope`: the supremum over the laws of the expectations of `V_0`
  is the value of the stopping problem.

## References

* [M. Rodrigues, *arXiv:2506.14553*][Rodrigues2025], Theorem 2.3 (right-continuous payoffs with
  left limits)
* [Z. Liu, *Robust hedging of American options with irregular payoffs*][Liu2026IrregularAmerican],
  Theorem 1.1 (irregular payoffs, on the space of càdlàg paths)
* [M. Grigorova, P. Imkeller, Y. Ouknine and M.-C. Quenez, *Optimal stopping with f-expectations:
  the irregular case*][GrigorovaImkellerOuknineQuenez2016], Lemma 3.1 (one law: the envelope exists
  for irregular payoffs, and `V_τ = max ξ_τ V_{τ+}`)
* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*][DellacherieMeyer1982],
  Appendix I (strong supermartingales under one law)

## Tags

American option, Snell envelope, optimal stopping, nondominated model, strong supermartingale,
essential supremum, MSC 60G40, MSC 60G07, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory.Filtration

namespace MathFinLib

/-! ### Strong supermartingales, essential suprema and Snell envelopes -/

section Definitions

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- `U` is a *strong supermartingale* on `[0, T]` under `P`: `U_τ` is integrable and
`E[U_τ | 𝓗_σ] ≤ U_σ` almost surely, for all stopping times `σ ≤ τ ≤ T`. No path of `U` need be
regular. -/
def IsStrongSupermartingale (𝓗 : Filtration ℝ≥0 m) (T : ℝ≥0) (U : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    Prop :=
  ∀ τ ∈ stoppingTimes 𝓗 0 T, Integrable (fun ω ↦ U (τ ω) ω) P ∧
    ∀ σ, ∀ hσ : σ ∈ stoppingTimes 𝓗 0 T, σ ≤ τ →
      P[fun ω ↦ U (τ ω) ω | hσ.1.measurableSpace] ≤ᵐ[P] fun ω ↦ U (σ ω) ω

/-- `Z` is the *essential supremum* under `P` of a set `S` of random variables: it is almost surely
above each of them, and almost surely below every other random variable with this property. -/
structure IsEssSup (P : Measure Ω) (S : Set (Ω → ℝ)) (Z : Ω → ℝ) : Prop where
  aemeasurable : AEMeasurable Z P
  le : ∀ X ∈ S, X ≤ᵐ[P] Z
  least : ∀ Z' : Ω → ℝ, AEMeasurable Z' P → (∀ X ∈ S, X ≤ᵐ[P] Z') → Z ≤ᵐ[P] Z'

theorem IsEssSup.congr {P : Measure Ω} {S : Set (Ω → ℝ)} {Z Z' : Ω → ℝ}
    (h : IsEssSup P S Z) (h' : Z =ᵐ[P] Z') : IsEssSup P S Z' where
  aemeasurable := h.aemeasurable.congr h'
  le X hX := (h.le X hX).trans h'.le
  least Y hY hle := h'.symm.le.trans (h.least Y hY hle)

/-- A process that is almost surely equal to a strong supermartingale up to `T` is one. -/
theorem IsStrongSupermartingale.congr {𝓗 : Filtration ℝ≥0 m} {T : ℝ≥0} {U U' : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (h : IsStrongSupermartingale 𝓗 T U P)
    (h' : ∀ᵐ ω ∂P, ∀ t ≤ T, U t ω = U' t ω) : IsStrongSupermartingale 𝓗 T U' P := by
  have key {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓗 0 T) :
      (fun ω ↦ U (τ ω) ω) =ᵐ[P] fun ω ↦ U' (τ ω) ω := h'.mono fun ω hω ↦ hω _ (hτ.2 ω).2
  exact fun τ hτ ↦ ⟨(h τ hτ).1.congr (key hτ), fun σ hσ hle ↦
    (condExp_congr_ae (key hτ)).symm.le.trans (((h τ hτ).2 σ hσ hle).trans (key hσ).le)⟩

theorem IsEssSup.ae_eq {P : Measure Ω} {S : Set (Ω → ℝ)} {Z Z' : Ω → ℝ}
    (h : IsEssSup P S Z) (h' : IsEssSup P S Z') : Z =ᵐ[P] Z' :=
  (h.least Z' h'.aemeasurable h'.le).antisymm (h'.least Z h.aemeasurable h.le)

/-- **Existence of the essential supremum.** Random variables measurable for a σ-algebra `m'` and
almost surely below one random variable have an essential supremum which is measurable for `m'`. It
is the supremum of countably many of them. -/
theorem exists_isEssSup {Ω : Type*} {m' m : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {J : Type*} [Nonempty J] (hm : m' ≤ m) (f : J → Ω → ℝ)
    (hf : ∀ j, StronglyMeasurable[m'] (f j)) {g : Ω → ℝ} (hg : ∀ j, f j ≤ᵐ[P] g) :
    ∃ Z, StronglyMeasurable[m'] Z ∧ IsEssSup P (range f) Z := by
  have hfm (j : J) : Measurable (f j) := ((hf j).mono hm).measurable
  -- countably many of the regions below the graphs cover all others
  obtain ⟨D, hD, h1⟩ := exists_countable_ae_cover (P.prod volume)
    (fun (j : J) ↦ {z : Ω × ℝ | z.2 ≤ f j z.1})
    fun j ↦ measurableSet_le measurable_snd ((hfm j).comp measurable_fst)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  set C := insert j₀ D
  have : Countable C := (hD.insert j₀).to_subtype
  have : Nonempty C := ⟨⟨j₀, mem_insert _ _⟩⟩
  have hbdd : ∀ᵐ ω ∂P, BddAbove (range fun j : C ↦ f j ω) := by
    filter_upwards [ae_all_iff.2 fun j : C ↦ hg j] with ω h
    exact ⟨g ω, forall_mem_range.2 h⟩
  refine ⟨fun ω ↦ ⨆ j : C, f j ω,
    (Measurable.iSup fun j : C ↦ (hf j).measurable).stronglyMeasurable,
    (Measurable.iSup fun j : C ↦ hfm j).aemeasurable, ?_, fun Z _ hZ ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩
    filter_upwards [Measure.ae_ae_of_ae_prod (h1 j), hbdd] with ω h2 h3
    refine le_of_forall_lt fun y hy ↦ ?_
    have h4 : ∃ᵐ x, x ∈ Ioo y (f j ω) := frequently_ae_iff.2 (by
      change volume (Ioo y (f j ω)) ≠ 0
      simpa using hy)
    obtain ⟨x, ⟨hyx, hxf⟩, hx⟩ := (h4.and_eventually h2).exists
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hx hxf.le)
    exact hyx.trans_le ((show x ≤ f c ω from hxc).trans
      (le_ciSup h3 (⟨c, mem_insert_of_mem _ hc⟩ : C)))
  · filter_upwards [ae_all_iff.2 fun j : C ↦ hZ _ (mem_range_self (j : J))] with ω h
    exact ciSup_le h

/-- The essential supremum depends on the random variables only up to null sets. The two laws may
live on different σ-algebras, as long as they have the same null sets and the same almost everywhere
measurable functions. -/
theorem isEssSup_iff_of_ae_eq {m' : MeasurableSpace Ω} {P : Measure[m] Ω} {P' : Measure[m'] Ω}
    (hae : ∀ p : Ω → Prop, (∀ᵐ ω ∂P', p ω) ↔ ∀ᵐ ω ∂P, p ω)
    (hm : ∀ f : Ω → ℝ, AEMeasurable f P' ↔ AEMeasurable f P) {S S' : Set (Ω → ℝ)}
    (h : ∀ X ∈ S, ∃ X' ∈ S', X' =ᵐ[P] X) (h' : ∀ X' ∈ S', ∃ X ∈ S, X' =ᵐ[P] X) {Z : Ω → ℝ} :
    IsEssSup P' S' Z ↔ IsEssSup P S Z := by
  have key (Y : Ω → ℝ) : (∀ X' ∈ S', X' ≤ᵐ[P'] Y) ↔ ∀ X ∈ S, X ≤ᵐ[P] Y := by
    constructor
    · intro hY X hX
      obtain ⟨X', hX', he⟩ := h X hX
      exact he.symm.le.trans ((hae _).1 (hY X' hX'))
    · intro hY X' hX'
      obtain ⟨X, hX, he⟩ := h' X' hX'
      exact (hae _).2 (he.le.trans (hY X hX))
  constructor
  · intro hZ
    exact ⟨(hm Z).1 hZ.aemeasurable, (key Z).1 hZ.le,
      fun Y hY hle ↦ (hae _).1 (hZ.least Y ((hm Y).2 hY) ((key Y).2 hle))⟩
  · intro hZ
    exact ⟨(hm Z).2 hZ.aemeasurable, (key Z).2 hZ.le,
      fun Y hY hle ↦ (hae _).2 (hZ.least Y ((hm Y).1 hY) ((key Y).1 hle))⟩

/-- `V` is a *Snell envelope* of the payoff `ξ` for the family `𝒬` of laws: under each law, and at
each stopping time `τ`, the value `V_τ` is the essential supremum of the rewards that can still be
expected, over the stopping times after `τ` and the laws of the family that agree until `τ`. For a
family with one law this is the property that characterises the Snell envelope of `ξ`. -/
def IsSnellEnvelope (𝓗 : Filtration ℝ≥0 m) (𝒬 : Set (Measure Ω)) (T : ℝ≥0) (ξ V : ℝ≥0 → Ω → ℝ) :
    Prop :=
  ∀ P ∈ 𝒬, ∀ τ, ∀ hτ : τ ∈ stoppingTimes 𝓗 0 T,
    IsEssSup P (conditionalRewards 𝓗 𝒬 T ξ P hτ) fun ω ↦ V (τ ω) ω

end Definitions

/-! ### The one-sided limits of a maximum -/

/-- If `x` exceeds the càdlàg function `w` by more than `ε` only finitely often before `T`, for
each `ε`, then `max x w` has the one-sided limits of `w`. -/
theorem tendsto_max_of_finite {x w : ℝ≥0 → ℝ} (hw : IsCadlag w) {T : ℝ≥0}
    (h : ∀ ε > 0, {t | t < T ∧ w t + ε < x t}.Finite) {t : ℝ≥0} (ht : t ≤ T) :
    (∃ l, Tendsto (fun s ↦ max (x s) (w s)) (𝓝[<] t) (𝓝 l)) ∧
      (t < T → Tendsto (fun s ↦ max (x s) (w s)) (𝓝[>] t) (𝓝 (w t))) := by
  have key {L : Filter ℝ≥0} {l : ℝ} (hl : Tendsto w L (𝓝 l)) (hL : L ≤ 𝓝[≠] t)
      (hT : ∀ᶠ s in L, s < T) : Tendsto (fun s ↦ max (x s) (w s)) L (𝓝 l) := by
    have h0 : Tendsto (fun s ↦ max (x s) (w s) - w s) L (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      have hF : ∀ᶠ s in L, s ∉ {s | s < T ∧ w s + ε / 2 < x s} := by
        refine hL ?_
        have hF := (h (ε / 2) (by positivity)).sdiff (t := {t})
        filter_upwards [nhdsWithin_le_nhds (hF.isClosed.isOpen_compl.mem_nhds (by simp)),
          self_mem_nhdsWithin] with s hs hst hs'
        exact hs ⟨hs', hst⟩
      filter_upwards [hF, hT] with s hs hsT
      have : x s ≤ w s + ε / 2 := not_lt.1 fun h ↦ hs ⟨hsT, h⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.2 (le_max_right _ _))]
      rcases le_total (x s) (w s) with h | h
      · simpa [max_eq_right h] using hε
      · rw [max_eq_left h]
        linarith
    simpa using h0.add hl
  refine ⟨?_, fun htT ↦ ?_⟩
  · obtain ⟨l, hl⟩ := hw.tendsto_nhdsLT t
    exact ⟨l, key hl (nhdsWithin_mono t fun s (hs : s < t) ↦ hs.ne)
      (by filter_upwards [self_mem_nhdsWithin] with s hs using lt_of_lt_of_le hs ht)⟩
  · refine key (hw.isRightContinuous t).tendsto
      (nhdsWithin_mono t fun s (hs : t < s) ↦ hs.ne')
      (nhdsWithin_le_nhds (Iio_mem_nhds htT))

/-! ### Fatou's lemma with a uniformly integrable lower bound -/

section Integral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

/-- **Fatou's lemma with a uniformly integrable lower bound.** If `X n` converges to `X₀` and lies
above `Z n`, and the `Z n` are uniformly integrable, then `min (X n) X₀` converges in mean. So the
limes inferior of the integrals of `X n` is at least the integral of `X₀`. -/
theorem tendsto_setIntegral_min_of_unifIntegrable {X Z : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ n, Integrable (X n) P) (hX₀ : Integrable X₀ P) (hZ : UnifIntegrable Z 1 P)
    (hle : ∀ n, Z n ≤ᵐ[P] X n) (h : ∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (X₀ ω))) (S : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in S, min (X n ω) (X₀ ω) ∂P) atTop (𝓝 (∫ ω in S, X₀ ω ∂P)) := by
  have hi (n : ℕ) : Integrable (fun ω ↦ min (X n ω) (X₀ ω)) P := (hX n).inf hX₀
  have hX₀' := memLp_one_iff_integrable.2 hX₀
  have hc : UnifIntegrable (fun _ : ℕ ↦ X₀) 1 P :=
    unifIntegrable_const le_rfl ENNReal.one_ne_top hX₀'
  -- `0 ≤ X₀ - min (X n) X₀ ≤ |X₀ - Z n|`
  have hd : UnifIntegrable (fun n ω ↦ X₀ ω - min (X n ω) (X₀ ω)) 1 P := by
    refine (hc.sub hZ).ae_mono (fun n ↦ (hX₀.sub (hi n)).aestronglyMeasurable) fun n ↦ ?_
    filter_upwards [hle n] with ω hω
    rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (sub_nonneg.2 (min_le_right _ _))]
    rcases le_total (X n ω) (X₀ ω) with h' | h'
    · rw [min_eq_left h']
      exact (sub_le_sub_left hω _).trans (Real.le_norm_self _)
    · rw [min_eq_right h', sub_self]
      exact norm_nonneg _
  have hui : UnifIntegrable (fun n ω ↦ min (X n ω) (X₀ ω)) 1 P := by
    refine (hc.sub hd).ae_eq fun n ↦ .of_forall fun ω ↦ ?_
    simp
  refine tendsto_setIntegral_of_L1' X₀ (.of_forall hi)
    (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ (hi n).aestronglyMeasurable) hX₀' hui ?_) S
  filter_upwards [h] with ω hω
  simpa using hω.min (tendsto_const_nhds (x := X₀ ω))

end Integral

/-! ### The envelope -/

namespace ConditionalLaws

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} [StandardBorelSpace Ω]
  (M : ConditionalLaws 𝓕) (h𝓕 : ∀ t, @MeasurableSpace.CountablyGenerated Ω (𝓕 t)) {T : ℝ≥0}
  {ξ : ℝ≥0 → Ω → ℝ} (hξ : M.IsReward T ξ) {P : Measure Ω} (hP : P ∈ M.laws)

variable (T ξ) in
/-- The aggregated envelope: the payoff or the right limit of the conditional value, whichever is
larger. -/
noncomputable def envelope (t : ℝ≥0) (ω : Ω) : ℝ := max (ξ t ω) (M.rightValue T ξ t ω)

include h𝓕 hξ

/-- The envelope is optional for the completed filtration. -/
theorem isOptionalProcess_envelope : IsOptionalProcess M.completedFiltration₊ (M.envelope T ξ) :=
  Measurable.max (hξ.isOptional.mono M.rightCont_le_completedFiltration)
    (isOptionalProcess_of_isCadlag (M.adapted_rightValue h𝓕 hξ) M.isCadlag_rightValue)

include hP

/-- The envelope at a stopping time is integrable. -/
theorem integrable_envelope_comp {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) :
    Integrable (fun ω ↦ M.envelope T ξ (τ ω) ω) P :=
  (hξ.integrable P hP τ hτ).sup (M.integrable_rightValue_comp h𝓕 hξ hP hτ)

/-- The envelope at a stopping time has a version that is known at that time. -/
theorem aestronglyMeasurable_envelope_comp {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) :
    AEStronglyMeasurable[hτ.1.measurableSpace] (fun ω ↦ M.envelope T ξ (τ ω) ω) P := by
  have hW := M.aestronglyMeasurable_rightValue_comp h𝓕 hξ hP hτ
  refine ⟨fun ω ↦ max (ξ (τ ω) ω) (hW.mk _ ω),
    (continuous_fst.max continuous_snd).comp_stronglyMeasurable
      ((hξ.isOptional.measurable_comp hτ).stronglyMeasurable.prodMk hW.stronglyMeasurable_mk), ?_⟩
  filter_upwards [hW.ae_eq_mk] with ω h
  rw [envelope, ← h]

/-- There is an event before `τ` on which the envelope is `ξ`, and off which it is `W`. -/
theorem exists_setIntegral_envelope_eq {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) :
    ∃ A, MeasurableSet[hτ.1.measurableSpace] A ∧ ∀ S, MeasurableSet S →
      ∫ ω in S, M.envelope T ξ (τ ω) ω ∂P =
        ∫ ω in S ∩ A, ξ (τ ω) ω ∂P + ∫ ω in S \ A, M.rightValue T ξ (τ ω) ω ∂P := by
  have hW := M.aestronglyMeasurable_rightValue_comp h𝓕 hξ hP hτ
  let A : Set Ω := {ω | hW.mk _ ω ≤ ξ (τ ω) ω}
  have hA : MeasurableSet[hτ.1.measurableSpace] A :=
    @measurableSet_le _ _ _ _ _ hτ.1.measurableSpace _ _ _ _ _ hW.stronglyMeasurable_mk.measurable
      (hξ.isOptional.measurable_comp hτ)
  have hA' : MeasurableSet A := hτ.1.measurableSpace_le _ hA
  refine ⟨A, hA, fun S hS ↦ ?_⟩
  rw [← integral_inter_add_sdiff hA' (M.integrable_envelope_comp h𝓕 hξ hP hτ).integrableOn]
  congr 1
  · refine setIntegral_congr_ae (hS.inter hA') ?_
    filter_upwards [hW.ae_eq_mk] with ω h hω
    exact max_eq_left (h.le.trans hω.2)
  · refine setIntegral_congr_ae (hS.diff hA') ?_
    filter_upwards [hW.ae_eq_mk] with ω h hω
    exact max_eq_right ((not_le.1 hω.2).le.trans h.ge)

/-- Before `τ` the envelope at `τ` is worth at most `W`. -/
theorem setIntegral_envelope_le_rightValue {σ τ : Ω → ℝ≥0} (hσ : σ ∈ stoppingTimes 𝓕₊ 0 T)
    (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) {E : Set Ω} (hE : MeasurableSet[hσ.1.measurableSpace] E) :
    ∫ ω in E ∩ {ω | σ ω < τ ω}, M.envelope T ξ (τ ω) ω ∂P ≤
      ∫ ω in E ∩ {ω | σ ω < τ ω}, M.rightValue T ξ (σ ω) ω ∂P := by
  obtain ⟨A, hA, h⟩ := M.exists_setIntegral_envelope_eq h𝓕 hξ hP hτ
  rw [h _ ((hσ.1.measurableSpace_le _ hE).inter (measurableSet_lt
    (measurable_of_isStoppingTime hσ.1) (measurable_of_isStoppingTime hτ.1)))]
  exact M.setIntegral_le_setIntegral_rightValue h𝓕 hξ hP hσ hτ hA hE

omit hP in
/-- The set of the times before `T` at which `ξ` exceeds `W` by `ε` is optional. -/
theorem measurableSet_optional_excess (ε : ℝ) :
    MeasurableSet[optionalSigmaAlgebra M.completedFiltration₊]
      {p : ℝ≥0 × Ω | p.1 < T ∧ M.rightValue T ξ p.1 p.2 + ε < ξ p.1 p.2} := by
  have h1 : MeasurableSet[optionalSigmaAlgebra M.completedFiltration₊] {p : ℝ≥0 × Ω | p.1 < T} := by
    have := (measurableSet_optional_Ici (isStoppingTime_const M.completedFiltration₊ T)).compl
    convert this using 1
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, WithTop.coe_le_coe, not_le]
  have h2 : MeasurableSet[optionalSigmaAlgebra M.completedFiltration₊]
      {p : ℝ≥0 × Ω | M.rightValue T ξ p.1 p.2 + ε < ξ p.1 p.2} :=
    @measurableSet_lt _ _ _ _ _ (optionalSigmaAlgebra M.completedFiltration₊) _ _ _ _ _
      (Measurable.add_const (isOptionalProcess_of_isCadlag (M.adapted_rightValue h𝓕 hξ)
        M.isCadlag_rightValue) ε)
      (hξ.isOptional.mono M.rightCont_le_completedFiltration)
  exact h1.inter h2

/-- No stopping time is a limit from the right of times at which `ξ` exceeds `W` by `ε`. -/
theorem ae_lt_debut {ε : ℝ} (hε : 0 < ε) {σ : Ω → ℝ≥0} (hσ : σ ∈ stoppingTimes 𝓕₊ 0 T) :
    ∀ᵐ ω ∂P, σ ω < T → (σ ω : WithTop ℝ≥0) < debut
      {p : ℝ≥0 × Ω | σ p.2 < p.1 ∧ p.1 < T ∧ M.rightValue T ξ p.1 p.2 + ε < ξ p.1 p.2} 0 ω := by
  have := M.isProbabilityMeasure hP
  let c (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hc (n : ℕ) : 0 < c n := by positivity
  have hc0 : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the excess in the interval `(σ, σ + c n)`
  let E (n : ℕ) : Set (ℝ≥0 × Ω) := {p | p.1 < σ p.2 + c n ∧ σ p.2 < p.1 ∧ p.1 < T ∧
    M.rightValue T ξ p.1 p.2 + ε < ξ p.1 p.2}
  have hE (n : ℕ) : MeasurableSet[optionalSigmaAlgebra M.completedFiltration₊] (E n) := by
    have h1 := (measurableSet_optional_Ici (M.isStoppingTime_completedFiltration
      (isStoppingTime_add_const hσ.1 (c n)))).compl
    have h2 := measurableSet_optional_Ioi (M.isStoppingTime_completedFiltration hσ.1)
    convert h1.inter (h2.inter (M.measurableSet_optional_excess h𝓕 hξ ε)) using 1
    ext p
    simp only [E, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, WithTop.coe_le_coe, not_le,
      WithTop.coe_lt_coe]
  -- the section theorem gives a stopping time in it
  choose τ hτ hτE hτP using fun n ↦ exists_isStoppingTime_rightCont_section
    (M.completedFiltration_le_of_mem hP) (hE n) (δ := (c n : ℝ≥0∞)) (by simpa using (hc n).ne')
  let θ (n : ℕ) (ω : Ω) : ℝ≥0 := max (σ ω) (min (cutoff T (τ n) ω) (σ ω + c n))
  have hθ (n : ℕ) : θ n ∈ stoppingTimes 𝓕₊ 0 T :=
    max_min_mem_stoppingTimes hσ (cutoff_mem_stoppingTimes (hτ n)) (isStoppingTime_add_const hσ.1 _)
  let G (n : ℕ) : Set Ω := {ω | τ n ω ≠ ⊤}
  have hG (n : ℕ) : MeasurableSet (G n) := (hτ n).measurableSet_eq_top.compl
  let S : Set Ω := {ω | σ ω < T}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_of_isStoppingTime hσ.1) measurable_const
  -- on `G n` the excess at `θ n` is more than `ε`
  have hθG (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ G n →
      ω ∈ S ∧ M.rightValue T ξ (θ n ω) ω + ε < ξ (θ n ω) ω := by
    filter_upwards [hτE n] with ω h hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    obtain ⟨h1, h2, h3, h4⟩ := h t ht.symm
    have : θ n ω = t := by
      simp only [θ, cutoff, ← ht, WithTop.untopD_coe]
      rw [min_eq_left h3.le, min_eq_left h1.le, max_eq_right h2.le]
    rw [this]
    exact ⟨h2.trans h3, h4⟩
  have hSθ (n : ℕ) : (univ ∩ {ω | σ ω < θ n ω} : Set Ω) =ᵐ[P] S := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hτE n] with ω h
    simp only [mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, S]
    refine ⟨fun h' ↦ h'.trans_le ((hθ n).2 ω).2, fun hω ↦ lt_max_of_lt_right (lt_min ?_ ?_)⟩
    · rw [cutoff]
      rcases eq_or_ne (τ n ω) ⊤ with h' | h'
      · simpa [h'] using hω
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h'
        rw [← ht, WithTop.untopD_coe]
        exact lt_min (h t ht.symm).2.1 hω
    · exact lt_add_of_pos_right _ (hc n)
  -- Fatou's lemma: in the limit `W` loses nothing between `σ` and `θ n`
  have hlim : Tendsto (fun n ↦ ∫ ω in S, min (M.rightValue T ξ (θ n ω) ω)
      (M.rightValue T ξ (σ ω) ω) ∂P) atTop (𝓝 (∫ ω in S, M.rightValue T ξ (σ ω) ω ∂P)) := by
    refine tendsto_setIntegral_min_of_unifIntegrable
      (fun n ↦ M.integrable_rightValue_comp h𝓕 hξ hP (hθ n))
      (M.integrable_rightValue_comp h𝓕 hξ hP hσ)
      ((hξ.integrable P hP _ (const_mem_stoppingTimes 𝓕₊ zero_le le_rfl)).uniformIntegrable_condExp
        fun n ↦ (hθ n).1.measurableSpace_le).unifIntegrable
      (fun n ↦ M.condExp_le_rightValue h𝓕 hξ hP (hθ n)) (.of_forall fun ω ↦ ?_) S
    have h1 : Tendsto (θ · ω) atTop (𝓝[≥] σ ω) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (h := fun n ↦ σ ω + c n) ?_ (fun n ↦ le_max_left _ _)
        fun n ↦ max_le le_self_add (min_le_right _ _), .of_forall fun n ↦ le_max_left _ _⟩
      simpa using hc0.const_add (σ ω)
    exact (continuousWithinAt_Ioi_iff_Ici.1
      ((M.isCadlag_rightValue ω).isRightContinuous (σ ω))).tendsto.comp h1
  -- but it loses `ε` on `G n`
  have hloss (n : ℕ) : ε * P.real (G n) + ∫ ω in S, min (M.rightValue T ξ (θ n ω) ω)
      (M.rightValue T ξ (σ ω) ω) ∂P ≤ ∫ ω in S, M.rightValue T ξ (σ ω) ω ∂P := by
    have hV := M.integrable_envelope_comp h𝓕 hξ hP (hθ n)
    have hW := M.integrable_rightValue_comp h𝓕 hξ hP (hθ n)
    have hW₀ := M.integrable_rightValue_comp h𝓕 hξ hP hσ
    have hm : Integrable (fun ω ↦ min (M.rightValue T ξ (θ n ω) ω) (M.rightValue T ξ (σ ω) ω)) P :=
      hW.inf hW₀
    have hi : Integrable ((G n).indicator fun _ ↦ ε) P := (integrable_const ε).indicator (hG n)
    calc ε * P.real (G n) + ∫ ω in S, min (M.rightValue T ξ (θ n ω) ω)
          (M.rightValue T ξ (σ ω) ω) ∂P
        = ∫ ω in S, ((G n).indicator (fun _ ↦ ε) ω + min (M.rightValue T ξ (θ n ω) ω)
          (M.rightValue T ξ (σ ω) ω)) ∂P := by
          rw [integral_add hi.integrableOn hm.integrableOn]
          congr 1
          rw [setIntegral_indicator (hG n), setIntegral_const, smul_eq_mul, mul_comm]
          congr 1
          refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
          filter_upwards [hθG n] with ω h
          exact ⟨fun hω ↦ ⟨(h hω).1, hω⟩, fun hω ↦ hω.2⟩
      _ ≤ ∫ ω in S, M.envelope T ξ (θ n ω) ω ∂P := by
          refine setIntegral_mono_ae (hi.add hm).integrableOn hV.integrableOn ?_
          filter_upwards [hθG n] with ω h
          have h1 := min_le_left (M.rightValue T ξ (θ n ω) ω) (M.rightValue T ξ (σ ω) ω)
          by_cases hω : ω ∈ G n
          · rw [indicator_of_mem hω]
            exact le_max_of_le_left (by linarith [(h hω).2])
          · rw [indicator_of_notMem hω, zero_add]
            exact h1.trans (le_max_right _ _)
      _ = ∫ ω in univ ∩ {ω | σ ω < θ n ω}, M.envelope T ξ (θ n ω) ω ∂P :=
          (setIntegral_congr_set (hSθ n)).symm
      _ ≤ ∫ ω in univ ∩ {ω | σ ω < θ n ω}, M.rightValue T ξ (σ ω) ω ∂P :=
          M.setIntegral_envelope_le_rightValue h𝓕 hξ hP hσ (hθ n)
            (@MeasurableSet.univ _ hσ.1.measurableSpace)
      _ = ∫ ω in S, M.rightValue T ξ (σ ω) ω ∂P := setIntegral_congr_set (hSθ n)
  have hG0 : Tendsto (fun n ↦ P (G n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ P.real (G n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ measureReal_nonneg) (g := fun n ↦
        ε⁻¹ * (∫ ω in S, M.rightValue T ξ (σ ω) ω ∂P - ∫ ω in S, min (M.rightValue T ξ (θ n ω) ω)
          (M.rightValue T ξ (σ ω) ω) ∂P)) (fun n ↦ ?_) ?_
      · rw [← div_eq_inv_mul, le_div_iff₀ hε]
        linarith [hloss n]
      · simpa using (hlim.const_sub (∫ ω in S, M.rightValue T ξ (σ ω) ω ∂P)).const_mul ε⁻¹
    exact (ENNReal.tendsto_toReal_zero_iff fun n ↦ measure_ne_top _ _).1 h1
  -- the exceptional event is in the projection of every `E n`
  refine ae_iff.2 (le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n ↦ P (G n) + c n) ?_
    fun n ↦ ?_) zero_le)
  · simpa using hG0.add (ENNReal.tendsto_coe.2 hc0)
  · refine (measure_mono fun ω hω ↦ ?_).trans (hτP n)
    simp only [mem_ofPred_eq, Classical.not_imp, not_lt] at hω
    have h1 : (σ ω : WithTop ℝ≥0) < ((σ ω + c n : ℝ≥0) : WithTop ℝ≥0) :=
      WithTop.coe_lt_coe.2 (lt_add_of_pos_right _ (hc n))
    obtain ⟨t, ht, htE⟩ := debut_lt_iff.1 (hω.2.trans_lt h1)
    exact ⟨(t, ω), ⟨ht.2, htE⟩, rfl⟩

/-- So the first time in a set of times of excess is attained. -/
theorem exists_first {ε : ℝ} (hε : 0 < ε) {E : Set (ℝ≥0 × Ω)}
    (hE : MeasurableSet[optionalSigmaAlgebra M.completedFiltration₊] E)
    (hE' : ∀ p ∈ E, p.1 < T ∧ M.rightValue T ξ p.1 p.2 + ε < ξ p.1 p.2) :
    ∃ ρ ∈ stoppingTimes 𝓕₊ 0 T, ∀ᵐ ω ∂P, (ρ ω < T → (ρ ω, ω) ∈ E) ∧
      ∀ t, (t, ω) ∈ E → ρ ω ≤ t := by
  have := M.isProbabilityMeasure hP
  obtain ⟨τ, hτ, hτE⟩ := exists_isStoppingTime_rightCont_debut
    (M.completedFiltration_le_of_mem hP) hE
  have hρ := cutoff_mem_stoppingTimes (T := T) hτ
  refine ⟨cutoff T τ, hρ, ?_⟩
  filter_upwards [hτE, M.ae_lt_debut h𝓕 hξ hP hε hρ] with ω h h6
  have hle (t : ℝ≥0) (ht : (t, ω) ∈ E) : cutoff T τ ω ≤ t := by
    rw [← WithTop.coe_le_coe, coe_cutoff, h]
    exact (min_le_left _ _).trans (debut_le_of_mem zero_le ht)
  refine ⟨fun hT ↦ ?_, hle⟩
  -- otherwise there are times of excess just after `ρ`
  by_contra hnot
  obtain ⟨s, hs, hs'⟩ := WithTop.lt_iff_exists_coe_btwn.1 (h6 hT)
  have h1 : (cutoff T τ ω : WithTop ℝ≥0) = debut E 0 ω := by
    have h2 := WithTop.coe_lt_coe.2 hT
    rw [coe_cutoff] at h2 ⊢
    rw [← h]
    exact min_eq_left (le_of_not_ge fun h3 ↦ h2.ne (min_eq_right h3))
  obtain ⟨t, ht, htE⟩ := debut_lt_iff.1 (h1.symm.trans_lt hs)
  have h3 : cutoff T τ ω < t := (hle t htE).lt_of_ne fun h4 ↦ hnot (h4 ▸ htE)
  exact (hs'.le.trans (debut_le_of_mem zero_le ⟨h3, hE' _ htE⟩)).not_gt (WithTop.coe_lt_coe.2 ht.2)

/-- From one time of excess to the next the expected envelope falls by `ε` times the
probability that the first of the two times comes before `T`. -/
theorem integral_envelope_add_le {ε : ℝ} {σ ρ : Ω → ℝ≥0} (hσ : σ ∈ stoppingTimes 𝓕₊ 0 T)
    (hρ : ρ ∈ stoppingTimes 𝓕₊ 0 T)
    (h : ∀ᵐ ω ∂P, σ ω < T → σ ω < ρ ω ∧ M.rightValue T ξ (σ ω) ω + ε < ξ (σ ω) ω)
    (h' : ∀ᵐ ω ∂P, σ ω = T → ρ ω = T) :
    ∫ ω, M.envelope T ξ (ρ ω) ω ∂P + ε * P.real {ω | σ ω < T} ≤
      ∫ ω, M.envelope T ξ (σ ω) ω ∂P := by
  have := M.isProbabilityMeasure hP
  set S : Set Ω := {ω | σ ω < T} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_of_isStoppingTime hσ.1) measurable_const
  have hVσ := M.integrable_envelope_comp h𝓕 hξ hP hσ
  have hVρ := M.integrable_envelope_comp h𝓕 hξ hP hρ
  have hW := M.integrable_rightValue_comp h𝓕 hξ hP hσ
  have hSρ : (univ ∩ {ω | σ ω < ρ ω} : Set Ω) =ᵐ[P] S := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [h] with ω h
    exact ⟨fun h1 ↦ h1.2.trans_le (hρ.2 ω).2, fun h1 ↦ ⟨mem_univ _, (h h1).1⟩⟩
  have h1 : ∫ ω in S, M.envelope T ξ (ρ ω) ω ∂P ≤ ∫ ω in S, M.rightValue T ξ (σ ω) ω ∂P := by
    rw [← setIntegral_congr_set hSρ, ← setIntegral_congr_set hSρ]
    exact M.setIntegral_envelope_le_rightValue h𝓕 hξ hP hσ hρ
      (@MeasurableSet.univ _ hσ.1.measurableSpace)
  have h2 : ∫ ω in S, M.rightValue T ξ (σ ω) ω ∂P + ε * P.real S ≤
      ∫ ω in S, M.envelope T ξ (σ ω) ω ∂P := by
    calc ∫ ω in S, M.rightValue T ξ (σ ω) ω ∂P + ε * P.real S
        = ∫ ω in S, (M.rightValue T ξ (σ ω) ω + ε) ∂P := by
          rw [integral_add hW.integrableOn (integrable_const ε).integrableOn, setIntegral_const,
            smul_eq_mul, mul_comm ε]
      _ ≤ ∫ ω in S, M.envelope T ξ (σ ω) ω ∂P := by
          refine setIntegral_mono_on_ae (hW.add (integrable_const ε)).integrableOn
            hVσ.integrableOn hS ?_
          filter_upwards [h] with ω h hω
          exact (h hω).2.le.trans (le_max_left _ _)
  have h3 : ∫ ω in Sᶜ, M.envelope T ξ (ρ ω) ω ∂P = ∫ ω in Sᶜ, M.envelope T ξ (σ ω) ω ∂P := by
    refine setIntegral_congr_ae hS.compl ?_
    filter_upwards [h'] with ω h hω
    have h4 : σ ω = T := le_antisymm (hσ.2 ω).2 (not_lt.1 hω)
    rw [h4, h h4]
  rw [← integral_add_compl hS hVρ, ← integral_add_compl hS hVσ, h3]
  linarith

/-- The expected envelope at a stopping time is at least the expected reward of waiting. -/
theorem integral_horizon_le_integral_envelope {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) :
    ∫ ω, ξ T ω ∂P ≤ ∫ ω, M.envelope T ξ (τ ω) ω ∂P := by
  have := M.isProbabilityMeasure hP
  rw [← integral_condExp hτ.1.measurableSpace_le]
  refine integral_mono_ae integrable_condExp (M.integrable_envelope_comp h𝓕 hξ hP hτ) ?_
  exact (M.condExp_le_rightValue h𝓕 hξ hP hτ).trans (.of_forall fun ω ↦ le_max_right _ _)

/-- **The payoff exceeds the right limit by `ε` only finitely often.** This takes the place of the
theorem that a strong supermartingale has one-sided limits. -/
theorem ae_finite_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, {t | t < T ∧ M.rightValue T ξ t ω + ε < ξ t ω}.Finite := by
  have := M.isProbabilityMeasure hP
  let D : Set (ℝ≥0 × Ω) := {p | p.1 < T ∧ M.rightValue T ξ p.1 p.2 + ε < ξ p.1 p.2}
  have hD : MeasurableSet[optionalSigmaAlgebra M.completedFiltration₊] D :=
    M.measurableSet_optional_excess h𝓕 hξ ε
  -- the first time of excess, and the next one after a stopping time `σ`
  obtain ⟨ρ₀, hρ₀, h₀⟩ := M.exists_first h𝓕 hξ hP hε hD fun p hp ↦ hp
  have hnext (σ : stoppingTimes 𝓕₊ 0 T) : ∃ ρ : stoppingTimes 𝓕₊ 0 T, ∀ᵐ ω ∂P,
      (ρ.1 ω < T → σ.1 ω < ρ.1 ω ∧ (ρ.1 ω, ω) ∈ D) ∧
        ∀ t, σ.1 ω < t → (t, ω) ∈ D → ρ.1 ω ≤ t := by
    have h1 := (measurableSet_optional_Ioi (M.isStoppingTime_completedFiltration σ.2.1)).inter hD
    simp only [WithTop.coe_lt_coe] at h1
    obtain ⟨ρ, hρ, h⟩ := M.exists_first h𝓕 hξ hP hε h1 fun p hp ↦ hp.2
    exact ⟨⟨ρ, hρ⟩, h.mono fun ω h ↦ ⟨h.1, fun t ht htD ↦ h.2 t ⟨ht, htD⟩⟩⟩
  choose next hnext using hnext
  let ρ (k : ℕ) : stoppingTimes 𝓕₊ 0 T := next^[k] ⟨ρ₀, hρ₀⟩
  have hρ0 : ρ 0 = ⟨ρ₀, hρ₀⟩ := rfl
  have hρs (k : ℕ) : ρ (k + 1) = next (ρ k) := Function.iterate_succ_apply' _ _ _
  have hstep : ∀ᵐ ω ∂P, ∀ k, ((ρ (k + 1)).1 ω < T → (ρ k).1 ω < (ρ (k + 1)).1 ω ∧
      ((ρ (k + 1)).1 ω, ω) ∈ D) ∧ ∀ t, (ρ k).1 ω < t → (t, ω) ∈ D → (ρ (k + 1)).1 ω ≤ t := by
    refine ae_all_iff.2 fun k ↦ ?_
    rw [hρs]
    exact hnext (ρ k)
  have hmem : ∀ᵐ ω ∂P, ∀ k, (ρ k).1 ω < T → ((ρ k).1 ω, ω) ∈ D := by
    filter_upwards [h₀, hstep] with ω h1 h2 k
    cases k with
    | zero => exact h1.1
    | succ k => exact fun h ↦ ((h2 k).1 h).2
  -- the expected envelope falls by `ε` times the probability of `I` at each step
  let I : Set Ω := {ω | ∀ k, (ρ k).1 ω < T}
  have hfall (n : ℕ) : ∫ ω, M.envelope T ξ ((ρ n).1 ω) ω ∂P + n * (ε * P.real I) ≤
      ∫ ω, M.envelope T ξ ((ρ 0).1 ω) ω ∂P := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := M.integral_envelope_add_le h𝓕 hξ hP (ε := ε) (ρ n).2 (ρ (n + 1)).2 (by
        filter_upwards [hstep, hmem] with ω h1 h2 h
        refine ⟨?_, (h2 n h).2⟩
        rcases lt_or_ge ((ρ (n + 1)).1 ω) T with h3 | h3
        · exact ((h1 n).1 h3).1
        · exact h.trans_le h3) (by
        filter_upwards [hstep] with ω h1 h
        refine le_antisymm ((ρ (n + 1)).2.2 ω).2 (not_lt.1 fun h3 ↦ ?_)
        exact absurd (((h1 n).1 h3).1.trans h3) h.not_lt)
      have h2 : ε * P.real I ≤ ε * P.real {ω | (ρ n).1 ω < T} :=
        mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ hω n) hε.le
      push_cast
      linarith
  have hI : P I = 0 := by
    rw [← measureReal_eq_zero_iff]
    by_contra h
    have hpos : 0 < ε * P.real I := mul_pos hε (measureReal_nonneg.lt_of_ne' h)
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((∫ ω, M.envelope T ξ ((ρ 0).1 ω) ω ∂P - ∫ ω, ξ T ω ∂P) / (ε * P.real I))
    rw [div_lt_iff₀ hpos] at hn
    linarith [hfall n, M.integral_horizon_le_integral_envelope h𝓕 hξ hP (ρ n).2]
  -- so almost surely the list `ρ 0, ρ 1, …` reaches `T`, and it contains every time of excess
  filter_upwards [h₀, hstep, measure_eq_zero_iff_ae_notMem.1 hI] with ω h1 h2 h3
  obtain ⟨n, hn⟩ : ∃ n, T ≤ (ρ n).1 ω := by simpa [I] using h3
  refine ((finite_Iio n).image fun k ↦ (ρ k).1 ω).subset fun t ht ↦ ?_
  have key (k : ℕ) : (∃ j < k, (ρ j).1 ω = t) ∨ (ρ k).1 ω ≤ t := by
    induction k with
    | zero => exact .inr (h1.2 t ht)
    | succ k ih =>
      rcases ih with ⟨j, hj, h⟩ | h
      · exact .inl ⟨j, hj.trans k.lt_succ_self, h⟩
      · rcases h.eq_or_lt with h | h
        · exact .inl ⟨k, k.lt_succ_self, h⟩
        · exact .inr ((h2 k).2 t h ht)
  rcases key n with h | h
  · exact h
  · exact absurd ht.1 (hn.trans h).not_gt

/-- **The envelope is a strong supermartingale under every law of the family.** -/
theorem isStrongSupermartingale_envelope :
    IsStrongSupermartingale 𝓕₊ T (M.envelope T ξ) P := by
  have := M.isProbabilityMeasure hP
  refine fun τ hτ ↦ ⟨M.integrable_envelope_comp h𝓕 hξ hP hτ, fun σ hσ hle ↦ ?_⟩
  have hVτ := M.integrable_envelope_comp h𝓕 hξ hP hτ
  have hVσ := M.integrable_envelope_comp h𝓕 hξ hP hσ
  have hWσ := M.integrable_rightValue_comp h𝓕 hξ hP hσ
  refine condExp_le_of_setIntegral_le hσ.1.measurableSpace_le hVτ hVσ
    (M.aestronglyMeasurable_envelope_comp h𝓕 hξ hP hσ) fun E hE ↦ ?_
  have hE' : MeasurableSet E := hσ.1.measurableSpace_le _ hE
  have hS : MeasurableSet {ω | σ ω < τ ω} :=
    measurableSet_lt (measurable_of_isStoppingTime hσ.1) (measurable_of_isStoppingTime hτ.1)
  rw [← integral_inter_add_sdiff hS hVτ.integrableOn, ← integral_inter_add_sdiff hS
    hVσ.integrableOn]
  refine add_le_add ((M.setIntegral_envelope_le_rightValue h𝓕 hξ hP hσ hτ hE).trans ?_) ?_
  · exact setIntegral_mono hWσ.integrableOn hVσ.integrableOn fun ω ↦ le_max_right _ _
  · refine (setIntegral_congr_fun (hE'.diff hS) fun ω hω ↦ ?_).le
    simp only [(hle ω).antisymm (not_lt.1 hω.2)]

/-- The expected envelope is at most the value of the problem. -/
theorem integral_envelope_le_value {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) :
    ∫ ω, M.envelope T ξ (τ ω) ω ∂P ≤ M.value T ξ := by
  obtain ⟨A, hA, h⟩ := M.exists_setIntegral_envelope_eq h𝓕 hξ hP hτ
  have h1 := h univ MeasurableSet.univ
  rw [setIntegral_univ, univ_inter, ← compl_eq_univ_sdiff] at h1
  exact h1.trans_le (M.integral_rightValue_le_value h𝓕 hξ hP hτ hA)

omit h𝓕 in
/-- A strong supermartingale above `ξ`, under every law, lies above every conditional reward. The
reward is computed under another law `P'`, and `P` and `P'` agree on the events before `τ` only. So
the comparison needs one version of `U_τ` that is good for both. -/
theorem le_of_mem_conditionalRewards {U : ℝ≥0 → Ω → ℝ}
    (hU : IsOptionalProcess M.completedFiltration₊ U)
    (h : ∀ P ∈ M.laws, IsStrongSupermartingale 𝓕₊ T U P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, ξ t ω ≤ U t ω)
    {τ : Ω → ℝ≥0} (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) {X : Ω → ℝ}
    (hX : X ∈ conditionalRewards 𝓕₊ M.laws T ξ P hτ) : X ≤ᵐ[P] fun ω ↦ U (τ ω) ω := by
  obtain ⟨P', hP', hagree, ρ, hρ, hτρ, rfl⟩ := hX
  have := M.isProbabilityMeasure hP
  have := M.isProbabilityMeasure hP'
  obtain ⟨R, _, hR⟩ := exists_isProbabilityMeasure_ae_iff P P'
  obtain ⟨u, hu, hUu⟩ := hU.exists_measurable_ae_eq
    (M.completedFiltration_le_eventuallyMeasurableSpace (R := R) fun N hN ↦
      measure_eq_zero_iff_ae_notMem.2 ((hR _).2 ⟨measure_eq_zero_iff_ae_notMem.1 (hN P hP),
        measure_eq_zero_iff_ae_notMem.1 (hN P' hP')⟩))
    (M.mem_stoppingTimes_completedFiltration hτ) hτ
  obtain ⟨hUP, hUP'⟩ := (hR _).1 hUu
  -- under `P'` the reward is below `U_τ`, hence below `u`; this is an event before `τ`
  have h1 : ∀ᵐ ω ∂P', ω ∈ {ω | (P'[fun ω ↦ ξ (ρ ω) ω | hτ.1.measurableSpace]) ω ≤ u ω} := by
    have h2 : (fun ω ↦ ξ (ρ ω) ω) ≤ᵐ[P'] fun ω ↦ U (ρ ω) ω :=
      (h P' hP').2.mono fun ω hω ↦ hω _ (hρ.2 ω).2
    filter_upwards [condExp_mono (m := hτ.1.measurableSpace) (hξ.integrable P' hP' ρ hρ)
      ((h P' hP').1 ρ hρ).1 h2, ((h P' hP').1 ρ hρ).2 τ hτ hτρ, hUP'] with ω h3 h4 h5
    exact (h3.trans h4).trans h5.le
  have h2 := ae_of_forall_measurableSet hagree
    (@measurableSet_le _ _ _ _ _ hτ.1.measurableSpace _ _ _ _ _
      stronglyMeasurable_condExp.measurable hu) h1
  filter_upwards [h2, hUP] with ω h3 h4
  exact h3.trans h4.ge

/-- What lies above every conditional reward lies above the envelope. -/
theorem envelope_le_of_forall_mem_conditionalRewards {τ : Ω → ℝ≥0}
    (hτ : τ ∈ stoppingTimes 𝓕₊ 0 T) {Z : Ω → ℝ}
    (hZ : ∀ X ∈ conditionalRewards 𝓕₊ M.laws T ξ P hτ, X ≤ᵐ[P] Z) :
    (fun ω ↦ M.envelope T ξ (τ ω) ω) ≤ᵐ[P] Z := by
  have := M.isProbabilityMeasure hP
  -- stopping at once is a conditional reward
  have h1 := hZ _ ⟨P, hP, fun A _ ↦ rfl, τ, hτ, le_rfl, rfl⟩
  rw [condExp_of_stronglyMeasurable hτ.1.measurableSpace_le
    (hξ.isOptional.measurable_comp hτ).stronglyMeasurable (hξ.integrable P hP τ hτ)] at h1
  -- and `W_τ` is reached by conditional rewards
  obtain ⟨X, hX, hlim⟩ := M.exists_tendsto_condExp_rightValue h𝓕 hξ hP hτ
  filter_upwards [h1, hlim, ae_all_iff.2 fun n ↦ hZ _ (hX n)] with ω h2 h3 h4
  refine max_le h2 (EReal.coe_le_coe_iff.1 (h3.trans ?_))
  exact limsup_le_of_le (h := .of_forall fun n ↦ EReal.coe_le_coe_iff.2 (h4 n))

omit hP in
/-- **`V = max ξ W` is a Snell envelope of `ξ` for the family.** -/
theorem isSnellEnvelope_envelope : IsSnellEnvelope 𝓕₊ M.laws T ξ (M.envelope T ξ) := by
  intro P hP τ hτ
  exact {
    aemeasurable := (M.integrable_envelope_comp h𝓕 hξ hP hτ).aestronglyMeasurable.aemeasurable
    le := fun _ hX ↦ M.le_of_mem_conditionalRewards hξ hP (M.isOptionalProcess_envelope h𝓕 hξ)
      (fun _ hP' ↦ ⟨M.isStrongSupermartingale_envelope h𝓕 hξ hP',
        .of_forall fun _ _ _ ↦ le_max_left _ _⟩) hτ hX
    least := fun _ _ h ↦ M.envelope_le_of_forall_mem_conditionalRewards h𝓕 hξ hP hτ h }

omit hP in
/-- **There is only one Snell envelope.** An optional process is a Snell envelope of `ξ` for the
family if and only if, almost surely under every law, it is equal to `max ξ W` at all times up to
`T`. -/
theorem isSnellEnvelope_iff {V : ℝ≥0 → Ω → ℝ} (hV : IsOptionalProcess M.completedFiltration₊ V) :
    IsSnellEnvelope 𝓕₊ M.laws T ξ V ↔
      ∀ P ∈ M.laws, ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = M.envelope T ξ t ω := by
  have hE := M.isSnellEnvelope_envelope h𝓕 hξ
  have hEo := M.isOptionalProcess_envelope h𝓕 hξ
  refine ⟨fun h P hP ↦ ?_, fun h P hP τ hτ ↦ (hE P hP τ hτ).congr ?_⟩
  · have := M.isProbabilityMeasure hP
    have h𝓖 := M.completedFiltration_le_of_mem hP
    filter_upwards [ae_forall_le_of_stoppingTimes h𝓖 hV hEo fun τ hτ ↦
        ((h P hP τ hτ).ae_eq (hE P hP τ hτ)).le,
      ae_forall_le_of_stoppingTimes h𝓖 hEo hV fun τ hτ ↦
        ((hE P hP τ hτ).ae_eq (h P hP τ hτ)).le] with ω h₁ h₂ t ht
    exact (h₁ t ht).antisymm (h₂ t ht)
  · filter_upwards [h P hP] with ω hω
    exact (hω _ (hτ.2 ω).2).symm

/-- **The envelope is the smallest strong supermartingale above the payoff.** Let `U` be optional
and, under every law, a strong supermartingale with `ξ ≤ U` up to `T`. Then `V ≤ U` up to `T`,
almost surely under every law. -/
theorem ae_envelope_le {U : ℝ≥0 → Ω → ℝ} (hU : IsOptionalProcess M.completedFiltration₊ U)
    (h : ∀ P ∈ M.laws, IsStrongSupermartingale 𝓕₊ T U P ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, ξ t ω ≤ U t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, M.envelope T ξ t ω ≤ U t ω := by
  have := M.isProbabilityMeasure hP
  exact ae_forall_le_of_stoppingTimes (M.completedFiltration_le_of_mem hP)
    (M.isOptionalProcess_envelope h𝓕 hξ) hU fun τ hτ ↦
      M.envelope_le_of_forall_mem_conditionalRewards h𝓕 hξ hP hτ fun _ hX ↦
        M.le_of_mem_conditionalRewards hξ hP hU h hτ hX

/-- Almost every path of the envelope has one-sided limits, and its right limits are `W`. -/
theorem ae_tendsto_envelope :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (∃ l, Tendsto (M.envelope T ξ · ω) (𝓝[<] t) (𝓝 l)) ∧
      (t < T → Tendsto (M.envelope T ξ · ω) (𝓝[>] t) (𝓝 (M.rightValue T ξ t ω))) := by
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦
    M.ae_finite_lt h𝓕 hξ hP (ε := 1 / ((n : ℝ) + 1)) (by positivity)] with ω hω t ht
  refine tendsto_max_of_finite (M.isCadlag_rightValue ω) (fun ε hε ↦ ?_) ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hω n).subset fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩

/-- If almost every path of the payoff is right-continuous before `T`, then the envelope `V` is its
own right limit `W`: the two are equal up to `T`, almost surely. -/
theorem ae_envelope_eq_rightValue
    (hr : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (ξ · ω) (Ioi t) t) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, M.envelope T ξ t ω = M.rightValue T ξ t ω := by
  filter_upwards [M.ae_tendsto_envelope h𝓕 hξ hP, hr] with ω h1 h2 t ht
  refine max_eq_right ?_
  rcases ht.lt_or_eq with h | rfl
  · exact le_of_tendsto_of_tendsto' (h2 t h) ((h1 t ht).2 h) fun _ ↦ le_max_left _ _
  · rw [M.rightValue_horizon]

omit hP in
/-- The supremum over the laws of the expectations of `V_0` is the value of the stopping problem. -/
theorem isLUB_integral_envelope (hne : M.laws.Nonempty) :
    IsLUB ((fun P ↦ ∫ ω, M.envelope T ξ 0 ω ∂P) '' M.laws) (M.value T ξ) := by
  have h0 := const_mem_stoppingTimes (T := T) 𝓕₊ (le_refl 0) zero_le
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact M.integral_envelope_le_value h𝓕 hξ hP h0
  · obtain ⟨P₀, hP₀⟩ := hne
    refine csSup_le ⟨_, P₀, hP₀, _, h0, rfl⟩ ?_
    rintro _ ⟨P, hP, τ, hτ, rfl⟩
    have := M.isProbabilityMeasure hP
    have hS := M.isStrongSupermartingale_envelope h𝓕 hξ hP
    calc ∫ ω, ξ (τ ω) ω ∂P
        ≤ ∫ ω, M.envelope T ξ (τ ω) ω ∂P :=
          integral_mono (hξ.integrable P hP τ hτ) (hS τ hτ).1 fun ω ↦ le_max_left _ _
      _ = ∫ ω, P[fun ω ↦ M.envelope T ξ (τ ω) ω | h0.1.measurableSpace] ω ∂P :=
          (integral_condExp _).symm
      _ ≤ ∫ ω, M.envelope T ξ 0 ω ∂P :=
          integral_mono_ae integrable_condExp (hS _ h0).1 ((hS τ hτ).2 _ h0 fun _ ↦ zero_le)
      _ ≤ x := hx ⟨P, hP, rfl⟩

end ConditionalLaws

end MathFinLib
