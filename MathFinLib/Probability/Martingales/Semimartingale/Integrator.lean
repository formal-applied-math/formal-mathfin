/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.DominatedConvergence
public import MathFinLib.Probability.Analysis.TimeClamp
public import MathFinLib.Probability.Brownian.Ito.Filtered.FiltrationChange
public import MathFinLib.Probability.Martingales.EquivMeasure
public import MathFinLib.Probability.Martingales.Semimartingale.ElementaryIntegral

/-!
# Integrators

An adapted càdlàg process `X` is an **integrator** for the measure `P` if on each `[0, T]` it has a
*control measure*: a finite measure `ν` on the predictable σ-algebra such that, for simple `V` with
a common bound, `sup_{t ≤ T} |∫₀ᵗ V dX|` is small in probability as soon as `∫ |V| dν` is small.
This is what the construction of `∫ H dX` for bounded predictable `H` uses (`IntegralOperator`).
That càdlàg local martingales and processes of finite variation are integrators is proved in
`LocalMartingaleIntegrator` and `FiniteVariationIntegral`.

* **Rules.** Integrators are closed under sums, scalar multiples and stopping. One control measure
  serves all time intervals, and even countably many integrators.
* **Localisation.** For a finite measure `X` is an integrator if it is one when stopped at the times
  of a localising sequence.
* **Invariance.** An integrator stays one for a smaller filtration to which it is adapted, and for
  every finite measure which is absolutely continuous with respect to `P`.
* **Monotone classes.** A property of locally bounded predictable processes holds for all of them if
  it holds for simple processes and passes to sums, multiples and dominated pointwise limits.

The notion is in the spirit of Bichteler (1981) and of Métivier and Pellaumail (1977). Neither text
was read for this module.

Under the usual conditions such a process is a semimartingale. This is the theorem of Bichteler and
Dellacherie, `isIntegrator_iff_isSemimartingale`.

## Main definitions

* `IsControlMeasure`: `ν` controls the elementary integrals against `X` on `[0, T]`.
* `IsIntegrator`: adapted, càdlàg, with a control measure on each `[0, T]`.

## Main results

* `predictable_induction_of_bounded`, `predictable_induction`: the monotone class theorems.
* `exists_simpleProcess_lintegral_sub_le`: simple processes with a common bound are dense in the
  mean of a finite measure.
* `IsIntegrator.add`, `IsIntegrator.const_smul`, `IsIntegrator.stoppedProcess`: rules.
* `IsIntegrator.exists_control`, `exists_forall_isControlMeasure`: one measure for all intervals.
* `exists_isControlMeasure_of_isPreLocalizingSequence`, `exists_isControlMeasure_of_locally`: a
  process that has control measures locally has them.
* `IsIntegrator.of_le`: smaller filtrations.
* `IsIntegrator.of_absolutelyContinuous`: change of measure.
* `IsIntegrator.exists_forall_measure_le`: the integrals of simple `V` with `|V| ≤ 1` are bounded in
  probability.

## References

* [K. Bichteler, *Stochastic Integration and Lᵖ-Theory of Semimartingales*][Bichteler1981]
* [M. Métivier and J. Pellaumail, *Mesures stochastiques à valeurs dans des espaces
  L⁰*][MetivierPellaumail1977]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

integrator, control measure, semimartingale, monotone class, predictable process, change of measure,
localisation, MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open FilteredIto.CommonLift (predictable_le simpleLift)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 𝓖 : Filtration ℝ≥0 mΩ}
  {X Y : ℝ≥0 → Ω → ℝ} {H G : ℝ≥0 × Ω → ℝ} {S T : ℝ≥0} {ω : Ω}

/-! ### Monotone classes for predictable integrands -/

/-- **Monotone class theorem for bounded predictable integrands.** A property of the bounded
predictable processes holds for all of them if it holds for simple processes, passes to linear
combinations and passes to pointwise limits of uniformly bounded sequences. -/
theorem predictable_induction_of_bounded {C : (ℝ≥0 × Ω → ℝ) → Prop}
    (simple : ∀ V : SimpleProcess ℝ 𝓕, C (Function.uncurry ⇑V))
    (add_smul : ∀ (a : ℝ) (H G : ℝ≥0 × Ω → ℝ), StronglyMeasurable[𝓕.predictable] H →
      (∃ c, ∀ z, |H z| ≤ c) → StronglyMeasurable[𝓕.predictable] G → (∃ c, ∀ z, |G z| ≤ c) →
      C H → C G → C (H + a • G))
    (tendsto : ∀ (Hn : ℕ → ℝ≥0 × Ω → ℝ) (H : ℝ≥0 × Ω → ℝ) (c : ℝ),
      (∀ n, StronglyMeasurable[𝓕.predictable] (Hn n)) → StronglyMeasurable[𝓕.predictable] H →
      (∀ n z, |Hn n z| ≤ c) → (∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) →
      (∀ n, C (Hn n)) → C H)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : ∃ c, ∀ z, |H z| ≤ c) : C H := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  have hbd {A : Set (ℝ≥0 × Ω)} (z : ℝ≥0 × Ω) : |A.indicator (fun _ ↦ (1 : ℝ)) z| ≤ 1 := by
    by_cases hz : z ∈ A <;> simp [hz]
  have hzero : C 0 := by
    have h := simple 0
    rwa [show Function.uncurry ⇑(0 : SimpleProcess ℝ 𝓕) = 0 by
      rw [SimpleProcess.coe_zero]; rfl] at h
  have hone : C fun _ ↦ 1 := by
    have h1 (n : ℕ) : C ({z | z.1 ≤ (n : ℝ≥0)}.indicator fun _ ↦ 1) := by
      have h2 := simple ((ElementaryPredictableSet.singletonBotProd (𝓕 := 𝓕)
        MeasurableSet.univ).indicator 1 + (ElementaryPredictableSet.IocProd (𝓕 := 𝓕) 0 n
        MeasurableSet.univ).indicator 1)
      convert h2 using 1
      funext ⟨t, ω⟩
      rw [SimpleProcess.coe_add, ElementaryPredictableSet.coe_indicator,
        ElementaryPredictableSet.coe_indicator, ElementaryPredictableSet.coe_singletonBotProd,
        ElementaryPredictableSet.coe_IocProd]
      rcases eq_or_ne t 0 with rfl | h0
      · simp [Function.uncurry]
      · have h0' : 0 < t := pos_iff_ne_zero.2 h0
        by_cases htn : t ≤ n <;> simp [Function.uncurry, h0, h0', htn]
    refine tendsto _ _ 1 (fun n ↦ ?_) stronglyMeasurable_const (fun n z ↦ hbd z)
      (fun z ↦ ?_) h1
    · refine stronglyMeasurable_const.indicator ?_
      have h3 := (@measurableSet_predictable_Ioi_prod _ _ _ _ _ 𝓕 (n : ℝ≥0) univ
        MeasurableSet.univ).compl
      convert h3 using 1
      ext z
      simp
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge z.1
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (indicator_of_mem (s := {z : ℝ≥0 × Ω | z.1 ≤ (n : ℝ≥0)})
        (hm.trans (Nat.cast_le.2 hn)) fun _ ↦ (1 : ℝ)).symm
  have hsm {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet A) :
      StronglyMeasurable (A.indicator fun _ ↦ (1 : ℝ)) := stronglyMeasurable_const.indicator hA
  have hlb (A : Set (ℝ≥0 × Ω)) : ∃ c, ∀ z, |A.indicator (fun _ ↦ (1 : ℝ)) z| ≤ c := ⟨1, hbd⟩
  have hset (A : Set (ℝ≥0 × Ω)) (hA : MeasurableSet A) : C (A.indicator fun _ ↦ 1) := by
    refine MeasurableSpace.induction_on_inter
      (C := fun A _ ↦ C (A.indicator fun _ ↦ 1))
      (FilteredIto.CommonPredictable.generateFrom_predictableRectangles 𝓕).symm
      𝓕.isSetSemiring_predictableRectangles.isPiSystem ?_ ?_ ?_ ?_ A hA
    · change C ((∅ : Set (ℝ≥0 × Ω)).indicator fun _ ↦ (1 : ℝ))
      rwa [indicator_empty (M := ℝ)]
    · rintro _ (⟨A, hA, rfl⟩ | ⟨i, j, -, A, hA, rfl⟩)
      · have h := simple ((ElementaryPredictableSet.singletonBotProd hA).indicator 1)
        rwa [ElementaryPredictableSet.coe_indicator, Function.uncurry_curry,
          ElementaryPredictableSet.coe_singletonBotProd] at h
      · have h := simple ((ElementaryPredictableSet.IocProd i j hA).indicator 1)
        rwa [ElementaryPredictableSet.coe_indicator, Function.uncurry_curry,
          ElementaryPredictableSet.coe_IocProd] at h
    · intro A hA h
      have h1 := add_smul (-1) _ _ stronglyMeasurable_const
        ⟨1, fun _ ↦ by simp⟩ (hsm hA) (hlb A) hone h
      convert h1 using 1
      funext z
      by_cases hz : z ∈ A <;> simp [hz]
    · intro f hd hf h
      have h1 (n : ℕ) : C ((⋃ i ∈ Finset.range n, f i).indicator fun _ ↦ 1) := by
        induction n with
        | zero =>
          simp only [Finset.range_zero, Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
            indicator_empty]
          exact hzero
        | succ n ih =>
          have h2 := add_smul 1 _ _ (hsm (Finset.measurableSet_biUnion _ fun i _ ↦ hf i))
            (hlb _) (hsm (hf n)) (hlb _) ih (h n)
          convert h2 using 1
          have hdj : Disjoint (⋃ i ∈ Finset.range n, f i) (f n) := by
            simp only [disjoint_iUnion_left, Finset.mem_range]
            exact fun i hi ↦ hd hi.ne
          rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
            indicator_union_of_disjoint hdj, one_smul]
          rfl
      refine tendsto _ _ 1 (fun n ↦ hsm (Finset.measurableSet_biUnion _ fun i _ ↦ hf i))
        (hsm (.iUnion hf)) (fun n z ↦ hbd z) (fun z ↦ ?_) h1
      have h2 := Monotone.tendsto_indicator (fun n ↦ ⋃ i ∈ Finset.range n, f i)
        (fun m n hmn ↦ biUnion_subset_biUnion_left (by simpa using hmn)) (fun _ ↦ (1 : ℝ)) z
      have h3 : ⋃ n : ℕ, ⋃ i ∈ Finset.range n, f i = ⋃ i, f i := by
        ext z
        simp only [mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i + 1, i, i.lt_succ_self, hi⟩⟩
      rw [h3] at h2
      exact h2.mono_right (pure_le_nhds _)
  have hsf (f : SimpleFunc (ℝ≥0 × Ω) ℝ) : C f := by
    induction f using SimpleFunc.induction with
    | const c hs =>
      have h1 := add_smul c 0 _ stronglyMeasurable_const ⟨0, fun _ ↦ by simp⟩ (hsm hs) (hlb _)
        hzero (hset _ hs)
      convert h1 using 1
      funext z
      simp [indicator_apply]
    | add hd hf hg =>
      rename_i f g
      have h1 := add_smul 1 f g f.stronglyMeasurable f.exists_forall_norm_le g.stronglyMeasurable
        g.exists_forall_norm_le hf hg
      rwa [one_smul] at h1
  obtain ⟨c, hc⟩ := hb
  have hc' (z : ℝ≥0 × Ω) : |H z| ≤ max c 0 := (hc z).trans (le_max_left _ _)
  exact tendsto _ H (max c 0) (fun n ↦ (hH.approxBounded (max c 0) n).stronglyMeasurable) hH
    (fun n z ↦ hH.norm_approxBounded_le (le_max_right _ _) n z)
    (fun z ↦ hH.tendsto_approxBounded_of_norm_le (hc' z)) fun n ↦ hsf _

/-- **Monotone class theorem for predictable integrands.** A property of the locally bounded
predictable processes holds for all of them if it holds for simple processes, passes to linear
combinations and passes to pointwise limits dominated by a locally bounded process. -/
theorem predictable_induction {C : (ℝ≥0 × Ω → ℝ) → Prop}
    (simple : ∀ V : SimpleProcess ℝ 𝓕, C (Function.uncurry ⇑V))
    (add_smul : ∀ (a : ℝ) (H G : ℝ≥0 × Ω → ℝ), StronglyMeasurable[𝓕.predictable] H →
      IsLocallyBounded 𝓕 P H → StronglyMeasurable[𝓕.predictable] G → IsLocallyBounded 𝓕 P G →
      C H → C G → C (H + a • G))
    (tendsto : ∀ (Hn : ℕ → ℝ≥0 × Ω → ℝ) (H K : ℝ≥0 × Ω → ℝ),
      (∀ n, StronglyMeasurable[𝓕.predictable] (Hn n)) → StronglyMeasurable[𝓕.predictable] H →
      IsLocallyBounded 𝓕 P K → (∀ n z, |Hn n z| ≤ K z) →
      (∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) → (∀ n, C (Hn n)) → C H)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) : C H := by
  have hm (n : ℕ) : StronglyMeasurable[𝓕.predictable] fun z ↦ clampM n (H z) :=
    (continuous_clampM n).comp_stronglyMeasurable hH
  refine tendsto (fun n z ↦ clampM n (H z)) H (fun z ↦ |H z|) hm hH
    (hb.of_abs_le fun z ↦ (abs_abs _).le) (fun n z ↦ abs_clampM_le_abs n.cast_nonneg _)
    (fun z ↦ tendsto_clampM _) fun n ↦ ?_
  refine predictable_induction_of_bounded simple (fun a H G hH ⟨c, hc⟩ hG ⟨c', hc'⟩ ↦
      add_smul a H G hH (isLocallyBounded_of_bounded hc) hG (isLocallyBounded_of_bounded hc'))
    (fun Hn H c hHn hH hc ↦ tendsto Hn H (fun _ ↦ |c|) hHn hH
      (isLocallyBounded_of_bounded (c := |c|) fun _ ↦ (abs_abs c).le)
      fun n z ↦ (hc n z).trans (le_abs_self c))
    (hm n) ⟨n, fun z ↦ clampM_abs_le n.cast_nonneg _⟩

/-! ### Simple integrands with a common bound -/

/-- **Simple integrands with a common bound are dense.** For a finite measure `ν` on the
predictable σ-algebra, a predictable `H` with `|H| ≤ c` is approximated in the `ν`-mean by simple
processes with the same bound `c`. -/
theorem exists_simpleProcess_lintegral_sub_le (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable)
    [IsFiniteMeasure ν] (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ} (hc : ∀ z, |H z| ≤ c)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ c) ∧ ∫⁻ z, ‖V z.1 z.2 - H z‖ₑ ∂ν ≤ ε := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  -- without the common bound: by monotone classes
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ∃ V : SimpleProcess ℝ 𝓕, ∫⁻ z, ‖V z.1 z.2 - H z‖ₑ ∂ν ≤ ε := by
    refine predictable_induction_of_bounded (C := fun H ↦ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ V : SimpleProcess ℝ 𝓕, ∫⁻ z, ‖V z.1 z.2 - H z‖ₑ ∂ν ≤ ε) ?_ ?_ ?_ hH ⟨c, hc⟩
    · exact fun V ε _ ↦ ⟨V, by simp [Function.uncurry]⟩
    · rintro a H G hH - hG - h h' ε hε
      obtain ⟨V, hV⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
      obtain ⟨W, hW⟩ := h' (ε / 2 / (‖a‖ₑ + 1))
        (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by finiteness))
      refine ⟨V + a • W, ?_⟩
      have hVm := V.isStronglyPredictable
      have hle (z : ℝ≥0 × Ω) : ‖(V + a • W) z.1 z.2 - (H + a • G) z‖ₑ
          ≤ ‖V z.1 z.2 - H z‖ₑ + (‖a‖ₑ + 1) * ‖W z.1 z.2 - G z‖ₑ := by
        have e : (V + a • W) z.1 z.2 - (H + a • G) z
            = (V z.1 z.2 - H z) + a * (W z.1 z.2 - G z) := by
          simp only [SimpleProcess.coe_add, SimpleProcess.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
        rw [e]
        refine (eNorm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [eNorm_mul]
        exact mul_le_mul' le_self_add le_rfl
      have hm : Measurable fun z : ℝ≥0 × Ω ↦ ‖V z.1 z.2 - H z‖ₑ :=
        (hVm.measurable.sub hH.measurable).eNorm
      refine (lintegral_mono hle).trans ?_
      rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by finiteness)]
      refine (add_le_add hV ((mul_le_mul' le_rfl hW).trans ENNReal.mul_div_le)).trans_eq
        (ENNReal.add_halves ε)
    · intro Hn H c hHn hH hc hlim h ε hε
      have h1 : Tendsto (fun n ↦ ∫⁻ z, ‖Hn n z - H z‖ₑ ∂ν) atTop (𝓝 0) := by
        have hHc (z : ℝ≥0 × Ω) : |H z| ≤ c :=
          le_of_tendsto' (hlim z).abs fun n ↦ hc n z
        exact tendsto_lintegral_enorm_of_bounded ν
          (fun n ↦ ((hHn n).sub hH).aestronglyMeasurable)
          (fun n z ↦ (abs_sub _ _).trans (add_le_add (hc n z) (hHc z))) fun z ↦ by
            simpa only [sub_self] using (hlim z).sub_const (H z)
      obtain ⟨n, hn⟩ := (h1.eventually (eventually_lt_nhds (ENNReal.half_pos hε.ne'))).exists
      obtain ⟨V, hV⟩ := h n (ε / 2) (ENNReal.half_pos hε.ne')
      refine ⟨V, ?_⟩
      have hm : Measurable fun z : ℝ≥0 × Ω ↦ ‖V z.1 z.2 - Hn n z‖ₑ :=
        (V.isStronglyPredictable.measurable.sub (hHn n).measurable).eNorm
      refine (lintegral_mono fun z ↦ ?_).trans ((lintegral_add_left hm _).le.trans
        ((add_le_add hV hn.le).trans_eq (ENNReal.add_halves ε)))
      rw [← sub_add_sub_cancel (V z.1 z.2) (Hn n z) (H z)]
      exact eNorm_add_le _ _
  obtain ⟨V, hV⟩ := key ε hε
  rcases isEmpty_or_nonempty (ℝ≥0 × Ω) with he | ⟨⟨z⟩⟩
  · exact ⟨V, fun t ω ↦ (he.false (t, ω)).elim, hV⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc z)
  obtain ⟨W, hW⟩ := exists_simpleProcess_comp V (measurable_clampM c)
    (clampM_eq_self (by simpa using hc0)) (clampM_abs_le hc0)
  refine ⟨W, fun t ω ↦ by rw [hW]; exact clampM_abs_le hc0 _, (lintegral_mono fun z ↦ ?_).trans hV⟩
  rw [hW, ← clampM_eq_self (hc z), Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    clampM_eq_self (hc z)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := abs_clampM_sub_le c (V z.1 z.2) (H z)
  rwa [clampM_eq_self (hc z)] at h

/-! ### Control measures and integrators -/

/-- A finite measure `ν` on the predictable sets **controls** `X` on `[0, T]`: for simple integrands
with a common bound, a small `ν`-mean of `|V|` makes `sup_{t ≤ T} |∫₀ᵗ V dX|` small in
probability. -/
structure IsControlMeasure (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable) : Prop where
  finite : @IsFiniteMeasure _ 𝓕.predictable ν
  small : ∀ c : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ V : SimpleProcess ℝ 𝓕,
    (∀ t ω, |V t ω| ≤ c) → ∫⁻ z, ‖V z.1 z.2‖ₑ ∂ν ≤ δ → P {ω | ε ≤ supUpTo T (simpleInt V X) ω} ≤ ε

/-- `X` is an **integrator**: adapted and càdlàg, with a control measure on each `[0, T]`. -/
structure IsIntegrator (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 X
  cadlag : ∀ ω, IsCadlag (X · ω)
  control : ∀ T, ∃ ν, IsControlMeasure 𝓕 P X T ν

theorem IsControlMeasure.of_le_smul {ν μ : @Measure (ℝ≥0 × Ω) 𝓕.predictable}
    (h : IsControlMeasure 𝓕 P X T ν) [hμ : IsFiniteMeasure μ] {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hle : ν ≤ K • μ) : IsControlMeasure 𝓕 P X T μ where
  finite := hμ
  small c ε hε := by
    obtain ⟨δ, hδ, hV⟩ := h.small c ε hε
    refine ⟨δ / (K + 1), ENNReal.div_pos hδ.ne' (by finiteness), fun V hb hVδ ↦ hV V hb ?_⟩
    calc ∫⁻ z, ‖V z.1 z.2‖ₑ ∂ν ≤ ∫⁻ z, ‖V z.1 z.2‖ₑ ∂(K • μ) := lintegral_mono' hle le_rfl
      _ = K * ∫⁻ z, ‖V z.1 z.2‖ₑ ∂μ := by rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ (K + 1) * (δ / (K + 1)) := mul_le_mul' le_self_add hVδ
      _ ≤ δ := ENNReal.mul_div_le

theorem IsControlMeasure.mono_time {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable}
    (h : IsControlMeasure 𝓕 P X T ν) (hST : S ≤ T) : IsControlMeasure 𝓕 P X S ν where
  finite := h.finite
  small c ε hε := (h.small c ε hε).imp fun _ ⟨hδ, hV⟩ ↦ ⟨hδ, fun V hb hVδ ↦
    (measure_mono fun ω hω ↦ le_trans (show ε ≤ _ from hω) (supUpTo_mono hST _ ω)).trans
      (hV V hb hVδ)⟩

/-- Countably many finite measures are bounded by multiples of one finite measure. -/
theorem exists_isFiniteMeasure_le_smul {α ι : Type*} [Countable ι] {_ : MeasurableSpace α}
    (ν : ι → Measure α) (hν : ∀ i, IsFiniteMeasure (ν i)) :
    ∃ μ : Measure α, IsFiniteMeasure μ ∧ ∀ i, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ν i ≤ K • μ := by
  obtain ⟨w, hw, hlt⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun i ↦ ν i univ) fun i ↦ measure_ne_top _ _
  have hw0 (i : ι) : (w i : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hw i).ne'
  refine ⟨.sum fun i ↦ (w i : ℝ≥0∞) • ν i, ⟨?_⟩, fun i ↦
    ⟨(w i : ℝ≥0∞)⁻¹, ENNReal.inv_ne_top.2 (hw0 i), ?_⟩⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    refine lt_of_le_of_lt (le_of_eq (tsum_congr fun i ↦ ?_)) (hlt.trans ENNReal.one_lt_top)
    rw [smul_apply, smul_eq_mul, mul_comm]
  · calc ν i = (w i : ℝ≥0∞)⁻¹ • (w i : ℝ≥0∞) • ν i := by
          rw [smul_smul, ENNReal.inv_mul_cancel (hw0 i) ENNReal.coe_ne_top, one_smul]
      _ ≤ _ := by
          gcongr
          exact Measure.le_sum (fun i ↦ (w i : ℝ≥0∞) • ν i) i

/-- If each of countably many processes has a control measure, each up to its own horizon, then one
measure controls them all. -/
theorem exists_forall_isControlMeasure {ι : Type*} [Countable ι] {Y : ι → ℝ≥0 → Ω → ℝ}
    {S : ι → ℝ≥0} (h : ∀ i, ∃ ν, IsControlMeasure 𝓕 P (Y i) (S i) ν) :
    ∃ μ, ∀ i, IsControlMeasure 𝓕 P (Y i) (S i) μ := by
  choose ν hν using h
  obtain ⟨μ, hμ, hle⟩ :=
    @exists_isFiniteMeasure_le_smul _ _ _ 𝓕.predictable ν fun i ↦ (hν i).finite
  refine ⟨μ, fun i ↦ ?_⟩
  obtain ⟨K, hK, hKle⟩ := hle i
  exact (hν i).of_le_smul hK hKle

/-- **Sums of integrators are integrators.** -/
theorem IsIntegrator.add (hX : IsIntegrator 𝓕 P X) (hY : IsIntegrator 𝓕 P Y) :
    IsIntegrator 𝓕 P (X + Y) where
  adapted := hX.adapted.add hY.adapted
  cadlag ω := (hX.cadlag ω).add (hY.cadlag ω)
  control T := by
    obtain ⟨ν, hν⟩ := hX.control T
    obtain ⟨μ, hμ⟩ := hY.control T
    have := hν.finite
    have := hμ.finite
    refine ⟨ν + μ, inferInstance, fun c ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h1⟩ := hν.small c (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨δ', hδ', h2⟩ := hμ.small c (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨min δ δ', lt_min hδ hδ', fun V hV hVδ ↦ ?_⟩
    rw [lintegral_add_measure] at hVδ
    rw [simpleInt, SimpleProcess.integral_add_right]
    exact (measure_le_add_supUpTo_le T _ _ ε).trans ((add_le_add
      (h1 V hV (le_self_add.trans (hVδ.trans (min_le_left _ _))))
      (h2 V hV (le_add_self.trans (hVδ.trans (min_le_right _ _))))).trans_eq (ENNReal.add_halves ε))

/-- An adapted càdlàg process which is indistinguishable from an integrator is an integrator. -/
theorem IsIntegrator.congr (hX : IsIntegrator 𝓕 P X) (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsCadlag (Y · ω)) (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) : IsIntegrator 𝓕 P Y where
  adapted := ha
  cadlag := hc
  control T := by
    obtain ⟨ν, hν⟩ := hX.control T
    refine ⟨ν, hν.finite, fun c ε hε ↦ (hν.small c ε hε).imp fun δ ⟨hδ, h1⟩ ↦
      ⟨hδ, fun V hV hVδ ↦ (measure_mono_ae ?_).trans (h1 V hV hVδ)⟩⟩
    filter_upwards [h] with ω hω h2
    refine (show ε ≤ _ from h2).trans_eq ?_
    simp only [supUpTo, simpleInt, simpleIntegral_apply, hω]

/-- Scalar multiples of integrators are integrators. -/
theorem IsIntegrator.const_smul (hX : IsIntegrator 𝓕 P X) (a : ℝ) : IsIntegrator 𝓕 P (a • X) where
  adapted t := (hX.adapted t).const_smul a
  cadlag ω := (hX.cadlag ω).const_smul a
  control T := by
    obtain ⟨ν, hν⟩ := hX.control T
    refine ⟨ν, hν.finite, fun c ε hε ↦ ?_⟩
    have hA : ‖a‖ₑ + 1 ≠ ∞ := by finiteness
    have hA0 : ‖a‖ₑ + 1 ≠ 0 := by simp
    obtain ⟨δ, hδ, h1⟩ := hν.small c (min ε (ε / (‖a‖ₑ + 1)))
      (lt_min hε (ENNReal.div_pos hε.ne' hA))
    refine ⟨δ, hδ, fun V hV hVδ ↦ le_trans (measure_mono fun ω hω ↦ ?_)
      ((h1 V hV hVδ).trans (min_le_left _ _))⟩
    refine (min_le_right _ _).trans ((ENNReal.div_le_iff' hA0 hA).2 ?_)
    refine (show ε ≤ _ from hω).trans ?_
    rw [simpleInt, SimpleProcess.integral_smul_right, supUpTo_smul]
    exact mul_le_mul' le_self_add le_rfl

/-- **An integrator stopped at a stopping time is an integrator.** -/
theorem IsIntegrator.stoppedProcess (hX : IsIntegrator 𝓕 P X) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : IsIntegrator 𝓕 P (stoppedProcess X τ) where
  adapted := stronglyAdapted_stoppedProcess hX.adapted (fun ω ↦ (hX.cadlag ω).isRightContinuous) hτ
  cadlag ω := (hX.cadlag ω).stoppedProcess τ
  control T := by
    obtain ⟨ν, hν⟩ := hX.control T
    refine ⟨ν, hν.finite, fun c ε hε ↦ (hν.small c ε hε).imp fun δ ⟨hδ, h1⟩ ↦
      ⟨hδ, fun V hV hVδ ↦ (measure_mono fun ω hω ↦ ?_).trans (h1 V hV hVδ)⟩⟩
    rw [mem_ofPred_eq, simpleInt, ← SimpleProcess.stoppedProcess_integral] at hω
    exact hω.trans (supUpTo_stoppedProcess_le T _ τ ω)

/-- A process which does not move is an integrator. -/
theorem isIntegrator_const {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 0] ξ) :
    IsIntegrator 𝓕 P fun _ ↦ ξ where
  adapted t := hξ.mono (𝓕.mono zero_le)
  cadlag ω := .const
  control T := by
    refine ⟨0, inferInstance, fun c ε hε ↦ ⟨1, one_pos, fun V _ _ ↦ ?_⟩⟩
    have e : {ω | ε ≤ supUpTo T (simpleInt V fun _ ↦ ξ) ω} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ hε.not_ge (le_trans hω ?_)
      rw [simpleInt, SimpleProcess.integral_const_right]
      exact supUpTo_le_iff.2 fun t _ ↦ by simp
    rw [e, measure_empty]
    exact zero_le

/-- An integrator has one control measure for all time intervals `[0, T]`. -/
theorem IsIntegrator.exists_control (hX : IsIntegrator 𝓕 P X) :
    ∃ ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable, ∀ T, IsControlMeasure 𝓕 P X T ν := by
  obtain ⟨ν, hν⟩ := exists_forall_isControlMeasure (S := fun n : ℕ ↦ n) fun n ↦ hX.control n
  exact ⟨ν, fun T ↦ have ⟨n, hn⟩ := exists_nat_ge T; (hν n).mono_time hn⟩

/-! ### To be an integrator is a local property -/

/-- If `X` agrees on `[0, T]` with processes controlled by `μ`, outside of events of arbitrarily
small probability, then `μ` controls `X` on `[0, T]`. -/
theorem isControlMeasure_of_agree {ι : Type*} {Y : ι → ℝ≥0 → Ω → ℝ}
    {μ : @Measure (ℝ≥0 × Ω) 𝓕.predictable} (hY : ∀ i, IsControlMeasure 𝓕 P (Y i) T μ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ i, P {ω | ∃ t ≤ T, X t ω ≠ Y i t ω} ≤ ε) :
    IsControlMeasure 𝓕 P X T μ := by
  obtain ⟨i₀, -⟩ := h 1 one_pos
  refine ⟨(hY i₀).finite, fun c ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨i, hi⟩ := h (ε / 2) hε2
  obtain ⟨δ, hδ, hV⟩ := (hY i).small c (ε / 2) hε2
  refine ⟨δ, hδ, fun V hVc hVδ ↦ ?_⟩
  calc P {ω | ε ≤ supUpTo T (simpleInt V X) ω}
      ≤ P ({ω | ∃ t ≤ T, X t ω ≠ Y i t ω} ∪ {ω | ε / 2 ≤ supUpTo T (simpleInt V (Y i)) ω}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_cases hXY : ∃ t ≤ T, X t ω ≠ Y i t ω
        · exact .inl hXY
        push Not at hXY
        have e : supUpTo T (simpleInt V X) ω = supUpTo T (simpleInt V (Y i)) ω :=
          iSup_congr fun t ↦ by
            rw [simpleInt_congr_of_forall_le V fun s hs ↦ hXY s (hs.trans t.2)]
        exact .inr (ENNReal.half_le_self.trans (hω.trans_eq e))
    _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add hi (hV V hVc hVδ))
    _ = ε := ENNReal.add_halves ε

section Localization

variable [IsFiniteMeasure P] {τ : ℕ → Ω → WithTop ℝ≥0}

/-- **Control measures are local.** Let stopping times `τ n` tend to infinity almost surely, and let
`Y n` be a process with a control measure on `[0, T]` that agrees with `X` on `[0, T]` where
`τ n > T`. Then `X` has a control measure on `[0, T]`, for a finite measure `P`. Nothing is asked of
the paths of `X`. -/
theorem exists_isControlMeasure_of_isPreLocalizingSequence (hτ : IsPreLocalizingSequence 𝓕 τ P)
    {Y : ℕ → ℝ≥0 → Ω → ℝ} (hY : ∀ n, ∃ ν, IsControlMeasure 𝓕 P (Y n) T ν)
    (h : ∀ n ω, (T : WithTop ℝ≥0) < τ n ω → ∀ t ≤ T, Y n t ω = X t ω) :
    ∃ ν, IsControlMeasure 𝓕 P X T ν := by
  obtain ⟨μ, hμ⟩ := exists_forall_isControlMeasure (S := fun _ : ℕ ↦ T) hY
  refine ⟨μ, isControlMeasure_of_agree hμ fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := ((hτ.tendsto_measure_le T).eventually (gt_mem_nhds hε)).exists
  refine ⟨n, (measure_mono ?_).trans hn.le⟩
  rintro ω ⟨t, htT, ht⟩
  by_contra hcon
  exact ht (h n ω (not_le.1 hcon) t htT).symm

/-- A process that has control measures locally has one on each `[0, T]`, for a finite measure. -/
theorem exists_isControlMeasure_of_locally
    (h : Locally (fun Y ↦ ∀ S, ∃ ν, IsControlMeasure 𝓕 P Y S ν) 𝓕 X P) (T : ℝ≥0) :
    ∃ ν, IsControlMeasure 𝓕 P X T ν := by
  obtain ⟨τ, hτ, hτX⟩ := h
  refine exists_isControlMeasure_of_isPreLocalizingSequence hτ.toIsPreLocalizingSequence
    (fun n ↦ hτX n T) fun n ω hT t ht ↦ ?_
  rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 ht).trans hT.le),
    indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from bot_le.trans_lt hT)]

end Localization

/-! ### Smaller filtrations and other measures -/

/-- **Smaller filtrations** (Stricker): an integrator stays one for every smaller filtration to
which it is adapted. -/
theorem IsIntegrator.of_le (hX : IsIntegrator 𝓕 P X) (h : 𝓖 ≤ 𝓕) (ha : StronglyAdapted 𝓖 X) :
    IsIntegrator 𝓖 P X where
  adapted := ha
  cadlag := hX.cadlag
  control T := by
    obtain ⟨ν, hν⟩ := hX.control T
    have hle := predictable_le h
    refine ⟨ν.trim hle, ⟨?_, ?_⟩⟩
    · have := hν.finite
      exact isFiniteMeasure_trim hle
    · intro c ε hε
      obtain ⟨δ, hδ, H⟩ := hν.small c ε hε
      refine ⟨δ, hδ, fun V hV hs ↦ H (simpleLift h V) hV (le_trans (le_of_eq ?_) hs)⟩
      exact (lintegral_trim hle V.isStronglyPredictable.eNorm).symm

/-- **Change of measure**: an integrator for `P` is one for every finite measure `Q ≪ P`, with the
same control measures. Nothing is assumed about the size of `P`. -/
theorem IsIntegrator.of_absolutelyContinuous [IsFiniteMeasure Q] (hX : IsIntegrator 𝓕 P X)
    (h : Q ≪ P) : IsIntegrator 𝓕 Q X where
  adapted := hX.adapted
  cadlag := hX.cadlag
  control T := by
    obtain ⟨ν, hν⟩ := hX.control T
    refine ⟨ν, hν.finite, fun c ε hε ↦ ?_⟩
    obtain ⟨η, hη, hQ⟩ := exists_forall_measure_le_of_absolutelyContinuous h hε
    obtain ⟨δ, hδ, hV⟩ := hν.small c (min ε η) (lt_min hε hη)
    exact ⟨δ, hδ, fun V hb hVδ ↦ hQ _ ((measure_mono fun ω hω ↦ (min_le_left ε η).trans
      (show ε ≤ _ from hω)).trans ((hV V hb hVδ).trans (min_le_right _ _)))⟩

/-! ### Boundedness in probability -/

/-- **Boundedness in probability**: the integrals of the simple processes with `|V| ≤ 1` are
uniformly bounded in probability. -/
theorem IsIntegrator.exists_forall_measure_le (hX : IsIntegrator 𝓕 P X) (T : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ R : ℝ≥0, ∀ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ 1) →
      P {ω | R ≤ supUpTo T (simpleInt V X) ω} ≤ ε := by
  obtain ⟨ν, hν⟩ := hX.control T
  have := hν.finite
  obtain ⟨δ, hδ, H⟩ := hν.small 1 (min ε 1) (lt_min hε one_pos)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (measure_ne_top ν univ) hδ.ne')
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  refine ⟨n + 1, fun V hV ↦ ?_⟩
  have hr : ‖((n : ℝ) + 1)⁻¹‖ₑ = ((n : ℝ≥0∞) + 1)⁻¹ := by
    rw [eNorm_inv hn0.ne', Real.eNorm_of_nonneg hn0.le,
      ENNReal.ofReal_add (by positivity) one_pos.le, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have h1 : ∀ t ω, |(((n : ℝ) + 1)⁻¹ • V) t ω| ≤ 1 := fun t ω ↦ by
    rw [SimpleProcess.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hn0)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by simp))).trans (hV t ω)
  have h2 : ∫⁻ z, ‖(((n : ℝ) + 1)⁻¹ • V) z.1 z.2‖ₑ ∂ν ≤ δ := by
    calc ∫⁻ z, ‖(((n : ℝ) + 1)⁻¹ • V) z.1 z.2‖ₑ ∂ν ≤ ∫⁻ _, ((n : ℝ≥0∞) + 1)⁻¹ ∂ν := by
          refine lintegral_mono fun z ↦ ?_
          rw [SimpleProcess.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, eNorm_mul, hr]
          refine mul_le_of_le_one_right' ?_
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_one.2 (hV _ _)
      _ = ν univ / (n + 1) := by rw [lintegral_const, mul_comm, div_eq_mul_inv]
      _ ≤ δ := by
          refine ENNReal.div_le_of_le_mul' ?_
          exact (ENNReal.div_le_iff_le_mul (.inl hδ.ne') (.inr (by simp))).1
            (hn.le.trans le_self_add)
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((H _ h1 h2).trans (min_le_left _ _))
  have hω' : (n : ℝ≥0∞) + 1 ≤ supUpTo T (simpleInt V X) ω := by simpa using hω
  have e : simpleInt (((n : ℝ) + 1)⁻¹ • V) X = ((n : ℝ) + 1)⁻¹ • simpleInt V X :=
    SimpleProcess.integral_smul_left _ _ _
  change min ε 1 ≤ supUpTo T (simpleInt (((n : ℝ) + 1)⁻¹ • V) X) ω
  rw [e, supUpTo_smul, hr]
  refine (min_le_right _ _).trans ?_
  calc (1 : ℝ≥0∞) = ((n : ℝ≥0∞) + 1)⁻¹ * (n + 1) :=
        (ENNReal.inv_mul_cancel (by simp) (by simp)).symm
    _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ * supUpTo T (simpleInt V X) ω := by gcongr

end MathFinLib
