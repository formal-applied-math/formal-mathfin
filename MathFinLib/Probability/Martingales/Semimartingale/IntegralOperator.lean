/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.Integrator

/-!
# The stochastic integral against an integrator

An **integral operator** for `X` is a map `H ↦ ∫ H dX` on the locally bounded predictable processes,
with adapted càdlàg values, which is linear, equals the elementary integral on simple integrands and
is continuous under dominated convergence (`IsIntegralOperator`). For a finite measure and a
complete filtration every integrator has one, and any two agree up to indistinguishability.

* **Bounded integrands.** For bounded predictable `H` take simple `Vₙ` with a common bound and
  `∫ |Vₙ - H| dν → 0`, where `ν` is a control measure. By the control inequality the integrals
  `∫ Vₙ dX` form a Cauchy sequence uniformly on bounded time intervals in probability, and `∫ H dX`
  is the limit. The control inequality passes to the limit and gives bounded convergence.
* **Stopping.** Simple processes approximate the interval `(0, τ]` for each stopping time `τ`. So
  the integral of `H` on `(0, τ]` is the integral of `H` stopped at `τ`.
* **Locally bounded integrands.** Cut `H` off at the levels `-m` and `m`. Up to a time until which
  `|H| ≤ c`, the integrals do not change for `m ≥ c`, so they converge.

BrownianMotion has a predicate for the same idea, `ProbabilityTheory.IsStochasticIntegral`. It
describes the integral up to one fixed time: a map from processes to random variables, on a domain
which may be chosen, with dominated convergence in measure. `IsIntegralOperator` describes the
integral as a process, for all locally bounded predictable integrands: its values are adapted and
càdlàg, and dominated convergence is uniform on bounded time intervals in probability. Stopping the
integral, integrating against an integral and the jumps of an integral need the process. For a
finite measure and a complete filtration an integral operator gives, at each time, an integral in
BrownianMotion's sense (`IsIntegralOperator.isStochasticIntegral` in `Semimartingale/Integral`).

## Main definitions

* `IsIntegralOperator`: what an integral `H ↦ ∫ H dX` satisfies.
* `IsBoundedIntegralOperator`: the same for bounded integrands.
* `cutIoc`: an integrand on the stochastic interval `(0, τ]`, and `0` elsewhere.
* `stochInt`: the integral as a function of the integrand. It is `0` for an integrand which is not
  predictable or not locally bounded, and when `X` has no integral operator.

## Main results

* `IsIntegrator.exists_isIntegralOperator`, `isIntegralOperator_stochInt`: existence.
* `IsIntegralOperator.ae_eq`: uniqueness.
* `IsIntegralOperator.stoppedProcess_ae_eq`: stopping the integral cuts the integrand.
* `IsIntegralOperator.ae_eq_of_indistinguishable`: the integral does not see a null event.
* `IsIntegralOperator.isIntegrator`: `∫ H dX` is again an integrator.
* `IsIntegralOperator.exists_forall_measure_le`: the integrals of predictable `H` with `|H| ≤ 1` are
  bounded in probability.
* `IsIntegralOperator.add`, `IsIntegralOperator.iff_of_sub_zero`, `IsIntegralOperator.assoc`: sums
  of integrators, the integral sees only the increments of the integrator, and
  `∫ K d(∫ H dX) = ∫ K H dX`.
* `IsIntegralOperator.of_absolutelyContinuous`: an integral operator is one for every finite measure
  with the same null sets.

## References

* [K. Bichteler, *Stochastic Integration and Lᵖ-Theory of Semimartingales*][Bichteler1981]
* [M. Métivier and J. Pellaumail, *Mesures stochastiques à valeurs dans des espaces
  L⁰*][MetivierPellaumail1977]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II

## Tags

stochastic integral, integrator, control measure, dominated convergence, locally bounded, stopping,
predictable process, change of measure, MSC 60H05, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X Y Z : ℝ≥0 → Ω → ℝ} {H G K : ℝ≥0 × Ω → ℝ} {T : ℝ≥0} {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
  {τ : Ω → WithTop ℝ≥0}

/-! ### Integral operators -/

/-- What an integral `H ↦ ∫ H dX` on the locally bounded predictable processes must satisfy. -/
structure IsIntegralOperator (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop where
  adapted : ∀ H, StronglyMeasurable[𝓕.predictable] H → IsLocallyBounded 𝓕 P H →
    StronglyAdapted 𝓕 (I H)
  cadlag : ∀ H, StronglyMeasurable[𝓕.predictable] H → IsLocallyBounded 𝓕 P H →
    ∀ ω, IsCadlag (I H · ω)
  simple : ∀ V : SimpleProcess ℝ 𝓕, ∀ᵐ ω ∂P, ∀ t, I (Function.uncurry ⇑V) t ω = simpleInt V X t ω
  add_smul : ∀ (a : ℝ) (H G : ℝ≥0 × Ω → ℝ), StronglyMeasurable[𝓕.predictable] H →
    IsLocallyBounded 𝓕 P H → StronglyMeasurable[𝓕.predictable] G → IsLocallyBounded 𝓕 P G →
    ∀ᵐ ω ∂P, ∀ t, I (H + a • G) t ω = I H t ω + a * I G t ω
  /-- Dominated convergence. -/
  tendsto : ∀ (Hn : ℕ → ℝ≥0 × Ω → ℝ) (H K : ℝ≥0 × Ω → ℝ),
    (∀ n, StronglyMeasurable[𝓕.predictable] (Hn n)) → StronglyMeasurable[𝓕.predictable] H →
    IsLocallyBounded 𝓕 P K → (∀ n z, |Hn n z| ≤ K z) →
    (∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) → TendstoUcp P (fun n ↦ I (Hn n)) atTop (I H)

/-- An integral operator is odd: `∫ (-H) dX = -∫ H dX`. -/
theorem IsIntegralOperator.neg_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, I ((-1 : ℝ) • H) t ω = -I H t ω := by
  have e : (-1 : ℝ) • H + (1 : ℝ) • H = H + (-1 : ℝ) • H := by module
  filter_upwards [hI.add_smul (-1) H H hH hb hH hb,
    hI.add_smul 1 _ H (hH.const_smul (-1)) (hb.const_mul (-1)) hH hb] with ω h1 h2 t
  have h3 := h2 t
  rw [e, h1 t] at h3
  linarith

/-! ### Bounded integrands -/

/-- The part of `IsIntegralOperator` that speaks of bounded integrands only. -/
structure IsBoundedIntegralOperator (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop where
  adapted : ∀ H, StronglyMeasurable[𝓕.predictable] H → (∃ c, ∀ z, |H z| ≤ c) →
    StronglyAdapted 𝓕 (I H)
  cadlag : ∀ H, StronglyMeasurable[𝓕.predictable] H → (∃ c, ∀ z, |H z| ≤ c) →
    ∀ ω, IsCadlag (I H · ω)
  simple : ∀ V : SimpleProcess ℝ 𝓕, ∀ᵐ ω ∂P, ∀ t, I (Function.uncurry ⇑V) t ω = simpleInt V X t ω
  add_smul : ∀ (a : ℝ) (H G : ℝ≥0 × Ω → ℝ), StronglyMeasurable[𝓕.predictable] H →
    (∃ c, ∀ z, |H z| ≤ c) → StronglyMeasurable[𝓕.predictable] G → (∃ c, ∀ z, |G z| ≤ c) →
    ∀ᵐ ω ∂P, ∀ t, I (H + a • G) t ω = I H t ω + a * I G t ω
  /-- Bounded convergence. -/
  tendsto : ∀ (Hn : ℕ → ℝ≥0 × Ω → ℝ) (H : ℝ≥0 × Ω → ℝ) (c : ℝ),
    (∀ n, StronglyMeasurable[𝓕.predictable] (Hn n)) → StronglyMeasurable[𝓕.predictable] H →
    (∀ n z, |Hn n z| ≤ c) → (∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) →
    TendstoUcp P (fun n ↦ I (Hn n)) atTop (I H)

theorem IsIntegralOperator.isBoundedIntegralOperator (hI : IsIntegralOperator 𝓕 P X I) :
    IsBoundedIntegralOperator 𝓕 P X I where
  adapted H hH := fun ⟨_, hc⟩ ↦ hI.adapted H hH (isLocallyBounded_of_bounded hc)
  cadlag H hH := fun ⟨_, hc⟩ ↦ hI.cadlag H hH (isLocallyBounded_of_bounded hc)
  simple := hI.simple
  add_smul a H G hH := fun ⟨_, hc⟩ hG ⟨_, hc'⟩ ↦ hI.add_smul a H G hH
    (isLocallyBounded_of_bounded hc) hG (isLocallyBounded_of_bounded hc')
  tendsto Hn H c hHn hH hc := hI.tendsto Hn H (fun _ ↦ |c|) hHn hH
    (isLocallyBounded_of_bounded (c := |c|) fun _ ↦ (abs_abs c).le)
    fun n z ↦ (hc n z).trans (le_abs_self c)

/-! ### Approximation by simple integrands -/

/-- A sum bound for the mean of a nonnegative function under a measure on the predictable
σ-algebra. -/
theorem lintegral_predictable_le_add (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable)
    {f g h : ℝ≥0 × Ω → ℝ≥0∞} (hg : Measurable[𝓕.predictable] g) (hfg : ∀ z, f z ≤ g z + h z) :
    ∫⁻ z, f z ∂ν ≤ ∫⁻ z, g z ∂ν + ∫⁻ z, h z ∂ν := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact (lintegral_mono hfg).trans (lintegral_add_left hg _).le

theorem measurable_enorm_simpleProcess_sub (V : SimpleProcess ℝ 𝓕)
    (hH : StronglyMeasurable[𝓕.predictable] H) :
    Measurable[𝓕.predictable] fun z : ℝ≥0 × Ω ↦ ‖V z.1 z.2 - H z‖ₑ := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact (V.isStronglyPredictable.measurable.sub hH.measurable).eNorm

theorem lintegral_simpleProcess_sub_le (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable)
    (hH : StronglyMeasurable[𝓕.predictable] H) (V W : SimpleProcess ℝ 𝓕) :
    ∫⁻ z, ‖(V - W) z.1 z.2‖ₑ ∂ν
      ≤ ∫⁻ z, ‖V z.1 z.2 - H z‖ₑ ∂ν + ∫⁻ z, ‖W z.1 z.2 - H z‖ₑ ∂ν := by
  refine lintegral_predictable_le_add ν (measurable_enorm_simpleProcess_sub V hH) fun z ↦ ?_
  rw [SimpleProcess.coe_sub, Pi.sub_apply, Pi.sub_apply, ← sub_sub_sub_cancel_right _ _ (H z)]
  exact eNorm_sub_le

/-- A predictable process with values in `[-c, c]` is the limit in the mean of simple processes
with values in `[-c, c]`. -/
theorem exists_seq_simpleProcess (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable) [IsFiniteMeasure ν]
    (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ} (hc : ∀ z, |H z| ≤ c) :
    ∃ V : ℕ → SimpleProcess ℝ 𝓕, (∀ n t ω, |V n t ω| ≤ c) ∧
      Tendsto (fun n ↦ ∫⁻ z, ‖V n z.1 z.2 - H z‖ₑ ∂ν) atTop (𝓝 0) := by
  choose V hVc hV using fun n : ℕ ↦ exists_simpleProcess_lintegral_sub_le ν hH hc
    (ε := 2⁻¹ ^ n) (ENNReal.pow_pos (by simp) n)
  exact ⟨V, hVc, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))
    (fun _ ↦ zero_le) hV⟩

/-- Two families of simple integrands with common bounds and the same limit in the mean of a
control measure have integrals which differ little. -/
theorem IsControlMeasure.eventually_simpleInt_sub_le {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable}
    (hν : IsControlMeasure 𝓕 P X T ν) (hH : StronglyMeasurable[𝓕.predictable] H) {ι : Type*}
    {l : Filter ι} {U W : ι → SimpleProcess ℝ 𝓕} {a b : ℝ} (hU : ∀ i t ω, |U i t ω| ≤ a)
    (hW : ∀ i t ω, |W i t ω| ≤ b)
    (hU0 : Tendsto (fun i ↦ ∫⁻ z, ‖U i z.1 z.2 - H z‖ₑ ∂ν) l (𝓝 0))
    (hW0 : Tendsto (fun i ↦ ∫⁻ z, ‖W i z.1 z.2 - H z‖ₑ ∂ν) l (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ i in l, P {ω | ε ≤ supUpTo T (simpleInt (U i) X - simpleInt (W i) X) ω} ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := hν.small (a + b) ε hε
  have h0 := hU0.add hW0
  rw [add_zero] at h0
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h0 δ hδ] with i hi
  have h1 := h (U i - W i) (fun t ω ↦ by
    rw [SimpleProcess.coe_sub]
    exact (abs_sub _ _).trans (add_le_add (hU i t ω) (hW i t ω)))
    ((lintegral_simpleProcess_sub_le ν hH _ _).trans hi)
  rwa [simpleInt, SimpleProcess.integral_sub_left] at h1

/-- **The integral of a bounded predictable process against an integrator**: one adapted càdlàg
process is the limit of `∫ Vₙ dX` for every sequence of simple `Vₙ` with a common bound which tends
to `H` in the mean of the control measure. -/
theorem IsIntegrator.exists_tendstoUcp [𝓕.IsComplete P] (hX : IsIntegrator 𝓕 P X)
    {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} (hν : ∀ T, IsControlMeasure 𝓕 P X T ν)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : ∃ c, ∀ z, |H z| ≤ c) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∀ (V : ℕ → SimpleProcess ℝ 𝓕) (c : ℝ), (∀ n t ω, |V n t ω| ≤ c) →
        Tendsto (fun n ↦ ∫⁻ z, ‖V n z.1 z.2 - H z‖ₑ ∂ν) atTop (𝓝 0) →
        TendstoUcp P (fun n ↦ simpleInt (V n) X) atTop Y := by
  obtain ⟨c, hc⟩ := hb
  have := (hν 0).finite
  obtain ⟨V, hVc, hV0⟩ := exists_seq_simpleProcess ν hH hc
  obtain ⟨Y, hYa, hYc, hY⟩ := exists_tendstoUcp_of_cauchy (P := P)
    (fun n ↦ stronglyAdapted_simpleInt (V n) hX.adapted)
    (fun n ω ↦ isCadlag_simpleInt (V n) (hX.cadlag ω)) fun T ε hε ↦ by
      have h := (hν T).eventually_simpleInt_sub_le hH (l := atTop ×ˢ atTop)
        (U := fun p : ℕ × ℕ ↦ V p.1) (W := fun p ↦ V p.2) (fun p ↦ hVc p.1) (fun p ↦ hVc p.2)
        (hV0.comp tendsto_fst) (hV0.comp tendsto_snd) hε
      rw [prod_atTop_atTop_eq, eventually_atTop] at h
      obtain ⟨⟨a, b⟩, hab⟩ := h
      exact ⟨max a b, fun m hm n hn ↦ hab (m, n)
        ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩⟩
  refine ⟨Y, hYa, hYc, fun W b hW hW0 ↦ ?_⟩
  have h1 : TendstoUcp P (fun n ↦ simpleInt (W n) X - simpleInt (V n) X) atTop 0 :=
    tendstoUcp_of_eventually_le fun T ε hε ↦ by
      simpa only [sub_zero] using (hν T).eventually_simpleInt_sub_le hH hW hVc hW0 hV0 hε
  have h2 := h1.add hY
  simpa only [sub_add_cancel, zero_add] using h2

/-- The inequality of a control measure passes from simple integrands to the bounded predictable
ones whose integrals are approximated by integrals of simple processes. -/
theorem IsControlMeasure.exists_forall_measure_le {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable}
    (hν : IsControlMeasure 𝓕 P X T ν) {c : ℝ}
    (h : ∀ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G → (∀ z, |G z| ≤ c) →
      ∀ V : ℕ → SimpleProcess ℝ 𝓕, (∀ n t ω, |V n t ω| ≤ c) →
        Tendsto (fun n ↦ ∫⁻ z, ‖V n z.1 z.2 - G z‖ₑ ∂ν) atTop (𝓝 0) →
        TendstoUcp P (fun n ↦ simpleInt (V n) X) atTop (I G)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G →
      (∀ z, |G z| ≤ c) → ∫⁻ z, ‖G z‖ₑ ∂ν ≤ δ → P {ω | ε ≤ supUpTo T (I G) ω} ≤ ε := by
  have := hν.finite
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, h1⟩ := hν.small c (ε / 2) hε2
  have hδ2 := ENNReal.half_pos hδ.ne'
  refine ⟨δ / 2, hδ2, fun G hG hc hGδ ↦ ?_⟩
  obtain ⟨V, hV, hV0⟩ := exists_seq_simpleProcess ν hG hc
  obtain ⟨n, hn, hn'⟩ := (((h G hG hc V hV hV0).eventually_le T hε2 hε2).and
    (ENNReal.tendsto_nhds_zero.1 hV0 (δ / 2) hδ2)).exists
  have h3 : ∫⁻ z, ‖V n z.1 z.2‖ₑ ∂ν ≤ δ := by
    refine (lintegral_predictable_le_add ν (measurable_enorm_simpleProcess_sub (V n) hG)
      fun z ↦ ?_).trans ((add_le_add hn' hGδ).trans_eq (ENNReal.add_halves δ))
    have h := eNorm_add_le (V n z.1 z.2 - G z) (G z)
    rwa [sub_add_cancel] at h
  rw [← sub_add_cancel (I G) (simpleInt (V n) X)]
  refine (measure_le_add_supUpTo_le T _ _ ε).trans ((add_le_add ?_
    (h1 (V n) (hV n) h3)).trans_eq (ENNReal.add_halves ε))
  simpa only [supUpTo_sub_comm _ (I G)] using hn

/-- **An integrator has an integral of all bounded predictable processes**, if the filtration is
complete. -/
theorem IsIntegrator.exists_isBoundedIntegralOperator [𝓕.IsComplete P]
    (hX : IsIntegrator 𝓕 P X) : ∃ I, IsBoundedIntegralOperator 𝓕 P X I := by
  obtain ⟨ν, hν⟩ := hX.exists_control
  have hf := (hν 0).finite
  choose! I hIa hIc hI using fun H (h : StronglyMeasurable[𝓕.predictable] H ∧ ∃ c, ∀ z, |H z| ≤ c) ↦
    hX.exists_tendstoUcp hν h.1 h.2
  have hadd (a : ℝ) (H G : ℝ≥0 × Ω → ℝ) (hH : StronglyMeasurable[𝓕.predictable] H)
      (hHb : ∃ c, ∀ z, |H z| ≤ c) (hG : StronglyMeasurable[𝓕.predictable] G)
      (hGb : ∃ c, ∀ z, |G z| ≤ c) : ∀ᵐ ω ∂P, ∀ t, I (H + a • G) t ω = I H t ω + a * I G t ω := by
    obtain ⟨c, hc⟩ := hHb
    obtain ⟨c', hc'⟩ := hGb
    obtain ⟨V, hV, hV0⟩ := exists_seq_simpleProcess ν hH hc
    obtain ⟨W, hW, hW0⟩ := exists_seq_simpleProcess ν hG hc'
    have hsum {x y : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c') : |x + a * y| ≤ c + |a| * c' := by
      refine (abs_add_le _ _).trans (add_le_add hx ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg a)
    have h0 : Tendsto (fun n ↦ ∫⁻ z, ‖(V n + a • W n) z.1 z.2 - (H + a • G) z‖ₑ ∂ν) atTop
        (𝓝 0) := by
      have h1 := hV0.add (ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) hW0 (.inr eNorm_ne_top))
      rw [mul_zero, add_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
        fun n ↦ ?_
      dsimp only
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_predictable_le_add ν (measurable_enorm_simpleProcess_sub (V n) hH)
        fun z ↦ ?_
      have e : (V n + a • W n) z.1 z.2 - (H + a • G) z
          = (V n z.1 z.2 - H z) + a * (W n z.1 z.2 - G z) := by
        simp only [SimpleProcess.coe_add, SimpleProcess.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      rw [e, ← eNorm_mul]
      exact eNorm_add_le _ _
    have h1 := hI _ ⟨hH.add (hG.const_smul a), _, fun z ↦ hsum (hc z) (hc' z)⟩
      (fun n ↦ V n + a • W n) _ (fun n t ω ↦ by
        rw [SimpleProcess.coe_add, SimpleProcess.coe_smul]
        exact hsum (hV n t ω) (hW n t ω)) h0
    have h2 := (hI _ ⟨hH, c, hc⟩ V c hV hV0).add ((hI _ ⟨hG, c', hc'⟩ W c' hW hW0).const_smul a)
    refine h1.ae_eq (h2.congr (fun n ↦ .of_forall fun ω t ↦ ?_) (.of_forall fun ω t ↦ rfl))
    simp only [simpleInt, SimpleProcess.integral_add_left, SimpleProcess.integral_smul_left]
  refine ⟨I, fun H hH hb ↦ hIa H ⟨hH, hb⟩, fun H hH hb ↦ hIc H ⟨hH, hb⟩, fun V ↦ ?_, hadd,
    fun Hn H c hHn hH hc hlim ↦ tendstoUcp_of_eventually_le fun T ε hε ↦ ?_⟩
  · obtain ⟨c, hc⟩ := V.coe_bounded
    exact (hI _ ⟨V.isStronglyPredictable, c, fun z ↦ hc z.1 z.2⟩ (fun _ ↦ V) c
      (fun _ ↦ hc) (by simp [Function.uncurry])).ae_eq (tendstoUcp_const _)
  · -- bounded convergence for the control measure
    have hHc (z : ℝ≥0 × Ω) : |H z| ≤ c := le_of_tendsto' (hlim z).abs fun n ↦ hc n z
    have hD (n : ℕ) (z : ℝ≥0 × Ω) : (Hn n + (-1 : ℝ) • H) z = Hn n z - H z := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hDc (n : ℕ) (z : ℝ≥0 × Ω) : |(Hn n + (-1 : ℝ) • H) z| ≤ c + c := by
      rw [hD]
      exact (abs_sub _ _).trans (add_le_add (hc n z) (hHc z))
    have hDm (n : ℕ) : StronglyMeasurable[𝓕.predictable] (Hn n + (-1 : ℝ) • H) :=
      (hHn n).add (hH.const_smul (-1 : ℝ))
    obtain ⟨δ, hδ, h1⟩ := (hν T).exists_forall_measure_le (c := c + c)
      (fun G hG hc V hV hV0 ↦ hI G ⟨hG, _, hc⟩ V _ hV hV0) hε
    have h2 := tendsto_lintegral_enorm_of_bounded ν
      (fun n ↦ (hDm n).aestronglyMeasurable) hDc fun z ↦ by
      simpa only [hD, sub_self] using (hlim z).sub_const (H z)
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 δ hδ] with n hn
    refine (measure_mono_ae ?_).trans (h1 _ (hDm n) (hDc n) hn)
    filter_upwards [hadd (-1) (Hn n) H (hHn n) ⟨c, hc n⟩ hH ⟨c, hHc⟩] with ω h3 h4
    refine (show ε ≤ _ from h4).trans_eq ?_
    simp only [supUpTo, h3, Pi.sub_apply, neg_mul, one_mul, sub_eq_add_neg]

/-! ### Every integral is a limit of elementary integrals -/

/-- **Convergence in the mean of a control measure is enough**: if simple `Vₙ` with a common bound
tend to `H` in the mean of a measure which controls `X`, then `∫ Vₙ dX` tends to `I H` for every
integral `I` of the bounded predictable processes against `X`. -/
theorem IsBoundedIntegralOperator.tendstoUcp_simpleInt (hI : IsBoundedIntegralOperator 𝓕 P X I)
    {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} (hν : ∀ T, IsControlMeasure 𝓕 P X T ν)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : ∃ c, ∀ z, |H z| ≤ c)
    {V : ℕ → SimpleProcess ℝ 𝓕} {c : ℝ} (hV : ∀ n t ω, |V n t ω| ≤ c)
    (hV0 : Tendsto (fun n ↦ ∫⁻ z, ‖V n z.1 z.2 - H z‖ₑ ∂ν) atTop (𝓝 0)) :
    TendstoUcp P (fun n ↦ simpleInt (V n) X) atTop (I H) := by
  have := (hν 0).finite
  refine predictable_induction_of_bounded (𝓕 := 𝓕) (C := fun H ↦ ∀ (V : ℕ → SimpleProcess ℝ 𝓕) c,
      (∀ n t ω, |V n t ω| ≤ c) →
      Tendsto (fun n ↦ ∫⁻ z, ‖V n z.1 z.2 - H z‖ₑ ∂ν) atTop (𝓝 0) →
      TendstoUcp P (fun n ↦ simpleInt (V n) X) atTop (I H))
    (fun W V c hV hV0 ↦ ?_) (fun a H G hH hHb hG hGb h1 h2 V c hV hV0 ↦ ?_)
    (fun Hn H b hHn hH hb hlim h V c hV hV0 ↦ ?_) hH hb V c hV hV0
  · obtain ⟨C, hC⟩ := W.coe_bounded
    refine TendstoUcp.congr (Y := simpleInt W X) (tendstoUcp_of_eventually_le fun T ε hε ↦
      (hν T).eventually_simpleInt_sub_le W.isStronglyPredictable (W := fun _ ↦ W) hV (fun _ ↦ hC)
        hV0 (by simp [Function.uncurry]) hε) (fun _ ↦ .of_forall fun _ _ ↦ rfl) ?_
    filter_upwards [hI.simple W] with ω h t using (h t).symm
  · obtain ⟨c', hc'⟩ := id hGb
    obtain ⟨W, hW, hW0⟩ := exists_seq_simpleProcess ν hG hc'
    have h3 := (h1 (fun n ↦ V n - a • W n) (c + |a| * c') (fun n t ω ↦ ?_) ?_).add
      ((h2 W c' hW hW0).const_smul a)
    · refine h3.congr (fun n ↦ .of_forall fun ω t ↦ ?_) ?_
      · simp only [simpleInt, SimpleProcess.integral_sub_left, SimpleProcess.integral_smul_left,
          sub_add_cancel]
      · filter_upwards [hI.add_smul a H G hH hHb hG hGb] with ω h t using (h t).symm
    · rw [SimpleProcess.coe_sub, SimpleProcess.coe_smul]
      refine (abs_sub _ _).trans (add_le_add (hV n t ω) ?_)
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hW n t ω) (abs_nonneg a)
    · have h4 := hV0.add (ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) hW0 (.inr eNorm_ne_top))
      rw [mul_zero, add_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
        fun n ↦ ?_
      dsimp only
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_predictable_le_add ν (measurable_enorm_simpleProcess_sub (V n)
        (hH.add (hG.const_smul a))) fun z ↦ ?_
      have e : (V n - a • W n) z.1 z.2 - H z
          = (V n z.1 z.2 - (H + a • G) z) - a * (W n z.1 z.2 - G z) := by
        simp only [SimpleProcess.coe_sub, SimpleProcess.coe_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [e, ← eNorm_mul]
      exact eNorm_sub_le
  · refine tendstoUcp_of_eventually_le fun T ε hε ↦ ?_
    have hε2 := ENNReal.half_pos hε.ne'
    have hε4 := ENNReal.half_pos hε2.ne'
    obtain ⟨δ, hδ, hs⟩ := (hν T).small (c + b) (ε / 2) hε2
    have hδ2 := ENNReal.half_pos hδ.ne'
    have hδ4 := ENNReal.half_pos hδ2.ne'
    -- one `Hₙ` close to `H`, and one simple `U` close to this `Hₙ`
    have h1 := tendsto_lintegral_enorm_of_bounded ν (D := fun n z ↦ Hn n z - H z) (c := b + b)
      (fun n ↦ ((hHn n).sub hH).aestronglyMeasurable) (fun n z ↦ (abs_sub _ _).trans
        (add_le_add (hb n z) (le_of_tendsto' (hlim z).abs fun n ↦ hb n z))) fun z ↦ by
      simpa only [sub_self] using (hlim z).sub_const (H z)
    obtain ⟨n, hn, hn'⟩ := (((hI.tendsto Hn H b hHn hH hb hlim).eventually_le T hε4 hε4).and
      (ENNReal.tendsto_nhds_zero.1 h1 _ hδ4)).exists
    obtain ⟨U, hU, hU0⟩ := exists_seq_simpleProcess ν (hHn n) (hb n)
    obtain ⟨k, hk, hk'⟩ := (((h n U b hU hU0).eventually_le T hε4 hε4).and
      (ENNReal.tendsto_nhds_zero.1 hU0 _ hδ4)).exists
    have hUH : ∫⁻ z, ‖U k z.1 z.2 - H z‖ₑ ∂ν ≤ δ / 2 := by
      refine (lintegral_predictable_le_add ν (measurable_enorm_simpleProcess_sub (U k) (hHn n))
        fun z ↦ ?_).trans ((add_le_add hk' hn').trans_eq (ENNReal.add_halves _))
      rw [← sub_add_sub_cancel (U k z.1 z.2) (Hn n z) (H z)]
      exact eNorm_add_le _ _
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hV0 _ hδ2] with m hm
    have h2 := hs (V m - U k) (fun t ω ↦ by
      rw [SimpleProcess.coe_sub]
      exact (abs_sub _ _).trans (add_le_add (hV m t ω) (hU k t ω)))
      ((lintegral_simpleProcess_sub_le ν hH _ _).trans
        ((add_le_add hm hUH).trans_eq (ENNReal.add_halves δ)))
    rw [simpleInt, SimpleProcess.integral_sub_left] at h2
    rw [← sub_add_sub_cancel (simpleInt (V m) X) (simpleInt (U k) X) (I H)]
    refine (measure_le_add_supUpTo_le T _ _ ε).trans ((add_le_add h2 ?_).trans_eq
      (ENNReal.add_halves ε))
    rw [← sub_add_sub_cancel (simpleInt (U k) X) (I (Hn n)) (I H)]
    exact (measure_le_add_supUpTo_le T _ _ _).trans ((add_le_add hk hn).trans_eq
      (ENNReal.add_halves _))

/-- **A control measure of `X` controls every integral against `X`**, for bounded predictable
integrands. -/
theorem IsBoundedIntegralOperator.exists_forall_measure_le (hI : IsBoundedIntegralOperator 𝓕 P X I)
    {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} (hν : ∀ T, IsControlMeasure 𝓕 P X T ν) (T : ℝ≥0)
    (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G →
      (∀ z, |G z| ≤ c) → ∫⁻ z, ‖G z‖ₑ ∂ν ≤ δ → P {ω | ε ≤ supUpTo T (I G) ω} ≤ ε :=
  (hν T).exists_forall_measure_le (fun _ hG hc _ hV hV0 ↦
    hI.tendstoUcp_simpleInt hν hG ⟨c, hc⟩ hV hV0) hε

/-! ### The interval `(0, τ]` -/

/-- The points of an increasing sequence below `a` are the first ones. -/
theorem exists_forall_lt_iff_lt {t : ℕ → ℝ≥0} (ht : Monotone t) (a : WithTop ℝ≥0) (N : ℕ) :
    ∃ m ≤ N, ∀ i < N, (t i : WithTop ℝ≥0) < a ↔ i < m := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨m, hm, h⟩ := ih
    by_cases hN : (t N : WithTop ℝ≥0) < a
    · exact ⟨N + 1, le_rfl, fun i hi ↦ iff_of_true
        ((WithTop.coe_le_coe.2 (ht (Nat.lt_succ_iff.1 hi))).trans_lt hN) hi⟩
    · refine ⟨m, hm.trans N.le_succ, fun i hi ↦ ?_⟩
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h1 | rfl
      · exact h i h1
      · exact iff_of_false hN hm.not_gt

/-- **Simple processes which approximate `(0, τ]`**: `Uₙ` is the indicator of `(0, σₙ]`, and
`σₙ ∧ u` tends to `τ ∧ u` from above for every time `u`. The integral of `Uₙ` against any process
`Z` up to the time `u` is `Z(σₙ ∧ u) - Z(0)`. -/
theorem exists_simpleProcess_Ioc (hτ : IsStoppingTime 𝓕 τ) :
    ∃ (U : ℕ → SimpleProcess ℝ 𝓕) (σ : ℕ → Ω → ℝ≥0),
      (∀ n s ω, U n s ω = (Ioc 0 (σ n ω)).indicator (fun _ ↦ (1 : ℝ)) s) ∧
      (∀ n (Z : ℝ≥0 → Ω → ℝ) u ω, simpleInt (U n) Z u ω = Z (min (σ n ω) u) ω - Z 0 ω) ∧
      ∀ ω (u : ℝ≥0), Tendsto (fun n ↦ min (σ n ω) u) atTop
        (𝓝[≥] (min (u : WithTop ℝ≥0) (τ ω)).untopA) := by
  set t : ℕ → ℕ → ℝ≥0 := fun n i ↦ i / 2 ^ n with ht
  have htm (n : ℕ) : Monotone (t n) := fun i j h ↦ by
    simp only [ht]
    gcongr
  have ht0 (n : ℕ) : t n 0 = 0 := by simp [ht]
  have htN (n : ℕ) : t n (n * 2 ^ n) = n := by
    simp [ht]
  have hts (n i : ℕ) : t n (i + 1) = t n i + (2 ^ n)⁻¹ := by
    simp only [ht, Nat.cast_add, Nat.cast_one, add_div, one_div]
  choose m hmN hm using fun n ω ↦ exists_forall_lt_iff_lt (htm n) (τ ω) (n * 2 ^ n)
  have hWm (n i : ℕ) : Measurable[𝓕 (t n i)]
      ({ω | (t n i : WithTop ℝ≥0) < τ ω}.indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator (hτ.measurableSet_gt (t n i))
  choose U hU hUi using fun n ↦ exists_stepProcess (𝓕 := 𝓕) (t n) (htm n)
    (fun i ↦ {ω | (t n i : WithTop ℝ≥0) < τ ω}.indicator fun _ ↦ (1 : ℝ)) (hWm n)
    (fun i ↦ ⟨1, fun ω ↦ by
      by_cases h : ω ∈ {ω | (t n i : WithTop ℝ≥0) < τ ω}
      · rw [indicator_of_mem h, norm_one]
      · rw [indicator_of_notMem h, norm_zero]
        exact zero_le_one⟩) (n * 2 ^ n)
  -- the increments up to `τ` telescope
  have hsum (n : ℕ) (ω : Ω) (y : ℝ≥0 → ℝ) : ∑ i ∈ Finset.range (n * 2 ^ n),
      {ω | (t n i : WithTop ℝ≥0) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) ω
        * (y (t n (i + 1)) - y (t n i)) = y (t n (m n ω)) - y 0 := by
    have h1 := Finset.sum_range_sub (fun i ↦ y (t n i)) (m n ω)
    rw [ht0] at h1
    rw [← h1, ← Finset.sum_subset (Finset.range_subset_range.2 (hmN n ω))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [indicator_of_mem (show ω ∈ {ω | (t n i : WithTop ℝ≥0) < τ ω} from
        (hm n ω i (hi'.trans_le (hmN n ω))).2 hi'), one_mul]
    · intro i hi hi'
      rw [indicator_of_notMem (show ω ∉ {ω | (t n i : WithTop ℝ≥0) < τ ω} from fun h ↦
        hi' (Finset.mem_range.2 ((hm n ω i (Finset.mem_range.1 hi)).1 h))), zero_mul]
  refine ⟨U, fun n ω ↦ t n (m n ω), fun n s ω ↦ ?_, fun n Z u ω ↦ ?_, fun ω u ↦ ?_⟩
  · have h1 := hsum n ω fun r ↦ if s ≤ r then 1 else 0
    have h2 : (Ioc 0 (t n (m n ω))).indicator (fun _ ↦ (1 : ℝ)) s
        = (if s ≤ t n (m n ω) then 1 else 0) - if s ≤ 0 then 1 else 0 := by
      by_cases h0 : s ≤ 0
      · rw [indicator_of_notMem fun h : s ∈ Ioc _ _ ↦ h.1.not_ge h0,
          ite_eq_left (h0.trans zero_le), ite_eq_left h0, sub_self]
      · rw [ite_eq_right h0, sub_zero]
        by_cases h3 : s ≤ t n (m n ω)
        · rw [indicator_of_mem (show s ∈ Ioc 0 _ from ⟨not_le.1 h0, h3⟩), ite_eq_left h3]
        · rw [indicator_of_notMem fun h : s ∈ Ioc _ _ ↦ h3 h.2, ite_eq_right h3]
    rw [hU, h2, ← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h3 : s ≤ t n i
    · rw [indicator_of_notMem fun h : s ∈ Ioc _ _ ↦ h.1.not_ge h3,
        ite_eq_left (h3.trans (htm n i.le_succ)), ite_eq_left h3, sub_self, mul_zero]
    · rw [ite_eq_right h3, sub_zero]
      by_cases h4 : s ≤ t n (i + 1)
      · rw [indicator_of_mem (show s ∈ Ioc _ _ from ⟨not_le.1 h3, h4⟩), ite_eq_left h4, mul_one]
      · rw [indicator_of_notMem fun h : s ∈ Ioc _ _ ↦ h4 h.2, ite_eq_right h4, mul_zero]
  · rw [simpleInt, hUi]
    have h := hsum n ω fun r ↦ Z (min r u) ω
    rwa [min_eq_left (zero_le : 0 ≤ u)] at h
  · have ha := coe_untopA_min u (τ ω)
    set a := (min (u : WithTop ℝ≥0) (τ ω)).untopA with hadef
    have hau : a ≤ u := WithTop.coe_le_coe.1 (ha.trans_le (min_le_left _ _))
    have haτ : (a : WithTop ℝ≥0) ≤ τ ω := ha.trans_le (min_le_right _ _)
    have hlow : ∀ᶠ n : ℕ in atTop, a ≤ min (t n (m n ω)) u := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop u] with n hn
      refine le_min ?_ hau
      rcases (hmN n ω).lt_or_eq with h | h
      · exact WithTop.coe_le_coe.1 (haτ.trans (not_lt.1 fun h' ↦ ((hm n ω _ h).1 h').false))
      · rw [h, htN]
        exact hau.trans hn
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hlow⟩
    have h2 : Tendsto (fun n : ℕ ↦ a + ((2 : ℝ≥0) ^ n)⁻¹) atTop (𝓝 a) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0)⁻¹) zero_le
        (inv_lt_one_of_one_lt₀ one_lt_two)).const_add a
      simpa only [add_zero, inv_pow] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 hlow
      (.of_forall fun n ↦ ?_)
    beta_reduce
    rcases Nat.eq_zero_or_pos (m n ω) with h | h
    · rw [h, ht0]
      exact (min_le_left _ _).trans zero_le
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h
      have h3 : (t n k : WithTop ℝ≥0) < τ ω :=
        (hm n ω k ((Nat.lt_succ_self k).trans_le (hk.symm.trans_le (hmN n ω)))).2
          ((Nat.lt_succ_self k).trans_eq hk.symm)
      have h4 : min (t n k) u ≤ a := by
        rw [← WithTop.coe_le_coe, ha, WithTop.coe_min]
        exact le_min (min_le_right _ _) ((min_le_left _ _).trans h3.le)
      rw [hk, hts]
      rcases le_total (t n k) u with h5 | h5
      · rw [min_eq_left h5] at h4
        exact (min_le_left _ _).trans (by gcongr)
      · rw [min_eq_right h5] at h4
        exact (min_le_right _ _).trans (h4.trans le_self_add)

/-- `H` on the stochastic interval `(0, τ]`, and `0` elsewhere. -/
noncomputable def cutIoc (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 × Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  {z | 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ τ z.2}.indicator H

theorem cutIoc_of_le {t : ℝ≥0} {ω : Ω} (h0 : 0 < t) (h : (t : WithTop ℝ≥0) ≤ τ ω) :
    cutIoc τ H (t, ω) = H (t, ω) :=
  indicator_of_mem (s := {z : ℝ≥0 × Ω | 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ τ z.2}) ⟨h0, h⟩ H

/-- After `τ` the process cut at `τ` is `0`. -/
theorem cutIoc_of_lt {t : ℝ≥0} {ω : Ω} (h : τ ω < t) : cutIoc τ H (t, ω) = 0 :=
  indicator_of_notMem (s := {z : ℝ≥0 × Ω | 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ τ z.2})
    (fun h' ↦ h.not_ge h'.2) H

theorem abs_cutIoc_le (τ : Ω → WithTop ℝ≥0) (H : ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) :
    |cutIoc τ H z| ≤ |H z| :=
  norm_indicator_le_norm_self H z

theorem cutIoc_add_smul (a : ℝ) (H G : ℝ≥0 × Ω → ℝ) :
    cutIoc τ (H + a • G) = cutIoc τ H + a • cutIoc τ G := by
  ext z
  by_cases hz : z ∈ {z : ℝ≥0 × Ω | 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ τ z.2}
  · simp only [cutIoc, Pi.add_apply, Pi.smul_apply, indicator_of_mem hz]
  · simp only [cutIoc, Pi.add_apply, Pi.smul_apply, indicator_of_notMem hz, smul_zero, add_zero]

theorem cutIoc_congr (h : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → H (t, ω) = G (t, ω)) :
    cutIoc τ H = cutIoc τ G :=
  indicator_congr fun z hz ↦ h z.2 z.1 hz.1 hz.2

/-- A process which is at most `c` on `(0, τ]` is bounded once it is cut. -/
theorem abs_cutIoc_le_max {c : ℝ}
    (h : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → |H (t, ω)| ≤ c) (z : ℝ≥0 × Ω) :
    |cutIoc τ H z| ≤ max c 0 := by
  by_cases hz : z ∈ {z : ℝ≥0 × Ω | 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ τ z.2}
  · rw [cutIoc, indicator_of_mem hz]
    exact (h z.2 z.1 hz.1 hz.2).trans (le_max_left _ _)
  · rw [cutIoc, indicator_of_notMem hz, abs_zero]
    exact le_max_right _ _

theorem tendsto_cutIoc {Hn : ℕ → ℝ≥0 × Ω → ℝ} {z : ℝ≥0 × Ω}
    (h : Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) :
    Tendsto (fun n ↦ cutIoc τ (Hn n) z) atTop (𝓝 (cutIoc τ H z)) := by
  by_cases hz : z ∈ {z : ℝ≥0 × Ω | 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ τ z.2}
  · simpa only [cutIoc, indicator_of_mem hz] using h
  · simpa only [cutIoc, indicator_of_notMem hz] using tendsto_const_nhds

/-- If `σₙ ∧ u` tends to `c ∧ u` from above for every `u`, then a given point is, for all large
`n`, in `(0, σₙ]` if and only if it is in `(0, c]`. -/
theorem eventually_mem_Ioc_iff {σ : ℕ → ℝ≥0} {c : WithTop ℝ≥0}
    (h : ∀ u : ℝ≥0, Tendsto (fun n ↦ min (σ n) u) atTop (𝓝[≥] (min (u : WithTop ℝ≥0) c).untopA))
    (s : ℝ≥0) :
    ∀ᶠ n in atTop, (s ∈ Ioc 0 (σ n) ↔ 0 < s ∧ (s : WithTop ℝ≥0) ≤ c) := by
  have ha := coe_untopA_min s c
  by_cases hs : (s : WithTop ℝ≥0) ≤ c
  · filter_upwards [(h s).eventually self_mem_nhdsWithin] with n hn
    rw [min_eq_left hs] at hn
    have h1 : s ≤ σ n := (le_min_iff.1 (mem_Ici.1 hn)).1
    simp only [mem_Ioc, h1, hs, and_true]
  · have h2 : (min (s : WithTop ℝ≥0) c).untopA < s := by
      rw [← WithTop.coe_lt_coe, ha]
      exact (min_le_right _ _).trans_lt (not_le.1 hs)
    filter_upwards [((h s).mono_right nhdsWithin_le_nhds).eventually_lt_const h2] with n hn
    have h1 : ¬ s ≤ σ n := fun h' ↦ hn.ne (min_eq_right h')
    simp only [mem_Ioc, h1, hs, and_false]

/-- A predictable process cut at a stopping time is predictable. -/
theorem stronglyMeasurable_cutIoc (hτ : IsStoppingTime 𝓕 τ)
    (hH : StronglyMeasurable[𝓕.predictable] H) :
    StronglyMeasurable[𝓕.predictable] (cutIoc τ H) := by
  obtain ⟨U, σ, hU, -, hσ⟩ := exists_simpleProcess_Ioc hτ
  have h : StronglyMeasurable[𝓕.predictable] (cutIoc τ fun _ ↦ (1 : ℝ)) := by
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ (U n).isStronglyPredictable)
      (tendsto_pi_nhds.2 fun z ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_Ioc_iff (hσ z.2) z.1] with n hn
    rw [Function.uncurry, hU, cutIoc]
    by_cases hz : z.1 ∈ Ioc 0 (σ n z.2)
    · rw [indicator_of_mem hz, indicator_of_mem (hn.1 hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h ↦ hz (hn.2 h)]
  have e : cutIoc τ H = cutIoc τ (fun _ ↦ (1 : ℝ)) * H := by
    ext z
    by_cases hz : z ∈ {z : ℝ≥0 × Ω | 0 < z.1 ∧ (z.1 : WithTop ℝ≥0) ≤ τ z.2}
    · simp only [cutIoc, Pi.mul_apply, indicator_of_mem hz, one_mul]
    · simp only [cutIoc, Pi.mul_apply, indicator_of_notMem hz, zero_mul]
  rw [e]
  exact h.mul hH

/-! ### Stopping an integral of bounded integrands -/

/-- Two integrals of bounded predictable processes against the same `X` agree. -/
theorem IsBoundedIntegralOperator.ae_eq (hI : IsBoundedIntegralOperator 𝓕 P X I)
    (hJ : IsBoundedIntegralOperator 𝓕 P X J) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : ∃ c, ∀ z, |H z| ≤ c) : ∀ᵐ ω ∂P, ∀ t, I H t ω = J H t ω := by
  refine predictable_induction_of_bounded (C := fun H ↦ ∀ᵐ ω ∂P, ∀ t, I H t ω = J H t ω)
    (fun V ↦ ?_) (fun a H G hH hHb hG hGb h1 h2 ↦ ?_) (fun Hn H c hHn hH hc hlim h ↦ ?_) hH hb
  · filter_upwards [hI.simple V, hJ.simple V] with ω h1 h2 t
    rw [h1, h2]
  · filter_upwards [hI.add_smul a H G hH hHb hG hGb, hJ.add_smul a H G hH hHb hG hGb, h1, h2]
      with ω h3 h4 h5 h6 t
    rw [h3, h4, h5, h6]
  · exact ((hI.tendsto Hn H c hHn hH hc hlim).congr h (.of_forall fun _ _ ↦ rfl)).ae_eq
      (hJ.tendsto Hn H c hHn hH hc hlim)

/-- **Stopping the integral cuts the integrand**, for bounded integrands. -/
theorem IsBoundedIntegralOperator.stoppedProcess_ae_eq (hI : IsBoundedIntegralOperator 𝓕 P X I)
    (hτ : IsStoppingTime 𝓕 τ) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : ∃ c, ∀ z, |H z| ≤ c) :
    ∀ᵐ ω ∂P, ∀ t, I (cutIoc τ H) t ω = stoppedProcess (I H) τ t ω := by
  have hcut {H : ℝ≥0 × Ω → ℝ} (h : ∃ c, ∀ z, |H z| ≤ c) : ∃ c, ∀ z, |cutIoc τ H z| ≤ c :=
    let ⟨c, hc⟩ := h
    ⟨c, fun z ↦ (abs_cutIoc_le τ H z).trans (hc z)⟩
  refine predictable_induction_of_bounded
    (C := fun H ↦ ∀ᵐ ω ∂P, ∀ t, I (cutIoc τ H) t ω = stoppedProcess (I H) τ t ω)
    (fun V ↦ ?_) (fun a H G hH hHb hG hGb h1 h2 ↦ ?_) (fun Hn H c hHn hH hc hlim h ↦ ?_) hH hb
  · obtain ⟨U, σ, hU, hUi, hσ⟩ := exists_simpleProcess_Ioc hτ
    obtain ⟨C, hC⟩ := V.coe_bounded
    set W : ℕ → SimpleProcess ℝ 𝓕 := fun n ↦ (U n).map₂ (ContinuousLinearMap.mul ℝ ℝ) V
    have hW (n : ℕ) (t : ℝ≥0) (ω : Ω) :
        W n t ω = (Ioc 0 (σ n ω)).indicator (fun _ ↦ (1 : ℝ)) t * V t ω := by
      rw [← hU, SimpleProcess.coe_map₂]
      rfl
    have h1 : TendstoUcp P (fun n ↦ I (Function.uncurry ⇑(W n))) atTop
        (I (cutIoc τ (Function.uncurry ⇑V))) := by
      refine hI.tendsto _ _ C (fun n ↦ (W n).isStronglyPredictable)
        (stronglyMeasurable_cutIoc hτ V.isStronglyPredictable) (fun n z ↦ ?_) fun z ↦ ?_
      · rw [Function.uncurry, hW]
        by_cases hz : z.1 ∈ Ioc 0 (σ n z.2)
        · rw [indicator_of_mem hz, one_mul]
          exact hC z.1 z.2
        · rw [indicator_of_notMem hz, zero_mul, abs_zero]
          exact (norm_nonneg _).trans (hC z.1 z.2)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_mem_Ioc_iff (hσ z.2) z.1] with n hn
        rw [Function.uncurry, hW, cutIoc]
        by_cases hz : z.1 ∈ Ioc 0 (σ n z.2)
        · rw [indicator_of_mem hz, one_mul, indicator_of_mem (hn.1 hz)]
          rfl
        · rw [indicator_of_notMem hz, zero_mul, indicator_of_notMem fun h ↦ hz (hn.2 h)]
    refine h1.ae_eq_of_tendsto ?_
    filter_upwards [ae_all_iff.2 fun n ↦ hI.simple (W n), hI.simple V] with ω h2 h3 t
    have h4 (n : ℕ) : I (Function.uncurry ⇑(W n)) t ω
        = I (Function.uncurry ⇑V) (min (σ n ω) t) ω := by
      have h5 : simpleInt (U n) (simpleInt V X) = simpleInt (W n) X :=
        SimpleProcess.integral_assoc (fun x y z ↦ (mul_assoc x y z).symm) (U n) V X
      have h6 : simpleInt V X 0 ω = 0 :=
        congrFun (SimpleProcess.integral_bot V X) ω
      rw [h2, ← h5, hUi, h6, sub_zero, h3]
    simp only [h4]
    exact (continuousWithinAt_Ioi_iff_Ici.1 ((hI.cadlag _ V.isStronglyPredictable
      ⟨C, fun z ↦ hC z.1 z.2⟩ ω).isRightContinuous _)).tendsto.comp (hσ ω t)
  · rw [cutIoc_add_smul]
    filter_upwards [hI.add_smul a H G hH hHb hG hGb, hI.add_smul a _ _
      (stronglyMeasurable_cutIoc hτ hH) (hcut hHb) (stronglyMeasurable_cutIoc hτ hG) (hcut hGb),
      h1, h2] with ω h3 h4 h5 h6 t
    rw [h4, h5, h6]
    exact (h3 _).symm
  · refine ((hI.tendsto _ _ c (fun n ↦ stronglyMeasurable_cutIoc hτ (hHn n))
      (stronglyMeasurable_cutIoc hτ hH) (fun n z ↦ (abs_cutIoc_le τ _ z).trans (hc n z))
      fun z ↦ tendsto_cutIoc (hlim z)).congr h (.of_forall fun _ _ ↦ rfl)).ae_eq ?_
    exact (hI.tendsto Hn H c hHn hH hc hlim).stoppedProcess τ

/-- **Locality**: bounded integrands which agree on `(0, τ]` have integrals which agree on
`[0, τ]`. -/
theorem IsBoundedIntegralOperator.ae_eq_of_eqOn (hI : IsBoundedIntegralOperator 𝓕 P X I)
    (hτ : IsStoppingTime 𝓕 τ) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hHb : ∃ c, ∀ z, |H z| ≤ c) (hG : StronglyMeasurable[𝓕.predictable] G)
    (hGb : ∃ c, ∀ z, |G z| ≤ c)
    (h : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → H (t, ω) = G (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → I H t ω = I G t ω := by
  filter_upwards [hI.stoppedProcess_ae_eq hτ hH hHb, hI.stoppedProcess_ae_eq hτ hG hGb]
    with ω h1 h2 t ht
  have h3 := (h1 t).symm.trans ((congrFun₂ (congrArg I (cutIoc_congr h)) t ω).trans (h2 t))
  rwa [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht] at h3

/-! ### Locally bounded integrands -/

/-- If `Y` and `Z` agree up to `ρ`, then the supremum of `|Y|` on `[0, T]` is large only if that of
`|Z|` is, or if `ρ ≤ T`. -/
theorem measure_supUpTo_le_add {ρ : Ω → WithTop ℝ≥0}
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → Y t ω = Z t ω) (T : ℝ≥0) (ε : ℝ≥0∞) :
    P {ω | ε ≤ supUpTo T Y ω} ≤ P {ω | ρ ω ≤ T} + P {ω | ε ≤ supUpTo T Z ω} := by
  refine (measure_mono_ae (t := {ω | ρ ω ≤ T} ∪ {ω | ε ≤ supUpTo T Z ω}) ?_).trans
    (measure_union_le _ _)
  filter_upwards [h] with ω hω hε
  rcases le_total (ρ ω) T with h1 | h1
  · exact .inl h1
  · refine .inr (le_trans hε (supUpTo_le_iff.2 fun t ht ↦ ?_))
    rw [hω t ((WithTop.coe_le_coe.2 ht).trans h1)]
    exact enorm_le_supUpTo Z ht ω

/-- **Extension to locally bounded integrands**: an integral of the bounded predictable processes
is the restriction of one of the locally bounded predictable processes, for a finite measure and a
complete filtration. -/
theorem IsBoundedIntegralOperator.exists_isIntegralOperator [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hI : IsBoundedIntegralOperator 𝓕 P X I) : ∃ J, IsIntegralOperator 𝓕 P X J := by
  have hDm (m : ℕ) {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H) :
      StronglyMeasurable[𝓕.predictable] fun z ↦ clampM m (H z) :=
    (continuous_clampM m).comp_stronglyMeasurable hH
  have hDb (m : ℕ) (H : ℝ≥0 × Ω → ℝ) : ∃ c, ∀ z, |clampM m (H z)| ≤ c :=
    ⟨m, fun z ↦ clampM_abs_le m.cast_nonneg _⟩
  -- where `H` is bounded, the integrals of the truncations do not change any more
  have hD {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {H G : ℝ≥0 × Ω → ℝ}
      (hH : StronglyMeasurable[𝓕.predictable] H) (hG : StronglyMeasurable[𝓕.predictable] G)
      {b : ℝ} (hb : ∀ z, |G z| ≤ b)
      (h : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → H (t, ω) = G (t, ω)) {m : ℕ}
      (hm : b ≤ m) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        I (fun z ↦ clampM m (H z)) t ω = I G t ω :=
    hI.ae_eq_of_eqOn hτ (hDm m hH) (hDb m H) hG ⟨b, hb⟩ fun ω t h0 ht ↦ by
      rw [h ω t h0 ht]
      exact clampM_eq_self ((hb _).trans hm)
  choose! J hJa hJc hJ using fun H
      (h : StronglyMeasurable[𝓕.predictable] H ∧ IsLocallyBounded 𝓕 P H) ↦
    exists_tendstoUcp_of_cauchy (P := P) (Yn := fun m : ℕ ↦ I fun z ↦ clampM m (H z))
      (fun m ↦ hI.adapted _ (hDm m h.1) (hDb m H)) (fun m ↦ hI.cadlag _ (hDm m h.1) (hDb m H))
      fun T ε hε ↦ by
        obtain ⟨ρ, c, hρ, hc⟩ := h.2
        obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hρ.tendsto_measure_le T) ε hε).exists
        refine ⟨⌈max (c k) 0⌉₊, fun m hm n hn ↦ ?_⟩
        have h1 {m : ℕ} (hm : ⌈max (c k) 0⌉₊ ≤ m) := hD (hρ.isStoppingTime k) h.1
          (stronglyMeasurable_cutIoc (hρ.isStoppingTime k) h.1) (abs_cutIoc_le_max (hc k))
          (fun ω t h0 ht ↦ (cutIoc_of_le h0 ht).symm) (Nat.ceil_le.1 hm)
        refine (measure_supUpTo_le_add (Z := 0) (ρ := ρ k) ?_ T ε).trans ?_
        · filter_upwards [h1 hm, h1 hn] with ω h2 h3 t ht
          rw [Pi.sub_apply, Pi.sub_apply, h2 t ht, h3 t ht, sub_self]
          rfl
        · have e : {ω : Ω | ε ≤ supUpTo T 0 ω} = ∅ :=
            eq_empty_of_forall_notMem fun ω hω ↦ hε.not_ge
              (le_trans hω (supUpTo_le_iff.2 fun t _ ↦ by simp))
          rwa [e, measure_empty, add_zero]
  -- where `H` is bounded, its integral is that of a bounded process
  have hloc {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {H G : ℝ≥0 × Ω → ℝ}
      (hH : StronglyMeasurable[𝓕.predictable] H) (hHb : IsLocallyBounded 𝓕 P H)
      (hG : StronglyMeasurable[𝓕.predictable] G) {b : ℝ} (hb : ∀ z, |G z| ≤ b)
      (h : ∀ ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ ω → H (t, ω) = G (t, ω)) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → J H t ω = I G t ω := by
    have h1 : TendstoUcp P (fun m : ℕ ↦ stoppedProcess (I fun z ↦ clampM (m + ⌈b⌉₊ : ℕ) (H z)) τ)
        atTop (stoppedProcess (J H) τ) := fun T ε hε ↦
      ((hJ H ⟨hH, hHb⟩).stoppedProcess τ T ε hε).comp (tendsto_add_atTop_nat ⌈b⌉₊)
    have h2 := (h1.congr (Zn := fun _ ↦ stoppedProcess (I G) τ) (fun m ↦ ?_)
      (.of_forall fun _ _ ↦ rfl)).ae_eq (tendstoUcp_const _)
    · filter_upwards [h2] with ω h3 t ht
      have h4 := h3 t
      rwa [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht] at h4
    · filter_upwards [hD hτ hH hG hb h
        ((Nat.le_ceil b).trans (Nat.cast_le.2 (Nat.le_add_left _ m)))] with ω h3 t
      exact h3 _ ((coe_untopA_min t (τ ω)).trans_le (min_le_right _ _))
  refine ⟨J, fun H hH hb ↦ hJa H ⟨hH, hb⟩, fun H hH hb ↦ hJc H ⟨hH, hb⟩, fun V ↦ ?_,
    fun a H G hH hHb hG hGb ↦ ?_, fun Hn H K hHn hH hK hHK hlim ↦
      tendstoUcp_of_eventually_le fun T ε hε ↦ ?_⟩
  · obtain ⟨C, hC⟩ := V.coe_bounded
    filter_upwards [hI.simple V, hloc (isLocalizingSequence_const_top 𝓕 P |>.isStoppingTime 0)
      V.isStronglyPredictable (isLocallyBounded_simpleProcess V) V.isStronglyPredictable
      (b := C) (fun z ↦ hC z.1 z.2) fun _ _ _ _ ↦ rfl] with ω h1 h2 t
    rw [h2 t le_top, h1]
  · obtain ⟨ρ, c, hρ, hc⟩ := id hHb
    obtain ⟨ρ', c', hρ', hc'⟩ := id hGb
    have hσ := hρ.min hρ'
    have h1 (k : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ min ρ ρ' k ω →
        J (H + a • G) t ω = J H t ω + a * J G t ω := by
      have hτ := hσ.isStoppingTime k
      have hHk := abs_cutIoc_le_max (τ := min ρ ρ' k) (H := H) fun ω t h0 ht ↦
        hc k ω t h0 (ht.trans (min_le_left _ _))
      have hGk := abs_cutIoc_le_max (τ := min ρ ρ' k) (H := G) fun ω t h0 ht ↦
        hc' k ω t h0 (ht.trans (min_le_right _ _))
      have hS := hH.add (hG.const_smul a)
      have hSk (z : ℝ≥0 × Ω) : |cutIoc (min ρ ρ' k) (H + a • G) z|
          ≤ max (c k) 0 + |a| * max (c' k) 0 := by
        rw [cutIoc_add_smul]
        refine (abs_add_le _ _).trans (add_le_add (hHk z) ?_)
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hGk z) (abs_nonneg a)
      filter_upwards [hloc hτ hS (hHb.add (hGb.const_mul a)) (stronglyMeasurable_cutIoc hτ hS) hSk
          fun ω t h0 ht ↦ (cutIoc_of_le h0 ht).symm,
        hloc hτ hH hHb (stronglyMeasurable_cutIoc hτ hH) hHk
          fun ω t h0 ht ↦ (cutIoc_of_le h0 ht).symm,
        hloc hτ hG hGb (stronglyMeasurable_cutIoc hτ hG) hGk
          fun ω t h0 ht ↦ (cutIoc_of_le h0 ht).symm,
        hI.add_smul a _ _ (stronglyMeasurable_cutIoc hτ hH) ⟨_, hHk⟩
          (stronglyMeasurable_cutIoc hτ hG) ⟨_, hGk⟩] with ω h2 h3 h4 h5 t ht
      rw [h2 t ht, h3 t ht, h4 t ht, cutIoc_add_smul, h5]
    filter_upwards [ae_all_iff.2 h1, hσ.tendsto_top] with ω h2 h3 t
    obtain ⟨k, hk⟩ := (h3.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    exact h2 k t hk.le
  · obtain ⟨ρ, c, hρ, hc⟩ := id hK
    have hε2 := ENNReal.half_pos hε.ne'
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hρ.tendsto_measure_le T) _ hε2).exists
    have hτ := hρ.isStoppingTime k
    have hHK' (z : ℝ≥0 × Ω) : |H z| ≤ K z := le_of_tendsto' (hlim z).abs fun n ↦ hHK n z
    have hb {G : ℝ≥0 × Ω → ℝ} (h : ∀ z, |G z| ≤ K z) := abs_cutIoc_le_max (τ := ρ k) (H := G)
      fun ω t h0 ht ↦ (h _).trans ((le_abs_self _).trans (hc k ω t h0 ht))
    have hl {G : ℝ≥0 × Ω → ℝ} (hG : StronglyMeasurable[𝓕.predictable] G) (h : ∀ z, |G z| ≤ K z) :=
      hloc hτ hG (hK.of_abs_le fun z ↦ (h z).trans (le_abs_self _))
        (stronglyMeasurable_cutIoc hτ hG) (hb h) fun ω t h0 ht ↦ (cutIoc_of_le h0 ht).symm
    filter_upwards [(hI.tendsto _ _ _ (fun n ↦ stronglyMeasurable_cutIoc hτ (hHn n))
      (stronglyMeasurable_cutIoc hτ hH) (fun n ↦ hb (hHK n))
      fun z ↦ tendsto_cutIoc (hlim z)).eventually_le T hε hε2] with n hn
    refine (measure_supUpTo_le_add (ρ := ρ k) ?_ T ε).trans
      ((add_le_add hk hn).trans_eq (ENNReal.add_halves ε))
    filter_upwards [hl (hHn n) (hHK n), hl hH hHK'] with ω h1 h2 t ht
    rw [Pi.sub_apply, Pi.sub_apply, h1 t ht, h2 t ht]
    rfl

/-- **Existence of the integral**: for a finite measure and a complete filtration an integrator has
an integral of all locally bounded predictable processes. -/
theorem IsIntegrator.exists_isIntegralOperator [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hX : IsIntegrator 𝓕 P X) : ∃ I, IsIntegralOperator 𝓕 P X I :=
  let ⟨_, hI⟩ := hX.exists_isBoundedIntegralOperator
  hI.exists_isIntegralOperator

/-! ### Uniqueness, and the integral as a function -/

/-- The integrals of the truncations of `H` tend to the integral of `H`. -/
theorem IsIntegralOperator.tendstoUcp_clampM (hI : IsIntegralOperator 𝓕 P X I)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    TendstoUcp P (fun n : ℕ ↦ I fun z ↦ clampM n (H z)) atTop (I H) :=
  hI.tendsto _ H (fun z ↦ |H z|) (fun n ↦ (continuous_clampM n).comp_stronglyMeasurable hH) hH
    (hb.of_abs_le fun z ↦ (abs_abs (H z)).le) (fun n _ ↦ abs_clampM_le_abs n.cast_nonneg _)
    fun z ↦ tendsto_clampM (H z)

/-- **Uniqueness of the integral.** -/
theorem IsIntegralOperator.ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hJ : IsIntegralOperator 𝓕 P X J) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) : ∀ᵐ ω ∂P, ∀ t, I H t ω = J H t ω :=
  ((hI.tendstoUcp_clampM hH hb).congr
    (fun n ↦ hI.isBoundedIntegralOperator.ae_eq hJ.isBoundedIntegralOperator
      ((continuous_clampM n).comp_stronglyMeasurable hH)
      ⟨n, fun z ↦ clampM_abs_le n.cast_nonneg (H z)⟩) (.of_forall fun _ _ ↦ rfl)).ae_eq
    (hJ.tendstoUcp_clampM hH hb)

/-- **Stopping the integral cuts the integrand.** -/
theorem IsIntegralOperator.stoppedProcess_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (hτ : IsStoppingTime 𝓕 τ) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, I (cutIoc τ H) t ω = stoppedProcess (I H) τ t ω := by
  have hm (n : ℕ) := (continuous_clampM n).comp_stronglyMeasurable hH
  have h := hI.tendsto (fun n : ℕ ↦ cutIoc τ fun z ↦ clampM n (H z)) (cutIoc τ H) (fun z ↦ |H z|)
    (fun n ↦ stronglyMeasurable_cutIoc hτ (hm n)) (stronglyMeasurable_cutIoc hτ hH)
    (hb.of_abs_le fun z ↦ (abs_abs (H z)).le)
    (fun n z ↦ (abs_cutIoc_le τ _ z).trans (abs_clampM_le_abs n.cast_nonneg _))
    fun z ↦ tendsto_cutIoc (tendsto_clampM (H z))
  exact (h.congr (fun n ↦ hI.isBoundedIntegralOperator.stoppedProcess_ae_eq hτ (hm n)
    ⟨n, fun z ↦ clampM_abs_le n.cast_nonneg (H z)⟩) (.of_forall fun _ _ ↦ rfl)).ae_eq
    ((hI.tendstoUcp_clampM hH hb).stoppedProcess τ)

/-- **Indistinguishable integrands have indistinguishable integrals**, for a complete filtration.
The values of the integrands at the time `0` do not matter. -/
theorem IsIntegralOperator.ae_eq_of_indistinguishable [𝓕.IsComplete P]
    (hI : IsIntegralOperator 𝓕 P X I) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hHb : IsLocallyBounded 𝓕 P H) (hG : StronglyMeasurable[𝓕.predictable] G)
    (hGb : IsLocallyBounded 𝓕 P G) (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → H (t, ω) = G (t, ω)) :
    ∀ᵐ ω ∂P, ∀ t, I H t ω = I G t ω := by
  classical
  -- stop at the time `0` on the null event on which the integrands differ
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦
    if ∀ t : ℝ≥0, 0 < t → H (t, ω) = G (t, ω) then ⊤ else (0 : ℝ≥0)
  have h1 {ω : Ω} (hω : ∀ t : ℝ≥0, 0 < t → H (t, ω) = G (t, ω)) : τ ω = ⊤ := ite_eq_left hω
  have h0 {ω : Ω} (hω : ¬∀ t : ℝ≥0, 0 < t → H (t, ω) = G (t, ω)) : τ ω = (0 : ℝ≥0) :=
    ite_eq_right hω
  have hτ : IsStoppingTime 𝓕 τ := fun t ↦ by
    convert Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 h) t using 1
    ext ω
    refine ⟨fun hω hc ↦ (WithTop.coe_lt_top t).not_ge ((h1 hc).ge.trans hω), fun hω ↦ ?_⟩
    exact (h0 hω).le.trans (WithTop.coe_le_coe.2 zero_le)
  have e : cutIoc τ H = cutIoc τ G := cutIoc_congr fun ω t ht htτ ↦ by
    by_contra hω
    exact ht.not_ge (WithTop.coe_le_coe.1 (htτ.trans (h0 fun hc ↦ hω (hc t ht)).le))
  filter_upwards [h, hI.stoppedProcess_ae_eq hτ hH hHb, hI.stoppedProcess_ae_eq hτ hG hGb]
    with ω hω hH' hG' t
  have h2 := (hH' t).symm.trans ((congrFun (congrFun (congrArg I e) t) ω).trans (hG' t))
  simpa only [stoppedProcess, h1 hω, min_top_right, coe_untopA] using h2

open Classical in
/-- The **stochastic integral** `∫ H dX` as a function of the integrand: the value of one integral
operator of `X`, chosen once for all `H`. It is the process `0` when `X` has no integral operator,
and when `H` is not predictable or not locally bounded. -/
noncomputable def stochInt (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (H : ℝ≥0 × Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  if h : (∃ I, IsIntegralOperator 𝓕 P X I) ∧ StronglyMeasurable[𝓕.predictable] H ∧
    IsLocallyBounded 𝓕 P H then h.1.choose H else 0

/-- The function `stochInt` is an integral operator as soon as there is one. -/
theorem isIntegralOperator_stochInt (h : ∃ I, IsIntegralOperator 𝓕 P X I) :
    IsIntegralOperator 𝓕 P X (stochInt 𝓕 P X) := by
  have e {H : ℝ≥0 × Ω → ℝ} (hH : StronglyMeasurable[𝓕.predictable] H)
      (hb : IsLocallyBounded 𝓕 P H) : stochInt 𝓕 P X H = h.choose H := dite_eq_left ⟨h, hH, hb⟩
  have hI := h.choose_spec
  refine ⟨fun H hH hb ↦ ?_, fun H hH hb ↦ ?_, fun V ↦ ?_, fun a H G hH hHb hG hGb ↦ ?_,
    fun Hn H K hHn hH hK hHK hlim ↦ ?_⟩
  · rw [e hH hb]
    exact hI.adapted H hH hb
  · rw [e hH hb]
    exact hI.cadlag H hH hb
  · rw [e V.isStronglyPredictable (isLocallyBounded_simpleProcess V)]
    exact hI.simple V
  · rw [e hH hHb, e hG hGb, e (hH.add (hG.const_smul a)) (hHb.add (hGb.const_mul a))]
    exact hI.add_smul a H G hH hHb hG hGb
  · have hb {G : ℝ≥0 × Ω → ℝ} (h : ∀ z, |G z| ≤ K z) : IsLocallyBounded 𝓕 P G :=
      hK.of_abs_le fun z ↦ (h z).trans (le_abs_self _)
    simp only [e (hHn _) (hb (hHK _)), e hH (hb fun z ↦
      le_of_tendsto' (hlim z).abs fun n ↦ hHK n z)]
    exact hI.tendsto Hn H K hHn hH hK hHK hlim

/-! ### The integral is an integrator -/

/-- The integral of one simple process is continuous in the integrator. -/
theorem exists_supUpTo_simpleInt_le_mul (V : SimpleProcess ℝ 𝓕) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω),
      supUpTo T (simpleInt V Y) ω ≤ ENNReal.ofReal C * supUpTo T Y ω := by
  have h0 := V.valueBound_nonneg
  refine ⟨V.value.support.card * (V.valueBound * 2), by positivity, fun Y T ω ↦
      supUpTo_le_iff.2 fun t ht ↦ ?_⟩
  have h1 (a : ℝ≥0) : ‖Y (min a t) ω‖ₑ ≤ supUpTo T Y ω :=
    enorm_le_supUpTo Y ((min_le_right _ _).trans ht) ω
  have h2 (p : ℝ≥0 × ℝ≥0) : ‖V.value p ω * (Y (min p.2 t) ω - Y (min p.1 t) ω)‖ₑ
      ≤ ENNReal.ofReal V.valueBound * (2 * supUpTo T Y ω) := by
    rw [eNorm_mul, two_mul]
    refine mul_le_mul' ?_ (eNorm_sub_le.trans (add_le_add (h1 _) (h1 _)))
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (V.value_le_valueBound p ω)
  rw [simpleInt, simpleIntegral_apply]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ h2 p).trans_eq ?_)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_mul h0,
    ENNReal.ofReal_ofNat, nsmul_eq_mul, mul_assoc, mul_assoc]

/-- For a simple process `V`, `∫ V d(∫ H dX) = ∫ V H dX`. -/
theorem IsIntegralOperator.simpleInt_ae_eq (hI : IsIntegralOperator 𝓕 P X I)
    (V : SimpleProcess ℝ 𝓕) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, simpleInt V (I H) t ω = I (Function.uncurry ⇑V * H) t ω := by
  have hV := isLocallyBounded_simpleProcess (P := P) V
  have hVm : StronglyMeasurable[𝓕.predictable] (Function.uncurry ⇑V) := V.isStronglyPredictable
  refine predictable_induction (P := P)
    (C := fun H ↦ ∀ᵐ ω ∂P, ∀ t, simpleInt V (I H) t ω = I (Function.uncurry ⇑V * H) t ω)
    (fun W ↦ ?_) (fun a H G hH hHb hG hGb h1 h2 ↦ ?_)
    (fun Hn H K hHn hH hK hHK hlim h ↦ ?_) hH hb
  · have e : Function.uncurry ⇑V * Function.uncurry ⇑W
        = Function.uncurry ⇑(V.map₂ (ContinuousLinearMap.mul ℝ ℝ) W) := by
      rw [SimpleProcess.coe_map₂]
      rfl
    have h5 : simpleInt V (simpleInt W X) = simpleInt (V.map₂ (ContinuousLinearMap.mul ℝ ℝ) W) X :=
      SimpleProcess.integral_assoc (fun x y z ↦ (mul_assoc x y z).symm) V W X
    rw [e]
    filter_upwards [hI.simple W, hI.simple (V.map₂ (ContinuousLinearMap.mul ℝ ℝ) W)] with ω h1 h2 t
    rw [h2, ← h5]
    simp only [simpleInt, simpleIntegral_apply, h1]
  · have e : Function.uncurry ⇑V * (H + a • G)
        = Function.uncurry ⇑V * H + a • (Function.uncurry ⇑V * G) := by
      rw [mul_add, mul_smul_comm]
    rw [e]
    filter_upwards [hI.add_smul a H G hH hHb hG hGb, hI.add_smul a _ _ (hVm.mul hH) (hV.mul hHb)
      (hVm.mul hG) (hV.mul hGb), h1, h2] with ω h3 h4 h5 h6 t
    rw [h4, ← h5, ← h6]
    simp only [simpleInt, simpleIntegral_apply, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  · obtain ⟨C, hC, hVC⟩ := exists_supUpTo_simpleInt_le_mul V
    have h1 : TendstoUcp P (fun n ↦ simpleInt V (I (Hn n))) atTop (simpleInt V (I H)) :=
      ((hI.tendsto Hn H K hHn hH hK hHK hlim).const_smul C).of_le fun T n ↦ .of_forall fun ω ↦ by
        rw [← smul_sub, supUpTo_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC, simpleInt,
          simpleInt, ← SimpleProcess.integral_sub_right]
        exact hVC _ T ω
    refine (h1.congr h (.of_forall fun _ _ ↦ rfl)).ae_eq
      (hI.tendsto _ _ (fun z ↦ |Function.uncurry ⇑V z| * K z) (fun n ↦ hVm.mul (hHn n))
        (hVm.mul hH) ?_ (fun n z ↦ ?_) fun z ↦ (hlim z).const_mul _)
    · exact (hV.mul hK).of_abs_le fun z ↦ by rw [abs_mul, abs_abs, Pi.mul_apply, abs_mul]
    · rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left (hHK n z) (abs_nonneg _)

theorem cutIoc_mul (τ : Ω → WithTop ℝ≥0) (G H : ℝ≥0 × Ω → ℝ) :
    cutIoc τ (G * H) = G * cutIoc τ H :=
  funext fun _ ↦ indicator_mul_right _ G H

/-- **A control measure of `X` controls `∫ H dX`** for every locally bounded predictable `H`, if `P`
is finite. -/
theorem IsIntegralOperator.isControlMeasure [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    {ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable} (hν : ∀ T, IsControlMeasure 𝓕 P X T ν)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) (T : ℝ≥0) :
    IsControlMeasure 𝓕 P (I H) T ν := by
  refine ⟨(hν 0).finite, fun c ε hε ↦ ?_⟩
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨ρ, C, hρ, hC⟩ := id hb
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hρ.tendsto_measure_le T) _ hε2).exists
  have hτ := hρ.isStoppingTime k
  have hHk := abs_cutIoc_le_max (hC k)
  set b := max (C k) 0
  obtain ⟨δ, hδ, h1⟩ := hI.isBoundedIntegralOperator.exists_forall_measure_le hν T (c * b) hε2
  refine ⟨δ / ENNReal.ofReal b, ENNReal.div_pos hδ.ne' ENNReal.ofReal_ne_top, fun V hV hVδ ↦ ?_⟩
  have hVm : StronglyMeasurable[𝓕.predictable] (Function.uncurry ⇑V) := V.isStronglyPredictable
  have hVH := hVm.mul hH
  have hVb := (isLocallyBounded_simpleProcess (P := P) V).mul hb
  have h2 (z : ℝ≥0 × Ω) : |cutIoc (ρ k) (Function.uncurry ⇑V * H) z| ≤ c * b := by
    rw [cutIoc_mul, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hV z.1 z.2) (hHk z) (abs_nonneg _) ((abs_nonneg _).trans (hV z.1 z.2))
  have h3 : ∫⁻ z, ‖cutIoc (ρ k) (Function.uncurry ⇑V * H) z‖ₑ ∂ν ≤ δ := by
    refine (lintegral_mono (g := fun z ↦ ENNReal.ofReal b * ‖V z.1 z.2‖ₑ) fun z ↦ ?_).trans ?_
    · rw [cutIoc_mul, Pi.mul_apply, eNorm_mul, mul_comm]
      refine mul_le_mul_left ?_ _
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hHk z)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_right hVδ _).trans ENNReal.mul_div_le
  refine (measure_supUpTo_le_add (ρ := ρ k) ?_ T ε).trans ((add_le_add hk ((measure_mono
    fun ω hω ↦ ENNReal.half_le_self.trans hω).trans (h1 _ (stronglyMeasurable_cutIoc hτ hVH) h2
      h3))).trans_eq (ENNReal.add_halves ε))
  filter_upwards [hI.simpleInt_ae_eq V hH hb, hI.stoppedProcess_ae_eq hτ hVH hVb] with ω h4 h5 t ht
  rw [h4, h5, stoppedProcess_eq_of_le ht]

/-- **The integral `∫ H dX` against an integrator is an integrator**, for every locally bounded
predictable `H` and a finite measure `P`. -/
theorem IsIntegralOperator.isIntegrator [IsFiniteMeasure P] (hI : IsIntegralOperator 𝓕 P X I)
    (hX : IsIntegrator 𝓕 P X) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) : IsIntegrator 𝓕 P (I H) :=
  let ⟨ν, hν⟩ := hX.exists_control
  ⟨hI.adapted H hH hb, hI.cadlag H hH hb, fun T ↦ ⟨ν, hI.isControlMeasure hν hH hb T⟩⟩

/-- **Integrals of bounded integrands are bounded in probability.** Let `X` be an integrator. For
each `T` and `ε > 0` there is a level which `sup_{t ≤ T} |∫₀ᵗ H dX|` reaches with probability at
most `ε`, whatever the predictable integrand `H` with values in `[-1, 1]`. -/
theorem IsIntegralOperator.exists_forall_measure_le (hI : IsIntegralOperator 𝓕 P X I)
    (hX : IsIntegrator 𝓕 P X) (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ H : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] H → (∀ z, |H z| ≤ 1) →
      P {ω | R ≤ supUpTo T (I H) ω} ≤ ε := by
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨0, fun _ _ _ ↦ le_top⟩
  obtain ⟨ν, hν⟩ := hX.exists_control
  have := (hν T).finite
  obtain ⟨δ, hδ, h⟩ := hI.isBoundedIntegralOperator.exists_forall_measure_le hν T 1 hε
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (measure_ne_top ν univ) hδ.ne')
  refine ⟨(n + 1) * ε.toNNReal, fun H hH hH1 ↦ ?_⟩
  -- the integral of `H / (n + 1)` is small
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  set a : ℝ := (n + 1 : ℝ)⁻¹ with ha
  have ha0 : 0 < a := inv_pos.2 hn0
  have hb : IsLocallyBounded 𝓕 P H := isLocallyBounded_of_bounded hH1
  have h0 : IsLocallyBounded 𝓕 P (0 : ℝ≥0 × Ω → ℝ) :=
    isLocallyBounded_of_bounded (c := 0) fun _ ↦ by simp
  have hz := hI.add_smul (-1) 0 0 stronglyMeasurable_const h0 stronglyMeasurable_const h0
  have hs := hI.add_smul a 0 H stronglyMeasurable_const h0 hH hb
  have h1 := h (0 + a • H) (stronglyMeasurable_const.add (hH.const_smul a)) (fun z ↦ by
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos ha0]
      exact (mul_le_of_le_one_right ha0.le (hH1 z)).trans (inv_le_one_of_one_le₀ (by simp))) ?_
  · refine (measure_mono_ae ?_).trans h1
    filter_upwards [hz, hs] with ω hz hs hω
    have e (t : ℝ≥0) : I H t ω = (n + 1 : ℝ) * I (0 + a • H) t ω := by
      have h2 := hz t
      rw [smul_zero, add_zero] at h2
      have h3 : I 0 t ω = 0 := by linarith
      rw [hs t, h3, ha, zero_add, mul_inv_cancel_left₀ hn0.ne']
    have e2 : supUpTo T (I H) ω = (n + 1 : ℝ≥0∞) * supUpTo T (I (0 + a • H)) ω := by
      simp only [supUpTo, ENNReal.mul_iSup, e, eNorm_mul]
      refine iSup_congr fun t ↦ congrArg (· * _) ?_
      rw [Real.eNorm_eq_ofReal hn0.le, ENNReal.ofReal_add n.cast_nonneg zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    have hω' : (((n + 1) * ε.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ supUpTo T (I H) ω := hω
    rw [e2, ENNReal.coe_mul, ENNReal.coe_toNNReal hε'] at hω'
    push_cast at hω'
    exact (ENNReal.mul_le_mul_iff_right (by simp) (by finiteness)).1 hω'
  · calc ∫⁻ z, ‖(0 + a • H) z‖ₑ ∂ν ≤ ∫⁻ _, (n + 1 : ℝ≥0∞)⁻¹ ∂ν := by
          refine lintegral_mono fun z ↦ ?_
          simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul]
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos ha0]
          refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ha0.le (hH1 z))).trans
            (le_of_eq ?_)
          rw [ha, ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_add n.cast_nonneg zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      _ ≤ δ := by
          rw [lintegral_const, mul_comm, ← div_eq_mul_inv]
          refine ENNReal.div_le_of_le_mul' ?_
          exact (ENNReal.div_le_iff_le_mul (.inl hδ.ne') (.inr (by simp))).1
            (hn.le.trans le_self_add)

/-! ### Changing the integrator -/

/-- The increments of a process from the time `0`, up to the time `a`, are the elementary integral
of the indicator of `(0, a]`. -/
theorem exists_simpleProcess_Ioc_zero (𝓕 : Filtration ℝ≥0 mΩ) (a : ℝ≥0) :
    ∃ V : SimpleProcess ℝ 𝓕, (∀ t ω, V t ω = (Ioc 0 a).indicator (fun _ ↦ 1) t) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω), simpleInt V X t ω = X (min a t) ω - X 0 ω := by
  obtain ⟨V, hV, hVi⟩ := exists_stepProcess (𝓕 := 𝓕) (fun i ↦ if i = 0 then 0 else a)
    (monotone_nat_of_le_succ fun i ↦ by by_cases h : i = 0 <;> simp [h]) (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) (fun _ ↦ ⟨1, fun _ ↦ by simp⟩) 1
  exact ⟨V, fun t ω ↦ (hV t ω).trans (by simp), fun X t ω ↦ (hVi X t ω).trans (by simp)⟩

/-- **Sums of integrators**: `∫ H d(X + Y) = ∫ H dX + ∫ H dY`. -/
theorem IsIntegralOperator.add (hI : IsIntegralOperator 𝓕 P X I) (hJ : IsIntegralOperator 𝓕 P Y J) :
    IsIntegralOperator 𝓕 P (X + Y) fun H ↦ I H + J H where
  adapted H hH hb := (hI.adapted H hH hb).add (hJ.adapted H hH hb)
  cadlag H hH hb ω := (hI.cadlag H hH hb ω).add (hJ.cadlag H hH hb ω)
  simple V := by
    filter_upwards [hI.simple V, hJ.simple V] with ω h1 h2 t
    simp only [simpleInt, SimpleProcess.integral_add_right, Pi.add_apply, h1, h2]
  add_smul a H G hH hHb hG hGb := by
    filter_upwards [hI.add_smul a H G hH hHb hG hGb, hJ.add_smul a H G hH hHb hG hGb]
      with ω h1 h2 t
    simp only [Pi.add_apply, h1, h2]
    ring
  tendsto Hn H K hHn hH hK hle hlim :=
    (hI.tendsto Hn H K hHn hH hK hle hlim).add (hJ.tendsto Hn H K hHn hH hK hle hlim)

/-- **The integral sees only the increments of the integrator from the time `0`**: an integral
operator for `X` is one for `Y` exactly if `X - X 0` and `Y - Y 0` are indistinguishable. -/
theorem IsIntegralOperator.iff_of_sub_zero (hI : IsIntegralOperator 𝓕 P X I) :
    IsIntegralOperator 𝓕 P Y I ↔ ∀ᵐ ω ∂P, ∀ t, X t ω - X 0 ω = Y t ω - Y 0 ω := by
  refine ⟨fun hJ ↦ ?_, fun h ↦ ⟨hI.adapted, hI.cadlag, fun V ↦ ?_, hI.add_smul, hI.tendsto⟩⟩
  · choose V _ hV using fun n : ℕ ↦ exists_simpleProcess_Ioc_zero 𝓕 (n : ℝ≥0)
    filter_upwards [ae_all_iff.2 fun n ↦ hI.simple (V n), ae_all_iff.2 fun n ↦ hJ.simple (V n)]
      with ω h1 h2 t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have h := (h1 n t).symm.trans (h2 n t)
    rwa [hV, hV, min_eq_right hn] at h
  · filter_upwards [hI.simple V, h] with ω h1 h2 t
    rw [h1, simpleInt, simpleInt, simpleIntegral_apply, simpleIntegral_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← sub_sub_sub_cancel_right _ _ (X 0 ω), h2, h2, sub_sub_sub_cancel_right]

/-- **Associativity**: `∫ K d(∫ H dX) = ∫ K H dX`, for locally bounded predictable `H` and `K`. -/
theorem IsIntegralOperator.assoc (hI : IsIntegralOperator 𝓕 P X I)
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : IsLocallyBounded 𝓕 P H) :
    IsIntegralOperator 𝓕 P (I H) fun K ↦ I (K * H) where
  adapted _ hK hKb := hI.adapted _ (hK.mul hH) (hKb.mul hb)
  cadlag _ hK hKb := hI.cadlag _ (hK.mul hH) (hKb.mul hb)
  simple V := (hI.simpleInt_ae_eq V hH hb).mono fun _ h t ↦ (h t).symm
  add_smul a K L hK hKb hL hLb := by
    have h := hI.add_smul a (K * H) (L * H) (hK.mul hH) (hKb.mul hb) (hL.mul hH) (hLb.mul hb)
    rwa [← smul_mul_assoc, ← add_mul] at h
  tendsto Kn K L hKn hK hL hle hlim := by
    refine hI.tendsto (fun n ↦ Kn n * H) (K * H) (fun z ↦ L z * |H z|) (fun n ↦ (hKn n).mul hH)
      (hK.mul hH) ((hL.mul hb).of_abs_le fun z ↦ ?_) (fun n z ↦ ?_) fun z ↦ (hlim z).mul_const _
    · rw [Pi.mul_apply, abs_mul, abs_mul, abs_abs]
    · rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_right (hle n z) (abs_nonneg _)

/-! ### Equivalent measures -/

/-- Uniform convergence on bounded intervals in probability passes to a finite measure `Q ≪ P`. -/
theorem TendstoUcp.of_absolutelyContinuous [IsFiniteMeasure Q] {ι : Type*} {l : Filter ι}
    {Yn : ι → ℝ≥0 → Ω → ℝ} (hY : TendstoUcp P Yn l Y) (h : Q ≪ P) : TendstoUcp Q Yn l Y :=
  fun T ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun η hη ↦ by
    obtain ⟨δ, hδ, h1⟩ := exists_forall_measure_le_of_absolutelyContinuous h hη
    exact (hY.eventually_le T hε hδ).mono fun i hi ↦ h1 _ hi

/-- Local boundedness for `P` is stronger than for `Q ≪ P`. -/
theorem IsLocallyBounded.of_absolutelyContinuous (hb : IsLocallyBounded 𝓕 P H) (h : Q ≪ P) :
    IsLocallyBounded 𝓕 Q H :=
  have ⟨ρ, c, hρ, hc⟩ := hb
  ⟨ρ, c, ⟨⟨hρ.isStoppingTime, h.ae_le hρ.tendsto_top⟩, h.ae_le hρ.mono⟩, hc⟩

/-- An integral operator for `P` is one for every finite measure with the same null sets. -/
theorem IsIntegralOperator.of_absolutelyContinuous [IsFiniteMeasure Q]
    (hI : IsIntegralOperator 𝓕 P X I) (hQ : Q ≪ P) (hP : P ≪ Q) : IsIntegralOperator 𝓕 Q X I where
  adapted H hH hb := hI.adapted H hH (hb.of_absolutelyContinuous hP)
  cadlag H hH hb := hI.cadlag H hH (hb.of_absolutelyContinuous hP)
  simple V := hQ.ae_le (hI.simple V)
  add_smul a H G hH hHb hG hGb := hQ.ae_le (hI.add_smul a H G hH (hHb.of_absolutelyContinuous hP)
    hG (hGb.of_absolutelyContinuous hP))
  tendsto Hn H K hHn hH hK hle hlim :=
    (hI.tendsto Hn H K hHn hH (hK.of_absolutelyContinuous hP) hle hlim).of_absolutelyContinuous hQ

end MathFinLib
