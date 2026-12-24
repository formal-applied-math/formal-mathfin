/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.IntegralRules
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The semimartingale topology of Émery

Processes `Yₙ` converge to `Y` in the sense of Émery if the elementary integrals `∫ V d(Yₙ - Y)`
tend to `0` uniformly on bounded time intervals in probability, *uniformly over all simple
predictable `V` with `|V| ≤ 1`*, and the initial values converge in probability (`TendstoEmery`).
This is the convergence in which stochastic integrals are stable: limits of integrators are
integrators, the integrators are complete, and `∫ H dY` is continuous in `H` and in `Y`. Nothing is
decomposed into a martingale and a process of finite variation here. All arguments use integral
operators and control measures.

* **Dominated convergence.** If predictable `Hₙ` tend to `H` pointwise and `|Hₙ| ≤ K` for a locally
  bounded `K`, then `∫ Hₙ dX → ∫ H dX` in the sense of Émery. For each `n` choose a simple `Vₙ`
  which almost attains the supremum. Then `Vₙ (Hₙ - H)` tends to `0` pointwise and is dominated, so
  that the dominated convergence of the integral operator applies to `∫ Vₙ (Hₙ - H) dX`.
* **All predictable integrands.** For a process with an integral operator, the supremum over the
  simple integrands bounds the integrals of all predictable ones with values in `[-1, 1]`.
* **Limits of integrators.** One control measure `ν` serves all `Yₙ`. For `|V| ≤ c` the integral
  `∫ V d(Y - Yₙ)` is small uniformly in `V` for one large `n`, and `∫ V dYₙ` is small when
  `∫ |V| dν` is. So `ν` controls `Y`.
* **Émery's distance.** For a finite measure and adapted càdlàg processes this is the convergence
  for the distance `sup_V ∑ₙ 2⁻ⁿ E[1 ∧ sup_{t ≤ n} |∫_{[0, t]} V d(Y - Z)|]`, where the value at
  the time `0` counts. We take the supremum over the simple `V` with `|V| ≤ 1` and Émery (1979)
  takes it over all predictable ones. The two are equal if `Y - Z` has an integral operator
  (`IsIntegralOperator.emeryEDist_eq_iSup`). The adapted càdlàg processes are a pseudometric space
  for this distance. It is complete if the filtration is, and the integrators are a closed subset.

The elementary integral sees only the increments of the integrator, so the initial values are a
separate condition. The definitions ask nothing of the processes. Émery works with semimartingales.
Here the processes need not be integrators, but the triangle inequality and the description of the
convergence by the distance are proved only for adapted right-continuous processes.

## Main definitions

* `emerySup`: the supremum over the simple `V` with `|V| ≤ 1` of the probability that
  `sup_{t ≤ T} |∫₀ᵗ V dY|` reaches `ε`.
* `TendstoEmery`: Émery convergence.
* `simpleIntIcc`, `emeryEDist`: the elementary integral over a closed interval, and Émery's
  distance.
* `EmerySpace`: the adapted càdlàg processes with Émery's distance.

## Main results

* `TendstoEmery.tendstoUcp`, `TendstoEmery.ae_eq`: Émery convergence is stronger than uniform
  convergence on bounded time intervals in probability, and its limits are unique.
* `TendstoEmery.add`, `TendstoEmery.const_smul`, `TendstoEmery.sub`, `tendstoEmery_finsetSum`,
  `emerySup_sum_smul_le`: rules, and the bound for convex combinations.
* `emerySup_sub_initial`, `TendstoEmery.sub_initial`: only the increments count, so Émery
  convergence passes to the increments since the time `0`.
* `tendstoEmery_iff_iSup_measure_simpleInt`: the values `∫₀ᵀ V d(Yₙ - Y)` at the ends of the
  intervals are enough.
* `tendstoEmery_of_eVariationOn`: convergence in variation implies Émery convergence.
* `IsIntegralOperator.tendstoEmery`, `tendstoEmery_stochInt`: dominated convergence.
* `IsIntegralOperator.measure_le_emerySup`: the bound for all predictable integrands.
* `IsIntegrator.tendstoEmery_smul`: multiples of an integrator are continuous in the factor.
* `TendstoEmery.stochInt_integrator`, `TendstoEmery.stochInt_of_dominated`: the integral is
  continuous in the integrator, and jointly in the integrand and the integrator.
* `IsIntegrator.of_tendstoEmery`: Émery limits of integrators are integrators.
* `exists_tendstoEmery_of_cauchy`, `exists_isIntegrator_tendstoEmery_of_cauchy`: completeness.
* `TendstoEmery.of_absolutelyContinuous`, `TendstoEmery.of_le`: other measures, smaller filtrations.
* `TendstoEmery.stoppedProcess`, `tendstoEmery_iff_stoppedProcess`: stopping and locality.
* `IsIntegralOperator.emeryEDist_eq_iSup`: all predictable integrands give the same distance.
* `tendstoEmery_iff_tendsto_emeryEDist`, `EmerySpace.tendsto_iff`,
  `EmerySpace.isClosed_isIntegrator`: the topology.
* The instance `CompleteSpace (EmerySpace 𝓕 P)`: the space is complete, for a finite measure and a
  complete filtration.

## References

* [M. Émery, *Une topologie sur l'espace des semimartingales*][Emery1979]
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of the
  proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], section 2

## Tags

semimartingale topology, Émery topology, Émery distance, stochastic integral, integrator, dominated
convergence, completeness, control measure, MSC 60H05, MSC 60G48
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open FilteredIto.CommonLift (predictable_le simpleLift)
open scoped NNReal ENNReal Topology

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 𝓖 : Filtration ℝ≥0 mΩ}
  {l : Filter κ} {Yn Zn : κ → ℝ≥0 → Ω → ℝ} {X Y Z : ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 × Ω → ℝ}
  {I J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {S T : ℝ≥0} {ε δ : ℝ≥0∞} {τ : Ω → WithTop ℝ≥0}

/-! ### Two facts about the running supremum and the elementary integral -/

/-- The running supremum over `[0, 0]` is the absolute value at the time `0`. -/
theorem supUpTo_zero_left (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : supUpTo 0 Y ω = ‖Y 0 ω‖ₑ :=
  le_antisymm (supUpTo_le_iff.2 fun t ht ↦ by rw [le_antisymm ht zero_le])
    (enorm_le_supUpTo Y le_rfl ω)

/-- If `|Y + Z|` reaches `a + b` on `[0, T]`, then `|Y|` reaches `a` or `|Z|` reaches `b`. -/
theorem measure_add_le_supUpTo_le (T : ℝ≥0) (Y Z : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0∞) :
    P {ω | a + b ≤ supUpTo T (Y + Z) ω}
      ≤ P {ω | a ≤ supUpTo T Y ω} + P {ω | b ≤ supUpTo T Z ω} := by
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra h
  rw [mem_union, not_or] at h
  exact absurd ((show a + b ≤ _ from hω).trans (supUpTo_add_le T Y Z ω))
    (not_le.2 (ENNReal.add_lt_add (not_le.1 h.1) (not_le.1 h.2)))

/-- The elementary integral is additive in the integrator, for finite sums. -/
theorem simpleInt_finsetSum_right {ι : Type*} (V : SimpleProcess ℝ 𝓕) (s : Finset ι)
    (Y : ι → ℝ≥0 → Ω → ℝ) : simpleInt V (∑ k ∈ s, Y k) = ∑ k ∈ s, simpleInt V (Y k) :=
  map_sum (AddMonoidHom.mk' (simpleInt V) (SimpleProcess.integral_add_right V)) Y s

/-- The integral of one simple process is continuous in the integrator, uniformly on bounded time
intervals in probability. -/
theorem TendstoUcp.simpleInt (h : TendstoUcp P Yn l Y) (V : SimpleProcess ℝ 𝓕) :
    TendstoUcp P (fun i ↦ MathFinLib.simpleInt V (Yn i)) l (MathFinLib.simpleInt V Y) := by
  obtain ⟨C, hC, hVC⟩ := exists_supUpTo_simpleInt_le_mul V
  refine (h.const_smul C).of_le fun T i ↦ .of_forall fun ω ↦ ?_
  rw [← smul_sub, supUpTo_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC,
    ← SimpleProcess.integral_sub_right]
  exact hVC _ T ω

/-! ### The supremum over the elementary integrals -/

/-- The supremum over all simple processes `V` with `|V| ≤ 1` of the probability that
`sup_{t ≤ T} |∫₀ᵗ V dY|` reaches `ε`. -/
noncomputable def emerySup (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (ε : ℝ≥0∞)
    (Y : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ⨆ V : SimpleProcess ℝ 𝓕, ⨆ _ : ∀ t ω, |V t ω| ≤ 1, P {ω | ε ≤ supUpTo T (simpleInt V Y) ω}

/-- The supremum is at most `a` if and only if all the probabilities are. -/
theorem emerySup_le_iff {a : ℝ≥0∞} : emerySup 𝓕 P T ε Y ≤ a ↔ ∀ V : SimpleProcess ℝ 𝓕,
    (∀ t ω, |V t ω| ≤ 1) → P {ω | ε ≤ supUpTo T (simpleInt V Y) ω} ≤ a := by
  simp only [emerySup, iSup_le_iff]

/-- One simple `V` with `|V| ≤ 1` is bounded by the supremum. -/
theorem measure_le_emerySup (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ε : ℝ≥0∞) {V : SimpleProcess ℝ 𝓕}
    (hV : ∀ t ω, |V t ω| ≤ 1) :
    P {ω | ε ≤ supUpTo T (simpleInt V Y) ω} ≤ emerySup 𝓕 P T ε Y :=
  emerySup_le_iff.1 le_rfl V hV

/-- `emerySup` increases with the end of the time interval. -/
theorem emerySup_mono_time (h : S ≤ T) (ε : ℝ≥0∞) (Y : ℝ≥0 → Ω → ℝ) :
    emerySup 𝓕 P S ε Y ≤ emerySup 𝓕 P T ε Y :=
  emerySup_le_iff.2 fun _ hV ↦ (measure_mono fun ω hω ↦ le_trans (show ε ≤ _ from hω)
    (supUpTo_mono h _ ω)).trans (measure_le_emerySup Y T ε hV)

/-- `emerySup` decreases in the level. -/
theorem emerySup_anti (T : ℝ≥0) (h : δ ≤ ε) (Y : ℝ≥0 → Ω → ℝ) :
    emerySup 𝓕 P T ε Y ≤ emerySup 𝓕 P T δ Y :=
  emerySup_le_iff.2 fun _ hV ↦ (measure_mono fun _ hω ↦ h.trans hω).trans
    (measure_le_emerySup Y T δ hV)

/-- A factor `a ≠ 0` divides the level by `|a|`. -/
theorem emerySup_smul (T : ℝ≥0) (ε : ℝ≥0∞) {a : ℝ} (ha : a ≠ 0) (Y : ℝ≥0 → Ω → ℝ) :
    emerySup 𝓕 P T ε (a • Y) = emerySup 𝓕 P T (ε / ‖a‖ₑ) Y := by
  simp only [emerySup, simpleInt, SimpleProcess.integral_smul_right, supUpTo_smul,
    ENNReal.div_le_iff' (eNorm_ne_zero.2 ha) eNorm_ne_top]

/-- The same for a simple `V` with `|V| ≤ c`: the level is divided by `c`. -/
theorem measure_le_emerySup_of_abs_le (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ε : ℝ≥0∞)
    {V : SimpleProcess ℝ 𝓕} {c : ℝ} (hc : 0 < c) (hV : ∀ t ω, |V t ω| ≤ c) :
    P {ω | ε ≤ supUpTo T (simpleInt V Y) ω} ≤ emerySup 𝓕 P T (ε / ENNReal.ofReal c) Y := by
  have e : simpleInt V Y = simpleInt (c⁻¹ • V) (c • Y) := by
    rw [simpleInt, simpleInt, SimpleProcess.integral_smul_left, SimpleProcess.integral_smul_right,
      inv_smul_smul₀ hc.ne']
  rw [e, ← Real.eNorm_of_nonneg hc.le, ← emerySup_smul T ε hc.ne']
  refine measure_le_emerySup _ T ε fun t ω ↦ ?_
  rw [SimpleProcess.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.2 hc)]
  exact inv_mul_le_one_of_le₀ (hV t ω) hc.le

/-- `emerySup` of the process `0` is `0` at every positive level. -/
theorem emerySup_zero (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (hε : 0 < ε) :
    emerySup 𝓕 P T ε 0 = 0 := by
  refine le_antisymm (emerySup_le_iff.2 fun V _ ↦ ?_) zero_le
  have e : {ω | ε ≤ supUpTo T (simpleInt V 0) ω} = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω ↦ hε.not_ge (le_trans hω ?_)
    exact supUpTo_le_iff.2 fun t _ ↦ by simp [simpleIntegral_apply]
  rw [e, measure_empty]

/-- `emerySup` depends on the process only up to indistinguishability. -/
theorem emerySup_congr_ae (h : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) (T : ℝ≥0) (ε : ℝ≥0∞) :
    emerySup 𝓕 P T ε Y = emerySup 𝓕 P T ε Z := by
  refine iSup_congr fun V ↦ iSup_congr fun _ ↦ measure_congr ?_
  filter_upwards [h] with ω hω
  refine iff_of_eq (congrArg (ε ≤ ·) ?_)
  simp only [supUpTo, simpleInt, simpleIntegral_apply, hω]

/-- The triangle inequality for `emerySup`, with separate levels. -/
theorem emerySup_add_add_le (T : ℝ≥0) (a b : ℝ≥0∞) (Y Z : ℝ≥0 → Ω → ℝ) :
    emerySup 𝓕 P T (a + b) (Y + Z) ≤ emerySup 𝓕 P T a Y + emerySup 𝓕 P T b Z := by
  refine emerySup_le_iff.2 fun V hV ↦ ?_
  rw [simpleInt, SimpleProcess.integral_add_right]
  exact (measure_add_le_supUpTo_le T _ _ a b).trans
    (add_le_add (measure_le_emerySup Y T a hV) (measure_le_emerySup Z T b hV))

/-- The triangle inequality for `emerySup`, with one level. -/
theorem emerySup_add_le (T : ℝ≥0) (ε : ℝ≥0∞) (Y Z : ℝ≥0 → Ω → ℝ) :
    emerySup 𝓕 P T ε (Y + Z) ≤ emerySup 𝓕 P T (ε / 2) Y + emerySup 𝓕 P T (ε / 2) Z := by
  simpa only [ENNReal.add_halves] using emerySup_add_add_le T (ε / 2) (ε / 2) Y Z

/-- `emerySup` is symmetric in the two processes of a difference. -/
theorem emerySup_sub_comm (T : ℝ≥0) (ε : ℝ≥0∞) (Y Z : ℝ≥0 → Ω → ℝ) :
    emerySup 𝓕 P T ε (Y - Z) = emerySup 𝓕 P T ε (Z - Y) := by
  refine iSup_congr fun V ↦ iSup_congr fun _ ↦ ?_
  simp only [simpleInt, SimpleProcess.integral_sub_right]
  simp only [supUpTo_sub_comm T (SimpleProcess.integral _ V Y)]

/-- **Convex combinations**: for weights `wₖ ≥ 0` with `∑ wₖ ≤ 1` the supremum of `∑ wₖ Yₖ` at a
level `ε > 0` is at most the sum of the suprema of the `Yₖ` at the same level. -/
theorem emerySup_sum_smul_le {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (hw1 : ∑ k ∈ s, w k ≤ 1) (Y : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (hε : 0 < ε) :
    emerySup 𝓕 P T ε (∑ k ∈ s, w k • Y k) ≤ ∑ k ∈ s, emerySup 𝓕 P T ε (Y k) := by
  refine emerySup_le_iff.2 fun V hV ↦ ?_
  refine (measure_mono (t := ⋃ k ∈ s, {ω | ε ≤ supUpTo T (simpleInt V (Y k)) ω})
    fun ω hω ↦ ?_).trans ((measure_biUnion_finset_le s _).trans
      (Finset.sum_le_sum fun k _ ↦ measure_le_emerySup (Y k) T ε hV))
  by_contra hcon
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and, not_le] at hcon
  -- all the integrals stay below one level below `ε`
  set m := s.sup fun k ↦ supUpTo T (simpleInt V (Y k)) ω
  have hm : m < ε := (Finset.sup_lt_iff hε).2 hcon
  refine absurd (show ε ≤ _ from hω) (not_le.2 (lt_of_le_of_lt (supUpTo_le_iff.2 fun t ht ↦ ?_) hm))
  rw [simpleInt_finsetSum_right, Finset.sum_apply, Finset.sum_apply]
  calc ‖∑ k ∈ s, simpleInt V (w k • Y k) t ω‖ₑ
      ≤ ∑ k ∈ s, ENNReal.ofReal (w k) * m := by
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [simpleInt, SimpleProcess.integral_smul_right, Pi.smul_apply, Pi.smul_apply, eNorm_smul,
          Real.eNorm_of_nonneg (hw k hk)]
        exact mul_le_mul_right ((enorm_le_supUpTo (simpleInt V (Y k)) ht ω).trans
          (Finset.le_sup (f := fun k ↦ supUpTo T (simpleInt V (Y k)) ω) hk)) _
    _ = ENNReal.ofReal (∑ k ∈ s, w k) * m := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg hw]
    _ ≤ m := mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hw1)

/-- The probability that `sup_{t ≤ T} |Yₜ|` reaches `a + b` is at most `emerySup` at the level `a`
plus the probability that `|Y₀|` reaches `b`: take the integrand `1` on `(0, T]`. -/
theorem measure_supUpTo_le_emerySup_add (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (a b : ℝ≥0∞) :
    P {ω | a + b ≤ supUpTo T Y ω} ≤ emerySup 𝓕 P T a Y + P {ω | b ≤ ‖Y 0 ω‖ₑ} := by
  obtain ⟨V, hV, hVi⟩ := exists_simpleProcess_Ioc_zero 𝓕 T
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((measure_union_le _ _).trans (add_le_add_left
    (measure_le_emerySup Y T a (V := V) fun t ω ↦ ?_) _))
  · by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h
    refine absurd (show a + b ≤ _ from hω) (not_le.2 (lt_of_le_of_lt
      (supUpTo_le_iff.2 fun t ht ↦ ?_) (ENNReal.add_lt_add h.1 h.2)))
    have h1 := enorm_le_supUpTo (simpleInt V Y) ht ω
    rw [hVi, min_eq_right ht] at h1
    calc ‖Y t ω‖ₑ = ‖(Y t ω - Y 0 ω) + Y 0 ω‖ₑ := by rw [sub_add_cancel]
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add_left h1 _)
  · rw [hV]
    by_cases h : t ∈ Ioc 0 T <;> simp [h]

/-- If `Y` and `Z` agree up to `ρ`, the integrals of `Y` on `[0, T]` are large only if those of `Z`
are, or if `ρ ≤ T`. -/
theorem emerySup_le_add_of_agree {ρ : Ω → WithTop ℝ≥0}
    (h : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → Y t ω = Z t ω) (T : ℝ≥0) (ε : ℝ≥0∞) :
    emerySup 𝓕 P T ε Y ≤ P {ω | ρ ω ≤ T} + emerySup 𝓕 P T ε Z := by
  refine emerySup_le_iff.2 fun V hV ↦ (measure_supUpTo_le_add (ρ := ρ) ?_ T ε).trans
    (add_le_add_right (measure_le_emerySup Z T ε hV) _)
  filter_upwards [h] with ω hω t ht
  exact simpleInt_congr_of_forall_le V fun s hs ↦ hω s ((WithTop.coe_le_coe.2 hs).trans ht)

/-! ### Émery convergence -/

/-- **Émery convergence** of the processes `Yₙ` to `Y`, the convergence of the semimartingale
topology. For all `T` and `ε > 0` the probability that `sup_{t ≤ T} |∫₀ᵗ V d(Yₙ - Y)|` reaches `ε`
tends to `0` uniformly over the simple predictable `V` with `|V| ≤ 1`, and the probability that
`|Yₙ 0 - Y 0|` reaches `ε` tends to `0`. For a finite measure and adapted right-continuous processes
it is convergence for Émery's distance, `tendstoEmery_iff_tendsto_emeryEDist`. -/
def TendstoEmery (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Yn : κ → ℝ≥0 → Ω → ℝ) (l : Filter κ)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ emerySup 𝓕 P T ε (Yn i - Y)) l (𝓝 0) ∧
    Tendsto (fun i ↦ P {ω | ε ≤ ‖(Yn i - Y) 0 ω‖ₑ}) l (𝓝 0)

/-- For Émery convergence it is enough that the probabilities at each level `ε > 0` are eventually
at most `ε`. -/
theorem tendstoEmery_of_eventually_le
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in l, emerySup 𝓕 P T ε (Yn i - Y) ≤ ε)
    (h0 : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in l, P {ω | ε ≤ ‖(Yn i - Y) 0 ω‖ₑ} ≤ ε) :
    TendstoEmery 𝓕 P Yn l Y := by
  refine fun T ε hε ↦ ⟨ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_,
    ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_⟩
  · filter_upwards [h T (min ε δ) (lt_min hε hδ)] with i hi
    exact (emerySup_anti T (min_le_left _ _) _).trans (hi.trans (min_le_right _ _))
  · filter_upwards [h0 (min ε δ) (lt_min hε hδ)] with i hi
    exact (measure_mono fun ω hω ↦ (min_le_left ε δ).trans hω).trans (hi.trans (min_le_right _ _))

/-- **Émery convergence is stronger than uniform convergence on bounded time intervals in
probability.** -/
theorem TendstoEmery.tendstoUcp (h : TendstoEmery 𝓕 P Yn l Y) : TendstoUcp P Yn l Y := by
  intro T ε hε
  have h1 := h T (ε / 2) (ENNReal.half_pos hε.ne')
  have h2 := h1.1.add h1.2
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
    fun i ↦ ?_
  simpa only [ENNReal.add_halves] using
    measure_supUpTo_le_emerySup_add (𝓕 := 𝓕) (P := P) (Yn i - Y) T (ε / 2) (ε / 2)

/-- **An Émery limit is unique** up to indistinguishability. -/
theorem TendstoEmery.ae_eq [l.NeBot] (h : TendstoEmery 𝓕 P Yn l Y) (h' : TendstoEmery 𝓕 P Yn l Z) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω :=
  h.tendstoUcp.ae_eq h'.tendstoUcp

/-- A constant family converges. -/
theorem tendstoEmery_const (Y : ℝ≥0 → Ω → ℝ) : TendstoEmery 𝓕 P (fun _ : κ ↦ Y) l Y := by
  refine fun T ε hε ↦ ⟨?_, ?_⟩
  · simp only [sub_self, emerySup_zero 𝓕 P T hε, tendsto_const_nhds]
  · simp [hε.ne', tendsto_const_nhds]

/-- Émery convergence to `Y` is Émery convergence of the differences to `0`. -/
theorem tendstoEmery_iff_sub :
    TendstoEmery 𝓕 P Yn l Y ↔ TendstoEmery 𝓕 P (fun i ↦ Yn i - Y) l 0 := by
  simp only [TendstoEmery, sub_zero]

/-- Émery convergence passes to subsequences, and along every map which tends to `l`. -/
theorem TendstoEmery.comp (h : TendstoEmery 𝓕 P Yn l Y) {κ' : Type*} {l' : Filter κ'}
    {φ : κ' → κ} (hφ : Tendsto φ l' l) : TendstoEmery 𝓕 P (fun k ↦ Yn (φ k)) l' Y :=
  fun T ε hε ↦ ⟨(h T ε hε).1.comp hφ, (h T ε hε).2.comp hφ⟩

/-- If every subsequence has a further subsequence with the Émery limit `Y`, then `Yₙ → Y`. -/
theorem tendstoEmery_of_subseq_tendstoEmery [l.IsCountablyGenerated]
    (h : ∀ ns : ℕ → κ, Tendsto ns atTop l →
      ∃ ms : ℕ → ℕ, TendstoEmery 𝓕 P (fun n ↦ Yn (ns (ms n))) atTop Y) :
    TendstoEmery 𝓕 P Yn l Y := fun T ε hε ↦
  ⟨tendsto_of_subseq_tendsto fun ns hns ↦ (h ns hns).imp fun _ hm ↦ (hm T ε hε).1,
    tendsto_of_subseq_tendsto fun ns hns ↦ (h ns hns).imp fun _ hm ↦ (hm T ε hε).2⟩

/-- Émery convergence depends on the processes only up to indistinguishability. -/
theorem TendstoEmery.congr (h : TendstoEmery 𝓕 P Yn l Y)
    (hn : ∀ i, ∀ᵐ ω ∂P, ∀ t, Yn i t ω = Zn i t ω) (h0 : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) :
    TendstoEmery 𝓕 P Zn l Z := by
  have e (i : κ) : ∀ᵐ ω ∂P, ∀ t, (Yn i - Y) t ω = (Zn i - Z) t ω := by
    filter_upwards [hn i, h0] with ω h1 h2 t
    simp only [Pi.sub_apply, h1, h2]
  refine fun T ε hε ↦ ⟨(h T ε hε).1.congr fun i ↦ emerySup_congr_ae (e i) T ε,
    (h T ε hε).2.congr fun i ↦ measure_congr ?_⟩
  filter_upwards [e i] with ω hω
  exact iff_of_eq (congrArg (fun x : ℝ ↦ ε ≤ ‖x‖ₑ) (hω 0))

/-- Émery convergence of sums. -/
theorem TendstoEmery.add (h : TendstoEmery 𝓕 P Yn l Y) (h' : TendstoEmery 𝓕 P Zn l Z) :
    TendstoEmery 𝓕 P (fun i ↦ Yn i + Zn i) l (Y + Z) := by
  intro T ε hε
  have h1 := h T (ε / 2) (ENNReal.half_pos hε.ne')
  have h2 := h' T (ε / 2) (ENNReal.half_pos hε.ne')
  have e (i : κ) : Yn i + Zn i - (Y + Z) = (Yn i - Y) + (Zn i - Z) := by abel
  have h3 := h1.1.add h2.1
  have h4 := h1.2.add h2.2
  rw [add_zero] at h3 h4
  simp only [e, ← supUpTo_zero_left] at h4 ⊢
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
    fun i ↦ emerySup_add_le T ε _ _, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun _ ↦ zero_le) fun i ↦ measure_le_add_supUpTo_le 0 _ _ ε⟩

/-- Émery convergence of multiples. -/
theorem TendstoEmery.const_smul (h : TendstoEmery 𝓕 P Yn l Y) (a : ℝ) :
    TendstoEmery 𝓕 P (fun i ↦ a • Yn i) l (a • Y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa only [zero_smul] using tendstoEmery_const (0 : ℝ≥0 → Ω → ℝ)
  intro T ε hε
  have h1 := h T (ε / ‖a‖ₑ) (ENNReal.div_pos hε.ne' eNorm_ne_top)
  simp only [← smul_sub, emerySup_smul T ε ha, ← supUpTo_zero_left, supUpTo_smul,
    ← ENNReal.div_le_iff' (eNorm_ne_zero.2 ha) eNorm_ne_top] at h1 ⊢
  exact h1

/-- Émery convergence of differences. -/
theorem TendstoEmery.sub (h : TendstoEmery 𝓕 P Yn l Y) (h' : TendstoEmery 𝓕 P Zn l Z) :
    TendstoEmery 𝓕 P (fun i ↦ Yn i - Zn i) l (Y - Z) := by
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using h.add (h'.const_smul (-1))

/-- **`emerySup` sees only the increments**: subtracting the initial value changes nothing. -/
theorem emerySup_sub_initial (T : ℝ≥0) (ε : ℝ≥0∞) (Y : ℝ≥0 → Ω → ℝ) :
    emerySup 𝓕 P T ε (fun t ω ↦ Y t ω - Y 0 ω) = emerySup 𝓕 P T ε Y := by
  have h (V : SimpleProcess ℝ 𝓕) : simpleInt V (fun t ω ↦ Y t ω - Y 0 ω) = simpleInt V Y := by
    ext t ω
    simp only [simpleInt, simpleIntegral_apply, sub_sub_sub_cancel_right]
  simp only [emerySup, h]

/-- Émery convergence passes to the increments since the time `0`. -/
theorem TendstoEmery.sub_initial (h : TendstoEmery 𝓕 P Yn l Y) :
    TendstoEmery 𝓕 P (fun i t ω ↦ Yn i t ω - Yn i 0 ω) l fun t ω ↦ Y t ω - Y 0 ω := by
  have e (i : κ) : ((fun t ω ↦ Yn i t ω - Yn i 0 ω) - fun t ω ↦ Y t ω - Y 0 ω)
      = fun t ω ↦ (Yn i - Y) t ω - (Yn i - Y) 0 ω := by
    ext t ω
    simp only [Pi.sub_apply]
    ring
  refine fun T ε hε ↦ ⟨by simpa only [e, emerySup_sub_initial] using (h T ε hε).1, ?_⟩
  simp [hε.ne', tendsto_const_nhds]

/-- Émery convergence of finite sums. -/
theorem tendstoEmery_finsetSum {ι : Type*} (s : Finset ι) {Yn : ι → κ → ℝ≥0 → Ω → ℝ}
    {Y : ι → ℝ≥0 → Ω → ℝ} (h : ∀ j ∈ s, TendstoEmery 𝓕 P (Yn j) l (Y j)) :
    TendstoEmery 𝓕 P (fun i ↦ ∑ j ∈ s, Yn j i) l (∑ j ∈ s, Y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendstoEmery_const (0 : ℝ≥0 → Ω → ℝ)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-! ### The values at the end of the interval, and finite variation -/

/-- **The value at the time `T` controls the supremum up to `T`.** For an adapted right-continuous
`Y`, a bound for the probabilities that `|∫₀ᵀ V dY|` exceeds `r`, uniform over the simple `V` with
`|V| ≤ 1`, is one for the probabilities that `sup_{t ≤ T} |∫₀ᵗ V dY|` exceeds `r`: stop at the first
time of a grid at which the level is exceeded. -/
theorem measure_lt_supUpTo_simpleInt_le_of_forall (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsRightContinuous (Y · ω)) {r C : ℝ≥0∞}
    (h : ∀ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ 1) → P {ω | r < ‖simpleInt V Y T ω‖ₑ} ≤ C)
    {V : SimpleProcess ℝ 𝓕} (hV : ∀ t ω, |V t ω| ≤ 1) :
    P {ω | r < supUpTo T (simpleInt V Y) ω} ≤ C := by
  classical
  refine measure_lt_supUpTo_le (fun ω ↦ isRightContinuous_simpleInt V (hc ω)) fun D ↦ ?_
  obtain ⟨t, N, ht⟩ := exists_isGrid (endpoints V ∪ D) T
  have hVE : endpoints V ⊆ endpoints V ∪ D := Finset.subset_union_left
  -- the holdings of `V` as long as the integral has not exceeded the level at a grid point
  set A : ℕ → Set Ω := fun i ↦ {ω | ∀ j ≤ i, ‖simpleInt V Y (t j) ω‖ₑ ≤ r} with hA
  have hAm (i : ℕ) : MeasurableSet[𝓕 (t i)] (A i) := by
    have e : A i = ⋂ j ∈ Iic i, {ω | ‖simpleInt V Y (t j) ω‖ₑ ≤ r} := by
      ext ω
      simp [hA]
    rw [e]
    let : MeasurableSpace Ω := 𝓕 (t i)
    exact .biInter (to_countable _) fun j hj ↦ ((stronglyAdapted_simpleInt V ha (t j)).mono
      (𝓕.mono (ht.mono hj))).measurable.eNorm measurableSet_Iic
  have hW1 (i : ℕ) (ω : Ω) : ‖(A i).indicator (V (t (i + 1))) ω‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans (hV _ _)
  obtain ⟨U, hU, hUi⟩ := exists_stepProcess (𝓕 := 𝓕) t ht.mono
    (fun i ↦ (A i).indicator (V (t (i + 1))))
    (fun i ↦ (ht.stronglyMeasurable hVE i).measurable.indicator (hAm i))
    (fun i ↦ ⟨1, hW1 i⟩) N
  refine le_trans (measure_mono ?_) (h U fun s ω ↦ ?_)
  · rintro ω ⟨s, hs, hsT, hr⟩
    obtain ⟨n, hn, rfl⟩ := ht.exists_eq (Finset.mem_union_right _ hs) hsT
    have hex : ∃ n, r < ‖simpleInt V Y (t n) ω‖ₑ := ⟨n, hr⟩
    have hmN : Nat.find hex ≤ N := (Nat.find_min' hex hr).trans hn
    refine (Nat.find_spec hex).trans_eq (congrArg _ (Eq.trans ?_ (hUi Y T ω).symm))
    rw [ht.simpleInt_eq hVE, ← Finset.sum_subset (Finset.range_subset_range.2 hmN) fun i _ hi ↦ ?_]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiA : ω ∈ A i := fun j hj ↦ not_lt.1 (Nat.find_min hex
        (hj.trans_lt (Finset.mem_range.1 hi)))
      rw [indicator_of_mem hiA, min_eq_left (ht.le _), min_eq_left (ht.le _)]
    · have hiA : ω ∉ A i := fun hcon ↦ (Nat.find_spec hex).not_ge
        (hcon _ (not_lt.1 fun h ↦ hi (Finset.mem_range.2 h)))
      rw [indicator_of_notMem hiA, zero_mul]
  · rw [hU]
    by_cases hex : ∃ i ∈ Finset.range N, s ∈ Ioc (t i) (t (i + 1))
    · obtain ⟨i, hi, hsi⟩ := hex
      have hdj (j : ℕ) (hji : j ≠ i) : s ∉ Ioc (t j) (t (j + 1)) := fun hsj ↦
        (Monotone.pairwise_disjoint_on_Ioc_succ ht.mono hji).le_bot ⟨hsj, hsi⟩
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ indicator_of_notMem (hdj j hji) _,
        indicator_of_mem hsi]
      exact hW1 i ω
    · rw [Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (fun hs ↦ hex ⟨i, hi, hs⟩) _, abs_zero]
      exact zero_le_one

/-- **Émery convergence, by the values at the ends of the intervals**: for adapted right-continuous
processes `Yₙ → Y` in the Émery sense if and only if the probability that `|∫₀ᵀ V d(Yₙ - Y)|`
reaches `ε` tends to `0` for all `T` and `ε > 0`, uniformly over the simple `V` with `|V| ≤ 1`, and
the initial values converge in probability. -/
theorem tendstoEmery_iff_iSup_measure_simpleInt (hYn : ∀ i, StronglyAdapted 𝓕 (Yn i))
    (hYnc : ∀ i ω, IsRightContinuous (Yn i · ω)) (hY : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsRightContinuous (Y · ω)) :
    TendstoEmery 𝓕 P Yn l Y ↔ ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun i ↦ ⨆ V : SimpleProcess ℝ 𝓕, ⨆ _ : ∀ t ω, |V t ω| ≤ 1,
        P {ω | ε ≤ ‖simpleInt V (Yn i - Y) T ω‖ₑ}) l (𝓝 0) ∧
      Tendsto (fun i ↦ P {ω | ε ≤ ‖(Yn i - Y) 0 ω‖ₑ}) l (𝓝 0) := by
  refine ⟨fun h T ε hε ↦ ⟨?_, (h T ε hε).2⟩, fun h T ε hε ↦ ⟨?_, (h T ε hε).2⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T ε hε).1
      (fun _ ↦ zero_le) fun i ↦ iSup₂_mono fun V _ ↦ measure_mono fun ω hω ↦ ?_
    exact le_trans (show ε ≤ _ from hω) (enorm_le_supUpTo _ le_rfl ω)
  · obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T δ hδ).1
      (fun _ ↦ zero_le) fun i ↦ emerySup_le_iff.2 fun V hV ↦ ?_
    refine (measure_mono fun ω hω ↦ hδε.trans_le hω).trans
      (measure_lt_supUpTo_simpleInt_le_of_forall ((hYn i).sub hY)
        (fun ω x ↦ (hYnc i ω x).sub (hYc ω x)) (fun W hW ↦ ?_) hV)
    exact (measure_mono fun ω hω ↦ (show δ < _ from hω).le).trans
      (le_iSup₂ (f := fun (V : SimpleProcess ℝ 𝓕) (_ : ∀ t ω, |V t ω| ≤ 1) ↦
        P {ω | δ ≤ ‖simpleInt V (Yn i - Y) T ω‖ₑ}) W hW)

/-- The elementary integrals of `V` with `|V| ≤ 1` are at most the variation of the path. -/
theorem supUpTo_simpleInt_le_eVariationOn (V : SimpleProcess ℝ 𝓕) (hV : ∀ t ω, |V t ω| ≤ 1)
    (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    supUpTo T (simpleInt V Y) ω ≤ eVariationOn (Y · ω) (Icc 0 T) := by
  refine supUpTo_le_iff.2 fun t ht ↦ ?_
  obtain ⟨s, N, hs⟩ := exists_isGrid (endpoints V) t
  rw [← hs.eq_of_le N le_rfl, hs.simpleInt_eq subset_rfl]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
    (eVariationOn.sum_le (f := (Y · ω)) (n := N) hs.mono fun k ↦ ⟨zero_le, (hs.le k).trans ht⟩))
  rw [eNorm_mul, eDist_eq_eNorm_sub]
  refine mul_le_of_le_one_left' ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_one.2 (hV _ _)

/-- **Convergence in variation implies Émery convergence.** If the variation of `Yₙ - Y` on each
`[0, T]` and the initial value tend to `0` in probability, then `Yₙ → Y` in the Émery sense. No
measurability is asked. -/
theorem tendstoEmery_of_eVariationOn (h : ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun i ↦ P {ω | ε ≤ eVariationOn ((Yn i - Y) · ω) (Icc 0 T)}) l (𝓝 0))
    (h0 : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ P {ω | ε ≤ ‖(Yn i - Y) 0 ω‖ₑ}) l (𝓝 0)) :
    TendstoEmery 𝓕 P Yn l Y :=
  fun T ε hε ↦ ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T ε hε)
    (fun _ ↦ zero_le) fun _ ↦ emerySup_le_iff.2 fun V hV ↦ measure_mono fun ω hω ↦
      le_trans (show ε ≤ _ from hω) (supUpTo_simpleInt_le_eVariationOn V hV _ T ω), h0 ε hε⟩

/-! ### Dominated convergence and all predictable integrands -/

section Operator

variable (hI : IsIntegralOperator 𝓕 P X I)
include hI

/-- **Dominated convergence is uniform over the predictable multipliers.** Let predictable `Dₙ`
with `|Dₙ| ≤ K` tend to `0` pointwise, for a locally bounded `K`. Then `∫ G Dₙ dX` tends to `0`
uniformly on `[0, T]` in probability, uniformly over all predictable `G` with `|G| ≤ 1`. -/
theorem IsIntegralOperator.eventually_forall_measure_le {Dn : ℕ → ℝ≥0 × Ω → ℝ}
    (hDn : ∀ n, StronglyMeasurable[𝓕.predictable] (Dn n)) (hK : IsLocallyBounded 𝓕 P K)
    (hle : ∀ n z, |Dn n z| ≤ K z) (hlim : ∀ z, Tendsto (fun n ↦ Dn n z) atTop (𝓝 0)) (T : ℝ≥0)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G → (∀ z, |G z| ≤ 1) →
      P {ω | ε ≤ supUpTo T (I (G * Dn n)) ω} ≤ δ := by
  -- for each `n` a multiplier which violates the bound, if there is one
  have h1 (n : ℕ) : ∃ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G ∧ (∀ z, |G z| ≤ 1) ∧
      (P {ω | ε ≤ supUpTo T (I (G * Dn n)) ω} ≤ δ →
        ∀ G : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] G → (∀ z, |G z| ≤ 1) →
          P {ω | ε ≤ supUpTo T (I (G * Dn n)) ω} ≤ δ) := by
    by_contra! hcon
    obtain ⟨-, G, hG, hG1, h⟩ := hcon 0 stronglyMeasurable_const fun _ ↦ by simp
    exact h.not_ge (hcon G hG hG1).1
  choose G hG hG1 h using h1
  have h2 := (hI.tendsto (fun n ↦ G n * Dn n) 0 K (fun n ↦ (hG n).mul (hDn n))
    stronglyMeasurable_const hK (fun n z ↦ ?_) fun z ↦ ?_).congr (Z := 0)
      (fun _ ↦ .of_forall fun _ _ ↦ rfl) hI.zero_integrand_ae_eq
  · filter_upwards [h2.eventually_le T hε hδ] with n hn
    exact h n (by simpa only [sub_zero] using hn)
  · rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hG1 n z)).trans (hle n z)
  · refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (hlim z).abs)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hG1 n z)

/-- **Dominated convergence of stochastic integrals in the Émery sense.** Let predictable `Hₙ` tend
to `H` pointwise, with `|Hₙ| ≤ K` for one locally bounded `K`. Then `∫ Hₙ dX → ∫ H dX` in the Émery
sense, for every process `X` that has an integral operator. -/
theorem IsIntegralOperator.tendstoEmery
    {Hn : ℕ → ℝ≥0 × Ω → ℝ} (hHn : ∀ n, StronglyMeasurable[𝓕.predictable] (Hn n))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hK : IsLocallyBounded 𝓕 P K)
    (hle : ∀ n z, |Hn n z| ≤ K z) (hlim : ∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) :
    TendstoEmery 𝓕 P (fun n ↦ I (Hn n)) atTop (I H) := by
  have hle' (z : ℝ≥0 × Ω) : |H z| ≤ K z := le_of_tendsto' (hlim z).abs fun n ↦ hle n z
  have hHb : IsLocallyBounded 𝓕 P H := hK.of_tendsto hle hlim
  have hHnb (n : ℕ) : IsLocallyBounded 𝓕 P (Hn n) :=
    hK.of_abs_le fun z ↦ (hle n z).trans (le_abs_self _)
  refine tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ .of_forall fun n ↦ ?_
  · have h1 := hI.eventually_forall_measure_le (Dn := fun n ↦ Hn n + (-1 : ℝ) • H)
      (fun n ↦ (hHn n).add (hH.const_smul (-1 : ℝ))) (hK.add hK) (fun n z ↦ ?_) (fun z ↦ ?_) T hε hε
    · filter_upwards [h1] with n hn
      refine emerySup_le_iff.2 fun V hV ↦ (measure_mono_ae ?_).trans
        (hn _ V.isStronglyPredictable fun z ↦ hV z.1 z.2)
      have hVm : StronglyMeasurable[𝓕.predictable] (Function.uncurry ⇑V) := V.isStronglyPredictable
      have hVb := isLocallyBounded_simpleProcess (P := P) V
      filter_upwards [hI.simpleInt_ae_eq V (hHn n) (hHnb n), hI.simpleInt_ae_eq V hH hHb,
        hI.add_smul (-1) _ _ (hVm.mul (hHn n)) (hVb.mul (hHnb n)) (hVm.mul hH) (hVb.mul hHb)]
        with ω h1 h2 h3 hω
      refine (show ε ≤ _ from hω).trans_eq (iSup_congr fun t ↦ ?_)
      rw [mul_add, mul_smul_comm, h3, ← h1, ← h2, simpleInt, simpleInt,
        SimpleProcess.integral_sub_right, Pi.sub_apply, Pi.sub_apply, neg_one_mul, sub_eq_add_neg]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
      exact (abs_add_le _ _).trans (add_le_add (hle n z) ((abs_neg _).trans_le (hle' z)))
    · simpa using (hlim z).add_const (-H z)
  · have h0 : ∀ᵐ ω ∂P, ω ∉ {ω | ε ≤ ‖(I (Hn n) - I H) 0 ω‖ₑ} := by
      filter_upwards [hI.zero_ae_eq (hHn n) (hHnb n), hI.zero_ae_eq hH hHb] with ω h1 h2
      simp [h1, h2, hε.ne']
    exact (measure_eq_zero_iff_ae_notMem.2 h0).trans_le zero_le

/-- **Simple integrands with a common bound are dense**: for a predictable `H` with `|H| ≤ c` there
are simple processes with the same bound whose integrals are close to `∫ H dX`. Nothing is asked of
`X` except that it has an integral operator. -/
theorem IsIntegralOperator.exists_simpleProcess_measure_le
    (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ} (hc : ∀ z, |H z| ≤ c) (T : ℝ≥0)
    (hε : 0 < ε) : ∃ V : SimpleProcess ℝ 𝓕, (∀ t ω, |V t ω| ≤ c) ∧
      P {ω | ε ≤ supUpTo T (simpleInt V X - I H) ω} ≤ ε := by
  have hm (V : SimpleProcess ℝ 𝓕) : StronglyMeasurable[𝓕.predictable] (Function.uncurry ⇑V) :=
    V.isStronglyPredictable
  have hsub (V : SimpleProcess ℝ 𝓕) {H : ℝ≥0 × Ω → ℝ} (hb : ∃ c, ∀ z, |H z| ≤ c) :
      IsLocallyBounded 𝓕 P (Function.uncurry ⇑V - H) := by
    obtain ⟨c, hc⟩ := hb
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using
      (isLocallyBounded_simpleProcess V).add ((isLocallyBounded_of_bounded hc).const_mul (-1))
  have hadd {A B : ℝ≥0 × Ω → ℝ} (hA : StronglyMeasurable[𝓕.predictable] A)
      (hAb : IsLocallyBounded 𝓕 P A) (hB : StronglyMeasurable[𝓕.predictable] B)
      (hBb : IsLocallyBounded 𝓕 P B) (a : ℝ) (ε : ℝ≥0∞) :
      P {ω | ε ≤ supUpTo T (I (A + a • B)) ω} ≤ P {ω | ε / 2 ≤ supUpTo T (I A) ω}
        + P {ω | ε / 2 ≤ ‖a‖ₑ * supUpTo T (I B) ω} := by
    refine (measure_mono_ae ?_).trans ((measure_le_add_supUpTo_le T (I A) (a • I B) ε).trans_eq
      (by simp only [supUpTo_smul]))
    filter_upwards [hI.add_smul a A B hA hAb hB hBb] with ω h1 h2
    refine (show ε ≤ _ from h2).trans_eq (iSup_congr fun t ↦ ?_)
    rw [h1, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  -- first without the common bound, but uniformly over the predictable multipliers
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ∃ V : SimpleProcess ℝ 𝓕, ∀ M : ℝ≥0 × Ω → ℝ,
      StronglyMeasurable[𝓕.predictable] M → (∀ z, |M z| ≤ 1) →
        P {ω | ε ≤ supUpTo T (I (M * (Function.uncurry ⇑V - H))) ω} ≤ ε := by
    refine predictable_induction_of_bounded (𝓕 := 𝓕) (C := fun H ↦ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ V : SimpleProcess ℝ 𝓕, ∀ M : ℝ≥0 × Ω → ℝ, StronglyMeasurable[𝓕.predictable] M →
        (∀ z, |M z| ≤ 1) → P {ω | ε ≤ supUpTo T (I (M * (Function.uncurry ⇑V - H))) ω} ≤ ε)
      (fun V ε hε ↦ ⟨V, fun M _ _ ↦ ?_⟩) (fun a H G hH hHb hG hGb h h' ε hε ↦ ?_)
      (fun Hn H c hHn hH hc hlim h ε hε ↦ ?_) hH ⟨c, hc⟩
    · rw [sub_self, mul_zero]
      refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
      filter_upwards [hI.zero_integrand_ae_eq] with ω hω
      simp [supUpTo, hω, hε.ne']
    · have hε2 := ENNReal.half_pos hε.ne'
      have ha : ‖a‖ₑ + 1 ≠ ∞ := by finiteness
      obtain ⟨V, hV⟩ := h (ε / 2) hε2
      obtain ⟨W, hW⟩ := h' (min (ε / 2) (ε / 2 / (‖a‖ₑ + 1)))
        (lt_min hε2 (ENNReal.div_pos hε2.ne' ha))
      refine ⟨V + a • W, fun M hM hM1 ↦ ?_⟩
      have hMb := isLocallyBounded_of_bounded (𝓕 := 𝓕) (P := P) hM1
      have e : M * (Function.uncurry ⇑(V + a • W) - (H + a • G))
          = M * (Function.uncurry ⇑V - H) + a • (M * (Function.uncurry ⇑W - G)) := by
        funext z
        simp only [Function.uncurry, SimpleProcess.coe_add, SimpleProcess.coe_smul, Pi.mul_apply,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e]
      refine (hadd (hM.mul ((hm V).sub hH)) (hMb.mul (hsub V hHb))
        (hM.mul ((hm W).sub hG)) (hMb.mul (hsub W hGb)) a ε).trans
          ((add_le_add (hV M hM hM1) (le_trans (measure_mono fun ω hω ↦ ?_)
            ((hW M hM hM1).trans (min_le_left _ _)))).trans_eq (ENNReal.add_halves ε))
      refine (min_le_right _ _).trans ((ENNReal.div_le_iff' (by simp) ha).2 ?_)
      exact (show ε / 2 ≤ _ from hω).trans (mul_le_mul' le_self_add le_rfl)
    · have hε2 := ENNReal.half_pos hε.ne'
      have hHc (z : ℝ≥0 × Ω) : |H z| ≤ c := le_of_tendsto' (hlim z).abs fun n ↦ hc n z
      have hDc (n : ℕ) (z : ℝ≥0 × Ω) : |(Hn n - H) z| ≤ c + c :=
        (abs_sub _ _).trans (add_le_add (hc n z) (hHc z))
      obtain ⟨n, hn⟩ := (hI.eventually_forall_measure_le (Dn := fun n ↦ Hn n - H)
        (K := fun _ ↦ c + c) (fun n ↦ (hHn n).sub hH)
        (isLocallyBounded_of_bounded (c := |c + c|) fun _ ↦ le_rfl) hDc
        (fun z ↦ by simpa using (hlim z).sub_const (H z)) T hε2 hε2).exists
      obtain ⟨V, hV⟩ := h n (ε / 2) hε2
      refine ⟨V, fun M hM hM1 ↦ ?_⟩
      have hMb := isLocallyBounded_of_bounded (𝓕 := 𝓕) (P := P) hM1
      have e : M * (Function.uncurry ⇑V - H)
          = M * (Function.uncurry ⇑V - Hn n) + (1 : ℝ) • (M * (Hn n - H)) := by
        rw [one_smul, ← mul_add, sub_add_sub_cancel]
      rw [e]
      refine (hadd (hM.mul ((hm V).sub (hHn n))) (hMb.mul (hsub V ⟨c, hc n⟩))
        (hM.mul ((hHn n).sub hH)) (hMb.mul (isLocallyBounded_of_bounded (hDc n))) 1 ε).trans
          ((add_le_add (hV M hM hM1) ?_).trans_eq (ENNReal.add_halves ε))
      simpa only [eNorm_one, one_mul] using hn M hM hM1
  obtain ⟨V, hV⟩ := key ε hε
  rcases isEmpty_or_nonempty (ℝ≥0 × Ω) with he | ⟨⟨z⟩⟩
  · have : IsEmpty Ω := ⟨fun ω ↦ he.false (0, ω)⟩
    exact ⟨V, fun t ω ↦ (he.false (t, ω)).elim, by simp [Measure.eq_zero_of_isEmpty P]⟩
  -- cut the values off at the levels `-c` and `c`
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc z)
  obtain ⟨W, hW⟩ := exists_simpleProcess_comp V (measurable_clampM c)
    (clampM_eq_self (by simpa using hc0)) (clampM_abs_le hc0)
  refine ⟨W, fun t ω ↦ by rw [hW]; exact clampM_abs_le hc0 _, ?_⟩
  have hle (z : ℝ≥0 × Ω) : |(Function.uncurry ⇑W - H) z| ≤ |(Function.uncurry ⇑V - H) z| := by
    simp only [Pi.sub_apply, Function.uncurry, hW]
    exact clampM_dist_le (hc z)
  have hVm := (hm V).sub hH
  have hWm := (hm W).sub hH
  have h1 := hV ((Function.uncurry ⇑W - H) / (Function.uncurry ⇑V - H)) (hWm.div hVm) fun z ↦ by
    rw [Pi.div_apply, abs_div]
    exact div_le_one_of_le₀ (hle z) (abs_nonneg _)
  have e : (Function.uncurry ⇑W - H) / (Function.uncurry ⇑V - H) * (Function.uncurry ⇑V - H)
      = Function.uncurry ⇑W + (-1 : ℝ) • H := by
    funext z
    rw [Pi.mul_apply, Pi.div_apply, div_mul_cancel_of_imp fun h ↦ abs_nonpos_iff.1
      ((hle z).trans_eq (by rw [h, abs_zero])), neg_one_smul, sub_eq_add_neg]
  rw [e] at h1
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [hI.simple W, hI.add_smul (-1) _ H W.isStronglyPredictable
    (isLocallyBounded_simpleProcess W) hH (isLocallyBounded_of_bounded hc)] with ω h2 h3 hω
  refine (show ε ≤ _ from hω).trans_eq (iSup_congr fun t ↦ ?_)
  rw [h3, h2, Pi.sub_apply, Pi.sub_apply, neg_one_mul, sub_eq_add_neg]

/-- **The supremum may be taken over all predictable integrands**: for predictable `H` with
`|H| ≤ c`, the probability that `sup_{t ≤ T} |∫₀ᵗ H dX|` reaches `ε` is at most the supremum for the
simple integrands at each smaller level. -/
theorem IsIntegralOperator.measure_le_emerySup_of_abs_le
    (hH : StronglyMeasurable[𝓕.predictable] H) {c : ℝ} (hc : 0 < c) (hHc : ∀ z, |H z| ≤ c)
    (T : ℝ≥0) (hδ : δ < ε) :
    P {ω | ε ≤ supUpTo T (I H) ω} ≤ emerySup 𝓕 P T (δ / ENNReal.ofReal c) X := by
  obtain ⟨ε', hδε', hε'ε⟩ := exists_between hδ
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
  have hr' : (0 : ℝ≥0∞) < min (r : ℝ≥0∞) (ε' - δ) :=
    lt_min (ENNReal.coe_pos.2 hr) (tsub_pos_of_lt hδε')
  obtain ⟨V, hV, h⟩ := hI.exists_simpleProcess_measure_le hH hHc T hr'
  have e : I H = simpleInt V X + (I H - simpleInt V X) := by abel
  calc P {ω | ε ≤ supUpTo T (I H) ω}
      ≤ P {ω | δ + (ε' - δ) ≤ supUpTo T (simpleInt V X + (I H - simpleInt V X)) ω} := by
        rw [← e, add_tsub_cancel_of_le hδε'.le]
        exact measure_mono fun ω hω ↦ hε'ε.le.trans hω
    _ ≤ _ := (measure_add_le_supUpTo_le T _ _ _ _).trans (add_le_add
        (MathFinLib.measure_le_emerySup_of_abs_le X T δ hc hV)
          (le_trans (measure_mono fun ω hω ↦ ?_) (h.trans (min_le_left _ _))))
  rw [mem_ofPred_eq, supUpTo_sub_comm] at hω
  exact (min_le_right _ _).trans hω

/-- The case of predictable integrands with values in `[-1, 1]`. -/
theorem IsIntegralOperator.measure_le_emerySup
    (hH : StronglyMeasurable[𝓕.predictable] H) (hH1 : ∀ z, |H z| ≤ 1) (T : ℝ≥0) (hδ : δ < ε) :
    P {ω | ε ≤ supUpTo T (I H) ω} ≤ emerySup 𝓕 P T δ X := by
  simpa using hI.measure_le_emerySup_of_abs_le hH one_pos hH1 T hδ

end Operator

/-- **Dominated convergence for `stochInt` in the Émery sense.** Let predictable `Hₙ` tend to `H`
pointwise, with `|Hₙ| ≤ K` for one locally bounded `K`. Then `stochInt 𝓕 P X Hₙ` tends to
`stochInt 𝓕 P X H` in the Émery sense. This holds for every `X`, since `stochInt` is `0` when `X`
has no integral operator. -/
theorem tendstoEmery_stochInt (X : ℝ≥0 → Ω → ℝ) {Hn : ℕ → ℝ≥0 × Ω → ℝ}
    (hHn : ∀ n, StronglyMeasurable[𝓕.predictable] (Hn n))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hK : IsLocallyBounded 𝓕 P K)
    (hle : ∀ n z, |Hn n z| ≤ K z) (hlim : ∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) :
    TendstoEmery 𝓕 P (fun n ↦ stochInt 𝓕 P X (Hn n)) atTop (stochInt 𝓕 P X H) := by
  by_cases h : ∃ I, IsIntegralOperator 𝓕 P X I
  · exact (isIntegralOperator_stochInt h).tendstoEmery hHn hH hK hle hlim
  · have e (H : ℝ≥0 × Ω → ℝ) : stochInt 𝓕 P X H = 0 := dite_eq_right fun h' ↦ h h'.1
    simpa only [e] using tendstoEmery_const (0 : ℝ≥0 → Ω → ℝ)

/-! ### Continuity in the integrator -/

/-- **Multiples of an integrator are continuous in the factor**: if `aᵢ → a`, then `aᵢ X → a X` in
the Émery sense, for an integrator `X` and a finite measure. -/
theorem IsIntegrator.tendstoEmery_smul [IsFiniteMeasure P] (hX : IsIntegrator 𝓕 P X) {a : κ → ℝ}
    {b : ℝ} (ha : Tendsto a l (𝓝 b)) : TendstoEmery 𝓕 P (fun i ↦ a i • X) l (b • X) := by
  have h0 : Tendsto (fun i ↦ ‖a i - b‖ₑ) l (𝓝 0) := by
    simpa using (ha.sub_const b).eNorm
  refine tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ ?_
  · obtain ⟨ν, hν⟩ := hX.control T
    have := hν.finite
    obtain ⟨δ, hδ, h1⟩ := hν.small 1 ε hε
    have h2 : Tendsto (fun i ↦ ‖a i - b‖ₑ * ν univ) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const h0 (.inr (measure_ne_top ν univ))
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 δ hδ,
      ENNReal.tendsto_nhds_zero.1 h0 1 one_pos] with i hi hi1
    refine emerySup_le_iff.2 fun V hV ↦ ?_
    have hle (t : ℝ≥0) (ω : Ω) : ‖((a i - b) • V) t ω‖ₑ ≤ ‖a i - b‖ₑ := by
      rw [SimpleProcess.coe_smul, Pi.smul_apply, Pi.smul_apply, eNorm_smul]
      exact mul_le_of_le_one_right' ((Real.eNorm_eq_ofReal_abs _).trans_le
        (ENNReal.ofReal_le_one.2 (hV t ω)))
    have e : simpleInt V (a i • X - b • X) = simpleInt ((a i - b) • V) X := by
      rw [← sub_smul, simpleInt, simpleInt, SimpleProcess.integral_smul_left,
        SimpleProcess.integral_smul_right]
    rw [e]
    refine h1 _ (fun t ω ↦ ENNReal.ofReal_le_one.1 ?_) ((lintegral_mono fun z ↦ hle z.1 z.2).trans
      ((lintegral_const _).trans_le hi))
    exact (Real.eNorm_eq_ofReal_abs _).symm.trans_le ((hle t ω).trans hi1)
  · -- the initial value is bounded outside a small event
    have h1 : TendstoInMeasure P (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • X 0) atTop fun _ ↦ 0 :=
      tendstoInMeasure_of_tendsto_ae
        (fun n ↦ (((hX.adapted 0).mono (𝓕.le 0)).const_smul _).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1 : ℝ)
            tendsto_natCast_atTop_atTop)).mul_const (X 0 ω))
    obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 (h1 1 one_pos) ε hε).exists
    have h2 : Tendsto (fun i ↦ ‖a i - b‖ₑ * ‖(n : ℝ) + 1‖ₑ) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const h0 (.inr (eNorm_ne_top (x := (n : ℝ) + 1)))
    filter_upwards [h2.eventually (gt_mem_nhds hε)] with i hi
    refine (measure_mono fun ω hω ↦ ?_).trans hn
    have hpos : (0 : ℝ) < n + 1 := by positivity
    rw [mem_ofPred_eq, eDist_eq_eNorm_sub, sub_zero]
    change 1 ≤ ‖((n : ℝ) + 1)⁻¹ • X 0 ω‖ₑ
    rw [eNorm_smul, eNorm_inv hpos.ne', mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (.inl (eNorm_ne_zero.2 hpos.ne')) (.inl eNorm_ne_top), one_mul]
    by_contra! hcon
    refine absurd (show ε ≤ _ from hω) (not_le.2 (lt_of_le_of_lt ?_ hi))
    rw [← sub_smul, Pi.smul_apply, Pi.smul_apply, eNorm_smul]
    exact mul_le_mul_right hcon.le _

/-- **The integrals against integrators which tend to `0`** tend to `0`, uniformly over the
integrands below one locally bounded process. -/
theorem tendstoEmery_zero_of_isIntegralOperator [IsFiniteMeasure P]
    {I : κ → (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} (hI : ∀ i, IsIntegralOperator 𝓕 P (Yn i) (I i))
    (h : TendstoEmery 𝓕 P Yn l 0) {Hn : κ → ℝ≥0 × Ω → ℝ}
    (hHn : ∀ i, StronglyMeasurable[𝓕.predictable] (Hn i)) (hK : IsLocallyBounded 𝓕 P K)
    (hle : ∀ i z, |Hn i z| ≤ K z) : TendstoEmery 𝓕 P (fun i ↦ I i (Hn i)) l 0 := by
  have hHnb (i : κ) : IsLocallyBounded 𝓕 P (Hn i) :=
    hK.of_abs_le fun z ↦ (hle i z).trans (le_abs_self _)
  refine tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ .of_forall fun i ↦ ?_
  · have hε2 := ENNReal.half_pos hε.ne'
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨ρ, c, hρ, hc⟩ := id hK
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hρ.tendsto_measure_le T) _ hε2).exists
    have hτ := hρ.isStoppingTime k
    have hb : 0 < max (c k) 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
    have h1 := (h T (δ / ENNReal.ofReal (max (c k) 0 + 1))
      (ENNReal.div_pos hδ.ne' ENNReal.ofReal_ne_top)).1
    simp only [sub_zero] at h1 ⊢
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 _ hε2] with i hi
    refine emerySup_le_iff.2 fun V hV ↦ ?_
    have hVm : StronglyMeasurable[𝓕.predictable] (Function.uncurry ⇑V) := V.isStronglyPredictable
    have hVH := hVm.mul (hHn i)
    have hVb := (isLocallyBounded_simpleProcess (P := P) V).mul (hHnb i)
    -- up to `ρ k` the integrand is bounded
    refine (measure_supUpTo_le_add (ρ := ρ k)
      (Z := I i (cutIoc (ρ k) (Function.uncurry ⇑V * Hn i))) ?_ T ε).trans ((add_le_add hk
        (((hI i).measure_le_emerySup_of_abs_le (stronglyMeasurable_cutIoc hτ hVH) hb (fun z ↦ ?_) T
          hδε).trans hi)).trans_eq (ENNReal.add_halves ε))
    · filter_upwards [(hI i).simpleInt_ae_eq V (hHn i) (hHnb i),
        (hI i).stoppedProcess_ae_eq hτ hVH hVb] with ω h2 h3 t ht
      rw [h2, h3, stoppedProcess_eq_of_le ht]
    · refine (abs_cutIoc_le_max (c := c k) (fun ω t h0 ht ↦ ?_) z).trans (le_add_of_nonneg_right
        zero_le_one)
      rw [Pi.mul_apply, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hV t ω)).trans ((hle i _).trans
        ((le_abs_self _).trans (hc k ω t h0 ht)))
  · refine (measure_eq_zero_iff_ae_notMem.2 ?_).trans_le zero_le
    filter_upwards [(hI i).zero_ae_eq (hHn i) (hHnb i)] with ω h1
    simp [h1, hε.ne']

/-- The same for `stochInt`. -/
theorem TendstoEmery.stochInt_zero [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hYn : ∀ i, IsIntegrator 𝓕 P (Yn i)) (h : TendstoEmery 𝓕 P Yn l 0) {Hn : κ → ℝ≥0 × Ω → ℝ}
    (hHn : ∀ i, StronglyMeasurable[𝓕.predictable] (Hn i)) (hK : IsLocallyBounded 𝓕 P K)
    (hle : ∀ i z, |Hn i z| ≤ K z) :
    TendstoEmery 𝓕 P (fun i ↦ stochInt 𝓕 P (Yn i) (Hn i)) l 0 :=
  tendstoEmery_zero_of_isIntegralOperator
    (fun i ↦ isIntegralOperator_stochInt (hYn i).exists_isIntegralOperator) h hHn hK hle

/-- **The integral against a difference** of two integrators is the difference of the integrals. -/
theorem IsIntegrator.stochInt_sub_ae_eq [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hY : IsIntegrator 𝓕 P Y) (hZ : IsIntegrator 𝓕 P Z) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P (Y - Z) H t ω = stochInt 𝓕 P Y H t ω - stochInt 𝓕 P Z H t ω := by
  have e : Y - Z = Y + (-1 : ℝ) • Z := by rw [neg_one_smul, sub_eq_add_neg]
  have hD := (hY.add (hZ.const_smul (-1))).exists_isIntegralOperator
  filter_upwards [(isIntegralOperator_stochInt hD).ae_eq ((isIntegralOperator_stochInt
    hY.exists_isIntegralOperator).add ((isIntegralOperator_stochInt
      hZ.exists_isIntegralOperator).const_smul (-1))) hH hb] with ω h t
  rw [e, h t, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, neg_one_smul,
    sub_eq_add_neg]

/-- If `Yₙ → Y` and `∫ Hₙ dY → Z` in the Émery sense, then `∫ Hₙ dYₙ → Z`, for `|Hₙ| ≤ K`. -/
theorem TendstoEmery.stochInt_of_tendstoEmery [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hYn : ∀ i, IsIntegrator 𝓕 P (Yn i)) (hY : IsIntegrator 𝓕 P Y)
    (h : TendstoEmery 𝓕 P Yn l Y) {Hn : κ → ℝ≥0 × Ω → ℝ}
    (hHn : ∀ i, StronglyMeasurable[𝓕.predictable] (Hn i)) (hK : IsLocallyBounded 𝓕 P K)
    (hle : ∀ i z, |Hn i z| ≤ K z)
    (hZ : TendstoEmery 𝓕 P (fun i ↦ stochInt 𝓕 P Y (Hn i)) l Z) :
    TendstoEmery 𝓕 P (fun i ↦ stochInt 𝓕 P (Yn i) (Hn i)) l Z := by
  have hD (i : κ) : IsIntegrator 𝓕 P (Yn i - Y) := by
    simpa only [neg_one_smul, ← sub_eq_add_neg] using (hYn i).add (hY.const_smul (-1))
  refine ((tendstoEmery_iff_sub.1 h).stochInt_zero hD hHn hK hle |>.add hZ).congr (fun i ↦ ?_)
    (.of_forall fun ω t ↦ by rw [zero_add])
  filter_upwards [(hYn i).stochInt_sub_ae_eq hY (hHn i)
    (hK.of_abs_le fun z ↦ (hle i z).trans (le_abs_self _))] with ω h1 t
  rw [Pi.add_apply, Pi.add_apply, h1, sub_add_cancel]

/-- **The integral is continuous in the integrator**: if integrators `Yₙ` tend to an integrator `Y`
in the Émery sense, then `∫ H dYₙ → ∫ H dY` in the Émery sense, for predictable locally bounded `H`,
a finite measure and a complete filtration. -/
theorem TendstoEmery.stochInt_integrator [IsFiniteMeasure P] [𝓕.IsComplete P]
    (hYn : ∀ i, IsIntegrator 𝓕 P (Yn i)) (hY : IsIntegrator 𝓕 P Y)
    (h : TendstoEmery 𝓕 P Yn l Y) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hb : IsLocallyBounded 𝓕 P H) :
    TendstoEmery 𝓕 P (fun i ↦ stochInt 𝓕 P (Yn i) H) l (stochInt 𝓕 P Y H) :=
  h.stochInt_of_tendstoEmery hYn hY (fun _ ↦ hH) (hb.of_abs_le fun z ↦ (abs_abs (H z)).le)
    (fun _ _ ↦ le_rfl) (tendstoEmery_const _)

/-- **Joint continuity**: let integrators `Yₙ` tend to an integrator `Y` in the Émery sense, and let
predictable `Hₙ` tend to `H` pointwise with `|Hₙ| ≤ K` for one locally bounded `K`. Then
`∫ Hₙ dYₙ → ∫ H dY` in the Émery sense, for a finite measure and a complete filtration. -/
theorem TendstoEmery.stochInt_of_dominated [IsFiniteMeasure P] [𝓕.IsComplete P]
    {Yn : ℕ → ℝ≥0 → Ω → ℝ} (hYn : ∀ n, IsIntegrator 𝓕 P (Yn n)) (hY : IsIntegrator 𝓕 P Y)
    (h : TendstoEmery 𝓕 P Yn atTop Y) {Hn : ℕ → ℝ≥0 × Ω → ℝ}
    (hHn : ∀ n, StronglyMeasurable[𝓕.predictable] (Hn n))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hK : IsLocallyBounded 𝓕 P K)
    (hle : ∀ n z, |Hn n z| ≤ K z) (hlim : ∀ z, Tendsto (fun n ↦ Hn n z) atTop (𝓝 (H z))) :
    TendstoEmery 𝓕 P (fun n ↦ stochInt 𝓕 P (Yn n) (Hn n)) atTop (stochInt 𝓕 P Y H) :=
  h.stochInt_of_tendstoEmery hYn hY hHn hK hle (tendstoEmery_stochInt Y hHn hH hK hle hlim)

/-! ### Limits of integrators, completeness -/

/-- **An Émery limit of integrators is an integrator**, if it is adapted and càdlàg. The measure
need not be finite and the filtration need not be complete. -/
theorem IsIntegrator.of_tendstoEmery [l.NeBot] (hYn : ∀ i, IsIntegrator 𝓕 P (Yn i))
    (h : TendstoEmery 𝓕 P Yn l Y) (ha : StronglyAdapted 𝓕 Y) (hc : ∀ ω, IsCadlag (Y · ω)) :
    IsIntegrator 𝓕 P Y := by
  refine ⟨ha, hc, fun T ↦ ?_⟩
  -- one sequence of the approximating integrators, with a common control measure
  have h2 (m : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ m := ENNReal.pow_pos (by simp) m
  choose i hi using fun m ↦ (ENNReal.tendsto_nhds_zero.1 (h T _ (h2 m)).1 _ (h2 m)).exists
  obtain ⟨ν, hν⟩ := exists_forall_isControlMeasure (S := fun _ ↦ T) fun m ↦ (hYn (i m)).control T
  refine ⟨ν, (hν 0).finite, fun c ε hε ↦ ?_⟩
  have hε2 := ENNReal.half_pos hε.ne'
  have hb : 0 < max c 1 := lt_max_of_lt_right one_pos
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).eventually (gt_mem_nhds (lt_min hε2
      (ENNReal.div_pos hε2.ne' (ENNReal.ofReal_ne_top (r := max c 1)))))).exists
  obtain ⟨δ, hδ, hV⟩ := (hν m).small c (ε / 2) hε2
  refine ⟨δ, hδ, fun V hVc hVδ ↦ ?_⟩
  have e : simpleInt V Y = simpleInt V (Y - Yn (i m)) + simpleInt V (Yn (i m)) := by
    rw [simpleInt, simpleInt, ← SimpleProcess.integral_add_right, sub_add_cancel]
  rw [e]
  refine (measure_le_add_supUpTo_le T _ _ ε).trans ((add_le_add ?_ (hV V hVc hVδ)).trans_eq
    (ENNReal.add_halves ε))
  refine (measure_le_emerySup_of_abs_le _ T _ hb fun t ω ↦ (hVc t ω).trans (le_max_left _ _)).trans
    ((emerySup_anti T (hm.le.trans (min_le_right _ _)) _).trans ?_)
  rw [emerySup_sub_comm]
  exact (hi m).trans (hm.le.trans (min_le_left _ _))

/-- **Completeness.** An Émery–Cauchy sequence of adapted càdlàg processes has an adapted càdlàg
Émery limit, if the filtration is complete. -/
theorem exists_tendstoEmery_of_cauchy [𝓕.IsComplete P] {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (ha : ∀ n, StronglyAdapted 𝓕 (Yn n)) (hc : ∀ n ω, IsCadlag (Yn n · ω))
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      emerySup 𝓕 P T ε (Yn m - Yn n) ≤ ε ∧ P {ω | ε ≤ ‖(Yn m - Yn n) 0 ω‖ₑ} ≤ ε) :
    ∃ Y : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      TendstoEmery 𝓕 P Yn atTop Y := by
  obtain ⟨Y, hYa, hYc, hY⟩ := exists_tendstoUcp_of_cauchy (P := P) ha hc fun T ε hε ↦ by
    obtain ⟨N, hN⟩ := h T (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := measure_supUpTo_le_emerySup_add (𝓕 := 𝓕) (P := P) (Yn m - Yn n) T (ε / 2) (ε / 2)
    rw [ENNReal.add_halves] at h1
    exact h1.trans ((add_le_add (hN m hm n hn).1 (hN m hm n hn).2).trans_eq (ENNReal.add_halves ε))
  refine ⟨Y, hYa, hYc, tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ ?_⟩
  · have hε2 := ENNReal.half_pos hε.ne'
    obtain ⟨N, hN⟩ := h T (ε / 2) hε2
    filter_upwards [eventually_ge_atTop N] with n hn
    refine emerySup_le_iff.2 fun V hV ↦ ?_
    -- replace `Y` by `Yₘ` and let `m → ∞`
    have h1 := ((hY.simpleInt V) T (ε / 2) hε2).const_add (ε / 2)
    rw [add_zero] at h1
    refine le_trans (ge_of_tendsto h1 ?_) ENNReal.half_le_self
    filter_upwards [eventually_ge_atTop N] with m hm
    have e : simpleInt V (Yn n - Y)
        = simpleInt V (Yn n - Yn m) + (simpleInt V (Yn m) - simpleInt V Y) := by
      simp only [simpleInt, SimpleProcess.integral_sub_right, sub_add_sub_cancel]
    rw [e]
    exact (measure_le_add_supUpTo_le T _ _ ε).trans (add_le_add_left
      ((measure_le_emerySup _ T _ hV).trans (hN n hn m hm).1) _)
  · simpa only [supUpTo_zero_left] using hY.eventually_le 0 hε hε

/-- **The integrators are complete** for the Émery convergence, if the filtration is complete: an
Émery–Cauchy sequence of integrators has an integrator as its limit. -/
theorem exists_isIntegrator_tendstoEmery_of_cauchy [𝓕.IsComplete P] {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, IsIntegrator 𝓕 P (Yn n))
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      emerySup 𝓕 P T ε (Yn m - Yn n) ≤ ε ∧ P {ω | ε ≤ ‖(Yn m - Yn n) 0 ω‖ₑ} ≤ ε) :
    ∃ Y, IsIntegrator 𝓕 P Y ∧ TendstoEmery 𝓕 P Yn atTop Y :=
  have ⟨Y, ha, hc, hY⟩ := exists_tendstoEmery_of_cauchy (fun n ↦ (hYn n).adapted)
    (fun n ↦ (hYn n).cadlag) h
  ⟨Y, .of_tendstoEmery hYn hY ha hc, hY⟩

/-! ### Change of measure and of the filtration, stopping, locality -/

/-- **Change of measure**: Émery convergence passes to every finite measure `Q ≪ P`. -/
theorem TendstoEmery.of_absolutelyContinuous [IsFiniteMeasure Q] (h : TendstoEmery 𝓕 P Yn l Y)
    (hQ : Q ≪ P) : TendstoEmery 𝓕 Q Yn l Y := by
  refine tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ ?_
  · obtain ⟨δ, hδ, h1⟩ := exists_forall_measure_le_of_absolutelyContinuous hQ hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (h T ε hε).1 δ hδ] with i hi
    exact emerySup_le_iff.2 fun V hV ↦ h1 _ ((measure_le_emerySup _ T ε hV).trans hi)
  · obtain ⟨δ, hδ, h1⟩ := exists_forall_measure_le_of_absolutelyContinuous hQ hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (h 0 ε hε).2 δ hδ] with i hi using h1 _ hi

/-- Émery convergence passes to smaller filtrations. -/
theorem TendstoEmery.of_le (h : TendstoEmery 𝓕 P Yn l Y) (hle : 𝓖 ≤ 𝓕) :
    TendstoEmery 𝓖 P Yn l Y :=
  fun T ε hε ↦ ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T ε hε).1
    (fun _ ↦ zero_le) fun i ↦ emerySup_le_iff.2 fun V hV ↦
      measure_le_emerySup (Yn i - Y) T ε (V := simpleLift hle V) hV, (h T ε hε).2⟩

/-- Stopping does not increase `emerySup`. The time `τ` may be any function. -/
theorem emerySup_stoppedProcess_le (T : ℝ≥0) (ε : ℝ≥0∞) (Y : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) : emerySup 𝓕 P T ε (stoppedProcess Y τ) ≤ emerySup 𝓕 P T ε Y := by
  refine emerySup_le_iff.2 fun V hV ↦ (measure_mono fun ω hω ↦ ?_).trans
    (measure_le_emerySup Y T ε hV)
  rw [mem_ofPred_eq, simpleInt, ← SimpleProcess.stoppedProcess_integral] at hω
  exact hω.trans (supUpTo_stoppedProcess_le T _ τ ω)

/-- Stopping at a fixed time `T` keeps the elementary integrals small: up to any time `S` they are
controlled by the elementary integrals up to `T` of the process itself. -/
theorem emerySup_stoppedProcess_const_le (Y : ℝ≥0 → Ω → ℝ) (S T : ℝ≥0) (ε : ℝ≥0∞) :
    emerySup 𝓕 P S ε (stoppedProcess Y fun _ ↦ T) ≤ emerySup 𝓕 P T ε Y := by
  refine emerySup_le_iff.2 fun V hV ↦ (measure_mono fun ω hω ↦ le_trans (show ε ≤ _ from hω)
    (supUpTo_le_iff.2 fun t _ ↦ ?_)).trans (measure_le_emerySup Y T ε hV)
  have e : simpleInt V (stoppedProcess Y fun _ ↦ T) t ω = simpleInt V Y (min t T) ω := by
    simp only [simpleInt, simpleIntegral_apply, stoppedProcess, ← WithTop.coe_min, coe_untopA,
      min_assoc]
  rw [e]
  exact enorm_le_supUpTo _ (min_le_right _ _) ω

/-- Stopping keeps Émery convergence. The time `τ` may be any function. -/
theorem TendstoEmery.stoppedProcess (h : TendstoEmery 𝓕 P Yn l Y) (τ : Ω → WithTop ℝ≥0) :
    TendstoEmery 𝓕 P (fun i ↦ MeasureTheory.stoppedProcess (Yn i) τ) l
      (MeasureTheory.stoppedProcess Y τ) := by
  refine fun T ε hε ↦ ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h T ε hε).1
    (fun _ ↦ zero_le) fun i ↦ emerySup_stoppedProcess_le T ε (Yn i - Y) τ, ?_⟩
  simpa [MeasureTheory.stoppedProcess] using (h T ε hε).2

/-- **Émery convergence is local**: it holds if and only if it holds for the processes stopped at
`τₖ`, for each `k`, where `τₖ` is a prelocalizing sequence and `P` is finite. -/
theorem tendstoEmery_iff_stoppedProcess [IsFiniteMeasure P] {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsPreLocalizingSequence 𝓕 τ P) :
    TendstoEmery 𝓕 P Yn l Y ↔ ∀ k, TendstoEmery 𝓕 P (fun i ↦ stoppedProcess (Yn i) (τ k)) l
      (stoppedProcess Y (τ k)) := by
  refine ⟨fun h k ↦ h.stoppedProcess (τ k), fun h ↦ tendstoEmery_of_eventually_le
    (fun T ε hε ↦ ?_) fun ε hε ↦ ?_⟩
  · have hε2 := ENNReal.half_pos hε.ne'
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 (hτ.tendsto_measure_le T) _ hε2).exists
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (h k T ε hε).1 _ hε2] with i hi
    refine (emerySup_le_add_of_agree (ρ := τ k) (.of_forall fun ω t ht ↦ ?_) T ε).trans
      ((add_le_add hk hi).trans_eq (ENNReal.add_halves ε))
    simp only [Pi.sub_apply, stoppedProcess_eq_of_le ht]
  · have h1 := (h 0 0 ε hε).2
    exact ENNReal.tendsto_nhds_zero.1 (by simpa [stoppedProcess] using h1) ε hε

/-! ### Émery's distance -/

/-- The elementary integral `∫_{[0, t]} V dY` with the value `V 0 * Y 0` at the time `0`. -/
noncomputable def simpleIntIcc (V : SimpleProcess ℝ 𝓕) (Y : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  (fun _ ω ↦ V 0 ω * Y 0 ω) + simpleInt V Y

/-- **Émery's distance** of two processes: the supremum over the simple `V` with `|V| ≤ 1` of
`∑ₙ 2⁻ⁿ E[1 ∧ sup_{t ≤ n} |∫_{[0, t]} V d(Y - Z)|]`, where `n` runs from `1` on. -/
noncomputable def emeryEDist (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Y Z : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ⨆ V : SimpleProcess ℝ 𝓕, ⨆ _ : ∀ t ω, |V t ω| ≤ 1,
    ∑' n : ℕ, 2⁻¹ ^ (n + 1) * ∫⁻ ω, min 1 (supUpTo (n + 1) (simpleIntIcc V (Y - Z)) ω) ∂P

/-- One simple `V` with `|V| ≤ 1` is bounded by Émery's distance. -/
theorem le_emeryEDist (P : Measure Ω) (Y Z : ℝ≥0 → Ω → ℝ) {V : SimpleProcess ℝ 𝓕}
    (hV : ∀ t ω, |V t ω| ≤ 1) : ∑' n : ℕ, 2⁻¹ ^ (n + 1) *
      ∫⁻ ω, min 1 (supUpTo (n + 1) (simpleIntIcc V (Y - Z)) ω) ∂P ≤ emeryEDist 𝓕 P Y Z :=
  le_iSup₂ (f := fun (V : SimpleProcess ℝ 𝓕) (_ : ∀ t ω, |V t ω| ≤ 1) ↦ ∑' n : ℕ, 2⁻¹ ^ (n + 1) *
    ∫⁻ ω, min 1 (supUpTo (n + 1) (simpleIntIcc V (Y - Z)) ω) ∂P) V hV

/-- The integral over closed intervals is additive in the integrator. -/
theorem simpleIntIcc_add (V : SimpleProcess ℝ 𝓕) (Y Z : ℝ≥0 → Ω → ℝ) :
    simpleIntIcc V (Y + Z) = simpleIntIcc V Y + simpleIntIcc V Z := by
  funext t ω
  simp only [simpleIntIcc, simpleInt, SimpleProcess.integral_add_right, Pi.add_apply]
  ring

/-- The value of a simple process at the time `0` may be changed, and the elementary integral stays
the same. -/
private lemma exists_simpleProcess_apply_zero (V : SimpleProcess ℝ 𝓕) (hV : ∀ t ω, |V t ω| ≤ 1)
    {a : Ω → ℝ} (ha : StronglyMeasurable[𝓕 0] a) (ha1 : ∀ ω, |a ω| ≤ 1) :
    ∃ W : SimpleProcess ℝ 𝓕, (∀ t ω, |W t ω| ≤ 1) ∧ ∀ Y : ℝ≥0 → Ω → ℝ,
      simpleIntIcc W Y = (fun _ ω ↦ a ω * Y 0 ω) + simpleInt V Y := by
  let W : SimpleProcess ℝ 𝓕 := { V with
    valueBot := a
    measurable_valueBot := ha.measurable
    bounded_valueBot := ⟨1, ha1⟩ }
  have hW0 (ω : Ω) : W 0 ω = a ω := by
    rw [SimpleProcess.apply_eq]
    simp [W, Finsupp.sum]
  refine ⟨W, fun t ω ↦ ?_, fun Y ↦ ?_⟩
  · rcases (zero_le (a := t)).eq_or_lt with rfl | ht
    · rw [hW0]
      exact ha1 ω
    · have hWt : W t ω = V t ω := by
        rw [SimpleProcess.apply_eq, SimpleProcess.apply_eq]
        simp [W, ht.ne']
      rw [hWt]
      exact hV t ω
  · funext t ω
    simp only [simpleIntIcc, Pi.add_apply, hW0]
    rfl

private lemma measurable_supUpTo_simpleIntIcc (V : SimpleProcess ℝ 𝓕) (ha : StronglyAdapted 𝓕 Y)
    (hc : ∀ ω, IsRightContinuous (Y · ω)) (T : ℝ≥0) :
    Measurable (supUpTo T (simpleIntIcc V Y)) := by
  have h0 : StronglyMeasurable[𝓕 0] fun ω ↦ V 0 ω * Y 0 ω :=
    ((V.isStronglyPredictable.stronglyAdapted) 0).mul (ha 0)
  refine (measurable_supUpTo (𝓕 := 𝓕) (fun t ↦ ?_) (fun ω x ↦ ?_) T).mono (𝓕.le T) le_rfl
  · exact (h0.mono (𝓕.mono zero_le)).add (stronglyAdapted_simpleInt V ha t)
  · exact continuousWithinAt_const.add (isRightContinuous_simpleInt V (hc ω) x)

/-- The distance of a process to itself is `0`. -/
theorem emeryEDist_self (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ) :
    emeryEDist 𝓕 P Y Y = 0 := by
  have h (V : SimpleProcess ℝ 𝓕) (T : ℝ≥0) (ω : Ω) : supUpTo T (simpleIntIcc V 0) ω = 0 :=
    le_antisymm (supUpTo_le_iff.2 fun t _ ↦ by simp [simpleIntIcc, simpleIntegral_apply]) zero_le
  simp [emeryEDist, h]

/-- Émery's distance is symmetric. -/
theorem emeryEDist_comm (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Y Z : ℝ≥0 → Ω → ℝ) :
    emeryEDist 𝓕 P Y Z = emeryEDist 𝓕 P Z Y := by
  have h (V : SimpleProcess ℝ 𝓕) (T : ℝ≥0) (ω : Ω) :
      supUpTo T (simpleIntIcc V (Y - Z)) ω = supUpTo T (simpleIntIcc V (Z - Y)) ω := by
    refine iSup_congr fun t ↦ ?_
    rw [← eNorm_neg]
    congr 1
    simp only [simpleIntIcc, simpleInt, SimpleProcess.integral_sub_right, Pi.add_apply,
      Pi.sub_apply]
    ring
  simp only [emeryEDist, h]

/-- The triangle inequality for Émery's distance, for `X` and `Y` adapted and right-continuous. -/
theorem emeryEDist_triangle (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsRightContinuous (X · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsRightContinuous (Y · ω)) (Z : ℝ≥0 → Ω → ℝ) :
    emeryEDist 𝓕 P X Z ≤ emeryEDist 𝓕 P X Y + emeryEDist 𝓕 P Y Z := by
  refine iSup₂_le fun V hV ↦ ?_
  refine le_trans ?_ (add_le_add (le_emeryEDist P X Y hV) (le_emeryEDist P Y Z hV))
  rw [← tsum_add]
  refine tsum_le_tsum fun n ↦ ?_
  rw [← mul_add, ← lintegral_add_left (measurable_const.min (measurable_supUpTo_simpleIntIcc V
    (hX.sub hY) (fun ω x ↦ (hXc ω x).sub (hYc ω x)) _))]
  refine mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _
  have e : X - Z = (X - Y) + (Y - Z) := by abel
  rw [e, simpleIntIcc_add]
  refine (min_le_min le_rfl (supUpTo_add_le _ _ _ ω)).trans ?_
  rcases le_total 1 (supUpTo (n + 1) (simpleIntIcc V (X - Y)) ω) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans le_self_add
  · rw [min_eq_right h]
    rcases le_total 1 (supUpTo (n + 1) (simpleIntIcc V (Y - Z)) ω) with h' | h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans le_add_self
    · rw [min_eq_right h']
      exact min_le_right _ _

/-- The sum of `2⁻¹ ^ k` over `k > N` is `2⁻¹ ^ N`. -/
theorem _root_.ENNReal.tsum_two_inv_pow_add_add_one (N : ℕ) :
    ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + N + 1) = 2⁻¹ ^ N := by
  simp only [add_assoc, pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.one_sub_inv_two, inv_inv, pow_one]
  rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- Émery's distance is small if the probabilities `emerySup` and the initial value are. -/
theorem emeryEDist_le (Y Z : ℝ≥0 → Ω → ℝ) (N : ℕ) (δ : ℝ≥0∞) :
    emeryEDist 𝓕 P Y Z ≤ (δ + 2⁻¹ ^ N) * P univ
      + (P {ω | δ / 2 ≤ ‖(Y - Z) 0 ω‖ₑ} + emerySup 𝓕 P N (δ / 2) (Y - Z)) := by
  refine iSup₂_le fun V hV ↦ ?_
  set D := Y - Z
  set s : ℕ → Ω → ℝ≥0∞ := fun n ↦ supUpTo (n + 1) (simpleIntIcc V D) with hs
  set b := δ * P univ + (P {ω | δ / 2 ≤ ‖D 0 ω‖ₑ} + emerySup 𝓕 P N (δ / 2) D) with hb
  have h1 {n : ℕ} (hn : n < N) : ∫⁻ ω, min 1 (s n ω) ∂P ≤ b := by
    have h2 : P {ω | δ ≤ supUpTo N (simpleIntIcc V D) ω}
        ≤ P {ω | δ / 2 ≤ ‖D 0 ω‖ₑ} + emerySup 𝓕 P N (δ / 2) D := by
      refine (measure_le_add_supUpTo_le N _ _ δ).trans (add_le_add (measure_mono fun ω hω ↦
        (show δ / 2 ≤ _ from hω).trans (supUpTo_le_iff.2 fun t _ ↦ ?_))
          (measure_le_emerySup D _ _ hV))
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (hV 0 ω))
    calc ∫⁻ ω, min 1 (s n ω) ∂P
        ≤ ∫⁻ ω, (δ + {ω | δ ≤ supUpTo N (simpleIntIcc V D) ω}.indicator 1 ω) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases h : δ ≤ supUpTo N (simpleIntIcc V D) ω
          · rw [indicator_of_mem (s := {ω | δ ≤ supUpTo N (simpleIntIcc V D) ω}) h]
            exact (min_le_left _ _).trans le_add_self
          · refine (min_le_right _ _).trans (le_trans ?_ ((not_le.1 h).le.trans le_self_add))
            exact supUpTo_mono (by exact_mod_cast hn) _ ω
      _ ≤ b := by
          rw [lintegral_add_left measurable_const, lintegral_const]
          exact add_le_add le_rfl ((lintegral_indicator_one_le _).trans h2)
  have h2 (n : ℕ) : ∫⁻ ω, min 1 (s n ω) ∂P ≤ P univ := by
    simpa using lintegral_mono (μ := P) fun ω ↦ min_le_left 1 (s n ω)
  calc ∑' n : ℕ, 2⁻¹ ^ (n + 1) * ∫⁻ ω, min 1 (s n ω) ∂P
      = ∑ n ∈ Finset.range N, 2⁻¹ ^ (n + 1) * ∫⁻ ω, min 1 (s n ω) ∂P
        + ∑' n : ℕ, 2⁻¹ ^ (n + N + 1) * ∫⁻ ω, min 1 (s (n + N) ω) ∂P :=
        (CompleteLattice.summable.sum_add_tsum_nat_add' (f := fun n ↦
          2⁻¹ ^ (n + 1) * ∫⁻ ω, min 1 (s n ω) ∂P)).symm
    _ ≤ ∑' n : ℕ, 2⁻¹ ^ (n + 1) * b + ∑' n : ℕ, 2⁻¹ ^ (n + N + 1) * P univ := by
        refine add_le_add ((Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_le_tsum _))
          (tsum_le_tsum fun n ↦ mul_le_mul_right (h2 _) _)
        exact mul_le_mul_right (h1 (Finset.mem_range.1 hn)) _
    _ = _ := by
        have h3 := ENNReal.tsum_two_inv_pow_add_add_one 0
        simp only [add_zero, pow_zero] at h3
        simp only [ENNReal.tsum_mul_right, ENNReal.tsum_two_inv_pow_add_add_one, h3, one_mul, hb]
        ring

/-- **All predictable integrands give the same distance.** Let `I` be an integral operator of
`Y - Z`, for a finite measure. Then Émery's distance is also the supremum over all predictable `H`
with `|H| ≤ 1`, with the integral `∫_{[0, t]} H d(Y - Z)` in the place of the elementary one. This
is the definition of Émery (1979). -/
theorem IsIntegralOperator.emeryEDist_eq_iSup [IsFiniteMeasure P]
    (hI : IsIntegralOperator 𝓕 P (Y - Z) I) :
    emeryEDist 𝓕 P Y Z = ⨆ (H : ℝ≥0 × Ω → ℝ) (_ : StronglyMeasurable[𝓕.predictable] H)
      (_ : ∀ z, |H z| ≤ 1), ∑' n : ℕ, 2⁻¹ ^ (n + 1) *
        ∫⁻ ω, min 1 (supUpTo (n + 1) ((fun _ ω ↦ H (0, ω) * (Y - Z) 0 ω) + I H) ω) ∂P := by
  refine le_antisymm (iSup₂_le fun V hV ↦ ?_) (iSup₂_le fun H hH ↦ iSup_le fun hH1 ↦ ?_)
  · refine le_trans (tsum_le_tsum fun n ↦ mul_le_mul_right (lintegral_mono_ae ?_) _)
      (le_iSup₂_of_le (Function.uncurry ⇑V) V.isStronglyPredictable
        (le_iSup_of_le (fun z ↦ hV z.1 z.2) le_rfl))
    filter_upwards [hI.simple V] with ω hω
    refine min_le_min le_rfl (le_of_eq (iSup_congr fun t ↦ ?_))
    simp only [simpleIntIcc, Pi.add_apply, hω, Function.uncurry]
  -- a simple `V` close to `H` on a long time interval, with the value of `H` at the time `0`
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos (ENNReal.coe_pos.2 hη).ne'
  have hPu : P univ + 1 ≠ ∞ := by finiteness
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 (by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) (.inr (measure_ne_top P univ)) :
        Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ N * P univ) atTop (𝓝 0)) _ hη2).exists
  set r : ℝ≥0∞ := η / 2 / (P univ + 1) with hr
  have hr0 : 0 < r := ENNReal.div_pos hη2.ne' hPu
  have hrP : r * P univ + r = η / 2 := by
    rw [← mul_add_one, hr, ENNReal.div_mul_cancel (by simp) hPu]
  obtain ⟨V, hV, hVH⟩ := hI.exists_simpleProcess_measure_le hH hH1 (N : ℝ≥0) hr0
  have hH0 : StronglyMeasurable[𝓕 0] fun ω ↦ H (0, ω) :=
    (show IsStronglyPredictable 𝓕 (Function.curry H) from hH).stronglyAdapted 0
  obtain ⟨W, hW, hWi⟩ := exists_simpleProcess_apply_zero V hV hH0 fun ω ↦ hH1 (0, ω)
  set D := Y - Z
  set G : ℝ≥0 → Ω → ℝ := (fun _ ω ↦ H (0, ω) * D 0 ω) + I H with hG
  set A := toMeasurable P {ω | r ≤ supUpTo N (simpleInt V D - I H) ω}
  have h1 {n : ℕ} (hn : n < N) : ∫⁻ ω, min 1 (supUpTo (n + 1) G ω) ∂P
      ≤ ∫⁻ ω, min 1 (supUpTo (n + 1) (simpleIntIcc W D) ω) ∂P + η / 2 := by
    have hAm : Measurable fun ω ↦ r + A.indicator (1 : Ω → ℝ≥0∞) ω :=
      measurable_const.add (measurable_one.indicator (measurableSet_toMeasurable _ _))
    calc ∫⁻ ω, min 1 (supUpTo (n + 1) G ω) ∂P
        ≤ ∫⁻ ω, (min 1 (supUpTo (n + 1) (simpleIntIcc W D) ω) + (r + A.indicator 1 ω)) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : ω ∈ A
          · rw [indicator_of_mem hω]
            exact (min_le_left _ _).trans (le_add_self.trans le_add_self)
          have h2 : supUpTo (n + 1) (I H - simpleInt V D) ω ≤ r := by
            rw [supUpTo_sub_comm]
            exact (supUpTo_mono (by exact_mod_cast hn) _ ω).trans
              (not_le.1 fun h ↦ hω (subset_toMeasurable P _ h)).le
          have e : G = simpleIntIcc W D + (I H - simpleInt V D) := by rw [hWi, hG]; abel
          rw [e, min_def, min_def]
          have h3 := (supUpTo_add_le (n + 1) (simpleIntIcc W D) (I H - simpleInt V D) ω).trans
            (add_le_add le_rfl (h2.trans (le_self_add (b := A.indicator 1 ω))))
          split_ifs with h4 h5 h5
          · exact le_self_add
          · exact h4.trans h3
          · exact (not_le.1 h4).le.trans le_self_add
          · exact h3
      _ ≤ _ := by
          rw [lintegral_add_right _ hAm, lintegral_add_left measurable_const,
            lintegral_const, ← hrP]
          refine add_le_add le_rfl (add_le_add le_rfl ((lintegral_indicator_one_le _).trans ?_))
          exact (measure_toMeasurable _).trans_le hVH
  have h2 (n : ℕ) : ∫⁻ ω, min 1 (supUpTo (n + 1) G ω) ∂P ≤ P univ := by
    simpa using lintegral_mono (μ := P) fun ω ↦ min_le_left 1 (supUpTo (n + 1) G ω)
  have h3 := ENNReal.tsum_two_inv_pow_add_add_one 0
  simp only [add_zero, pow_zero] at h3
  calc ∑' n : ℕ, 2⁻¹ ^ (n + 1) * ∫⁻ ω, min 1 (supUpTo (n + 1) G ω) ∂P
      = ∑ n ∈ Finset.range N, 2⁻¹ ^ (n + 1) * ∫⁻ ω, min 1 (supUpTo (n + 1) G ω) ∂P
        + ∑' n : ℕ, 2⁻¹ ^ (n + N + 1) * ∫⁻ ω, min 1 (supUpTo ((n + N : ℕ) + 1) G ω) ∂P :=
        (CompleteLattice.summable.sum_add_tsum_nat_add' (f := fun n : ℕ ↦
          2⁻¹ ^ (n + 1) * ∫⁻ ω, min 1 (supUpTo (n + 1) G ω) ∂P)).symm
    _ ≤ ∑' n : ℕ, 2⁻¹ ^ (n + 1) * (∫⁻ ω, min 1 (supUpTo (n + 1) (simpleIntIcc W D) ω) ∂P + η / 2)
        + ∑' n : ℕ, 2⁻¹ ^ (n + N + 1) * P univ :=
        add_le_add ((Finset.sum_le_sum fun n hn ↦ mul_le_mul_right
          (h1 (Finset.mem_range.1 hn)) _).trans (sum_le_tsum _))
            (tsum_le_tsum fun n ↦ mul_le_mul_right (h2 _) _)
    _ ≤ emeryEDist 𝓕 P Y Z + η / 2 + η / 2 := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_two_inv_pow_add_add_one,
          h3, one_mul]
        exact add_le_add (add_le_add (le_emeryEDist P Y Z hW) le_rfl) hN
    _ = _ := by rw [add_assoc, ENNReal.add_halves]

/-- Émery's distance controls the elementary integrals over closed intervals. -/
private lemma mul_measure_simpleIntIcc_le {V : SimpleProcess ℝ 𝓕} (hV : ∀ t ω, |V t ω| ≤ 1)
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsRightContinuous (Y · ω)) (hZ : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, IsRightContinuous (Z · ω)) {n : ℕ} (hT : T ≤ n + 1) (ε : ℝ≥0∞) :
    2⁻¹ ^ (n + 1) * (min 1 ε * P {ω | ε ≤ supUpTo T (simpleIntIcc V (Y - Z)) ω})
      ≤ emeryEDist 𝓕 P Y Z := by
  refine le_trans (le_trans (mul_le_mul_right ?_ _) (le_tsum (fun n : ℕ ↦ 2⁻¹ ^ (n + 1) *
    ∫⁻ ω, min 1 (supUpTo (n + 1) (simpleIntIcc V (Y - Z)) ω) ∂P) n)) (le_emeryEDist P Y Z hV)
  refine le_trans (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _) (mul_meas_ge_le_lintegral
    (measurable_const.min (measurable_supUpTo_simpleIntIcc V (hY.sub hZ)
      (fun ω x ↦ (hYc ω x).sub (hZc ω x)) _)) (min 1 ε))
  exact min_le_min le_rfl ((show ε ≤ _ from hω).trans (supUpTo_mono hT _ ω))

/-- The probabilities `emerySup` and the initial value are small if Émery's distance is. -/
theorem mul_emerySup_le (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsRightContinuous (Y · ω))
    (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, IsRightContinuous (Z · ω)) {n : ℕ} (hT : T ≤ n + 1)
    (ε : ℝ≥0∞) :
    2⁻¹ ^ (n + 1) * (min 1 ε * emerySup 𝓕 P T ε (Y - Z)) ≤ emeryEDist 𝓕 P Y Z ∧
      2⁻¹ ^ (n + 1) * (min 1 ε * P {ω | ε ≤ ‖(Y - Z) 0 ω‖ₑ}) ≤ emeryEDist 𝓕 P Y Z := by
  refine ⟨?_, ?_⟩
  · simp only [emerySup, ENNReal.mul_iSup]
    refine iSup₂_le fun V hV ↦ ?_
    -- the same integrand with the value `0` at the time `0`
    obtain ⟨W, hW, h⟩ := exists_simpleProcess_apply_zero V hV (a := 0) stronglyMeasurable_const
      fun _ ↦ by simp
    have e : simpleIntIcc W (Y - Z) = simpleInt V (Y - Z) := by
      rw [h]
      funext t ω
      simp
    simpa only [e] using mul_measure_simpleIntIcc_le (P := P) hW hY hYc hZ hZc hT ε
  · -- the indicator of the time `0`
    obtain ⟨U, hU, h⟩ := exists_simpleProcess_apply_zero (𝓕 := 𝓕) 0 (fun _ _ ↦ by simp) (a := 1)
      stronglyMeasurable_const fun _ ↦ by simp
    refine le_trans (mul_le_mul_right (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _) _)
      (mul_measure_simpleIntIcc_le (P := P) hU hY hYc hZ hZc hT ε)
    refine le_trans (show ε ≤ _ from hω) ((le_of_eq ?_).trans
      (enorm_le_supUpTo (simpleIntIcc U (Y - Z)) zero_le ω))
    simp [h]

/-- Émery's distance controls the notions of `TendstoEmery` uniformly. -/
theorem exists_forall_emeryEDist_le (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (hε : 0 < ε) : ∃ η : ℝ≥0∞, 0 < η ∧ ∀ Y Z : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Y →
      (∀ ω, IsRightContinuous (Y · ω)) → StronglyAdapted 𝓕 Z → (∀ ω, IsRightContinuous (Z · ω)) →
        emeryEDist 𝓕 P Y Z ≤ η →
          emerySup 𝓕 P T ε (Y - Z) ≤ ε ∧ P {ω | ε ≤ ‖(Y - Z) 0 ω‖ₑ} ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_ge T
  have hc0 : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * min 1 ε ≠ 0 :=
    mul_ne_zero (ENNReal.pow_pos (by simp) _).ne' (lt_min one_pos hε).ne'
  have hc1 : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * min 1 ε ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (by simp)) (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
  refine ⟨2⁻¹ ^ (n + 1) * min 1 ε * ε, ENNReal.mul_pos hc0 hε.ne', fun Y Z hY hYc hZ hZc h ↦ ?_⟩
  have h2 := mul_emerySup_le (P := P) hY hYc hZ hZc
    (hn.trans (le_add_of_nonneg_right zero_le_one)) ε
  simp only [← mul_assoc] at h2
  exact ⟨(ENNReal.mul_le_mul_iff_right hc0 hc1).1 (h2.1.trans h),
    (ENNReal.mul_le_mul_iff_right hc0 hc1).1 (h2.2.trans h)⟩

/-- **Émery convergence is convergence for Émery's distance**, for adapted right-continuous
processes and a finite measure. -/
theorem tendstoEmery_iff_tendsto_emeryEDist [IsFiniteMeasure P]
    (hYn : ∀ i, StronglyAdapted 𝓕 (Yn i)) (hYnc : ∀ i ω, IsRightContinuous (Yn i · ω))
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsRightContinuous (Y · ω)) :
    TendstoEmery 𝓕 P Yn l Y ↔ Tendsto (fun i ↦ emeryEDist 𝓕 P (Yn i) Y) l (𝓝 0) := by
  refine ⟨fun h ↦ ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_, fun h ↦
    tendstoEmery_of_eventually_le (fun T ε hε ↦ ?_) fun ε hε ↦ ?_⟩
  · -- one `δ` for the levels and one `N` for the tail of the series
    have hη2 := ENNReal.half_pos hη.ne'
    have h1 : Tendsto (fun N : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ N + 2⁻¹ ^ N) * P univ) atTop (𝓝 0) := by
      have h2 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
      simpa using ENNReal.Tendsto.mul_const (h2.add h2) (.inr (measure_ne_top P univ))
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 h1 _ hη2).exists
    have hδ : (0 : ℝ≥0∞) < 2⁻¹ ^ N / 2 := ENNReal.half_pos (ENNReal.pow_pos (by simp) N).ne'
    have h3 := (h N _ hδ).2.add (h N _ hδ).1
    rw [add_zero] at h3
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h3 _ hη2] with i hi
    exact (emeryEDist_le (Yn i) Y N _).trans ((add_le_add hN hi).trans_eq (ENNReal.add_halves η))
  · obtain ⟨η, hη, h1⟩ := exists_forall_emeryEDist_le 𝓕 P T hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h η hη] with i hi
    exact (h1 _ _ (hYn i) (hYnc i) hY hYc hi).1
  · obtain ⟨η, hη, h1⟩ := exists_forall_emeryEDist_le 𝓕 P 0 hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h η hη] with i hi
    exact (h1 _ _ (hYn i) (hYnc i) hY hYc hi).2

/-- The adapted càdlàg processes, as the space on which Émery's distance is a pseudometric. The
measure is a parameter because the distance depends on it. -/
def EmerySpace (𝓕 : Filtration ℝ≥0 mΩ) (_P : Measure Ω) : Type _ :=
  {Y : ℝ≥0 → Ω → ℝ // StronglyAdapted 𝓕 Y ∧ ∀ ω, IsCadlag (Y · ω)}

/-- **The semimartingale topology** on the adapted càdlàg processes, for a finite measure: the one
of Émery's distance. For an infinite measure it may be `∞` where `TendstoEmery` holds. -/
noncomputable instance : PseudoEMetricSpace (EmerySpace 𝓕 P) where
  edist Y Z := emeryEDist 𝓕 P Y.1 Z.1
  edist_self Y := emeryEDist_self 𝓕 P Y.1
  edist_comm Y Z := emeryEDist_comm 𝓕 P Y.1 Z.1
  edist_triangle X Y Z := emeryEDist_triangle X.2.1 (fun ω ↦ (X.2.2 ω).isRightContinuous) Y.2.1
    (fun ω ↦ (Y.2.2 ω).isRightContinuous) Z.1

/-- Convergence in `EmerySpace` is Émery convergence, for a finite measure. -/
theorem EmerySpace.tendsto_iff [IsFiniteMeasure P] {Yn : κ → EmerySpace 𝓕 P}
    {Y : EmerySpace 𝓕 P} : Tendsto Yn l (𝓝 Y) ↔ TendstoEmery 𝓕 P (fun i ↦ (Yn i).1) l Y.1 := by
  rw [tendstoEmery_iff_tendsto_emeryEDist (fun i ↦ (Yn i).2.1)
    (fun i ω ↦ ((Yn i).2.2 ω).isRightContinuous) Y.2.1 fun ω ↦ (Y.2.2 ω).isRightContinuous]
  exact tendsto_iff_edist_tendsto_0

/-- **The space of adapted càdlàg processes is complete** for Émery's distance, for a finite measure
and a complete filtration. -/
instance [IsFiniteMeasure P] [𝓕.IsComplete P] : CompleteSpace (EmerySpace 𝓕 P) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      emerySup 𝓕 P T ε ((u m).1 - (u n).1) ≤ ε ∧
        P {ω | ε ≤ ‖((u m).1 - (u n).1) 0 ω‖ₑ} ≤ ε := by
    obtain ⟨η, hη, h1⟩ := exists_forall_emeryEDist_le 𝓕 P T hε
    exact (EMetric.cauchySeq_iff.1 hu η hη).imp fun N hN m hm n hn ↦ h1 _ _ (u m).2.1
      (fun ω ↦ ((u m).2.2 ω).isRightContinuous) (u n).2.1
      (fun ω ↦ ((u n).2.2 ω).isRightContinuous) (hN m hm n hn).le
  obtain ⟨Y, hYa, hYc, hY⟩ := exists_tendstoEmery_of_cauchy (fun n ↦ (u n).2.1)
    (fun n ↦ (u n).2.2) h
  exact ⟨⟨Y, hYa, hYc⟩, EmerySpace.tendsto_iff.2 hY⟩

/-- **The integrators are closed** in the space of adapted càdlàg processes, for a finite
measure. -/
theorem EmerySpace.isClosed_isIntegrator [IsFiniteMeasure P] :
    IsClosed {Y : EmerySpace 𝓕 P | IsIntegrator 𝓕 P Y.1} :=
  IsSeqClosed.isClosed fun _ Y hYn h ↦
    .of_tendstoEmery hYn (EmerySpace.tendsto_iff.1 h) Y.2.1 Y.2.2

end MathFinLib
