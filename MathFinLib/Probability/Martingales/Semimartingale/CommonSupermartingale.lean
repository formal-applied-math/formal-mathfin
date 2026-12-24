/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification
public import MathFinLib.Probability.Analysis.ConvexCombinationLimit
public import MathFinLib.Probability.Martingales.DoleansMeasure
public import MathFinLib.Probability.Martingales.EquivMeasure
public import MathFinLib.Probability.Martingales.LowerBoundedLimit

/-!
# Supermartingales under all laws of a family

Let `𝒬` be a nonempty set of laws equivalent to `P`. A process which is a supermartingale on
`[0, T]` under every law of `𝒬` can be raised by an increasing process until nothing more can be
added: above each such process, if it is adapted, right-continuous and bounded below on `[0, T]`,
there is a maximal one. This is the first step to the optional decomposition theorem. The set `𝒬`
is arbitrary: no prices occur, and it need not be convex.

* Forward convex combinations of common supermartingales with one initial value and one lower bound
  converge at all times of a countable dense set. The limit of processes which increase almost as
  much as `V` between these times is `V` plus an increasing process.
* Its right limits are `V + C` with an adapted right-continuous increasing process `C`. The right
  limits need a right-continuous filtration.
* A process `V + C` which almost minimises the mean of `exp (-(V T + C T))` exists for every
  tolerance, and the limit of such processes attains the minimum. So it is maximal. ([Kramkov1996]
  takes the maximal element from Kuratowski's lemma.)

The same compactness shows that a common supermartingale which increases almost as much as a maximal
one is hardly larger at `T` (`IsMaximalSupermartingale.exists_measure_le`).

Throughout the filtration is right-continuous and complete for the probability `P`.

## Main definitions

* `MathFinLib.IsCommonSupermartingale`: a supermartingale up to `T` under every law of a set.
* `MathFinLib.IsMaximalSupermartingale`: one to which no increasing process can be added.
* `MathFinLib.IsTimeExhaustion`: finite sets of times which increase to a dense subset of `[0, T]`.

## Main results

* `MeasureTheory.supermartingale_of_setIntegral_le`: supermartingales through integrals over events.
* `MeasureTheory.supermartingale_of_forall_exists_withDensity`: a process which is a supermartingale
  under laws near `Q` is one under `Q`.
* `MeasureTheory.Supermartingale.mul_min_sub_min`: the gain of a nonnegative holding between two
  dates is a supermartingale.
* `MathFinLib.exists_convexHull_tendsto_of_supermartingale`: convex combinations which converge at
  all times of a countable set.
* `MathFinLib.integral_exp_neg_le_of_tendsto`: the mean of `exp (-f)` under such limits.
* `MathFinLib.IsCommonSupermartingale.exists_isMaximalSupermartingale`: a maximal common
  supermartingale above each one.
* `MathFinLib.IsMaximalSupermartingale.exists_measure_le`: little can be gained above a maximal one.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996], Lemma 4.2 for convex combinations of increasing
  processes, Lemma 5.1 for the maximal element, Lemma 5.2 for what can be gained above it
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], for forward convex combinations

## Tags

supermartingale, equivalent laws, maximal element, convex combinations, optional decomposition,
MSC 60G44, MSC 60G48, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-- The converse of `Supermartingale.setIntegral_le`: an adapted integrable process whose integrals
over the events known at `s` do not grow after `s` is a supermartingale. -/
theorem supermartingale_of_setIntegral_le {Ω I : Type*} {m : MeasurableSpace Ω} [Preorder I]
    {μ : Measure Ω} {𝓕 : Filtration I m} [SigmaFiniteFiltration μ 𝓕] {X : I → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 X) (hi : ∀ t, Integrable (X t) μ)
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A → ∫ ω in A, X t ω ∂μ ≤ ∫ ω in A, X s ω ∂μ) :
    Supermartingale X 𝓕 μ := by
  have h1 : Submartingale (-X) 𝓕 μ := submartingale_of_setIntegral_le ha.neg
    (fun t ↦ (hi t).neg) fun s t hst A hA ↦ by
      simp only [Pi.neg_apply, integral_neg]
      exact neg_le_neg (h s t hst A hA)
  simpa using h1.neg

section Preorder

variable {Ω I : Type*} {m : MeasurableSpace Ω} [Preorder I] {Q : Measure Ω} {𝓖 : Filtration I m}
  [SigmaFiniteFiltration Q 𝓖] {X Y : I → Ω → ℝ}

/-- An adapted process which is a version of a supermartingale is a supermartingale. -/
theorem Supermartingale.congr_ae (hX : Supermartingale X 𝓖 Q) (hY : StronglyAdapted 𝓖 Y)
    (h : ∀ t, X t =ᵐ[Q] Y t) : Supermartingale Y 𝓖 Q :=
  supermartingale_of_setIntegral_le hY (fun t ↦ (hX.integrable t).congr (h t))
    fun s t hst A hA ↦ by
    rw [← integral_congr_ae (ae_restrict_of_ae (h t)),
      ← integral_congr_ae (ae_restrict_of_ae (h s))]
    exact hX.setIntegral_le hst hA

/-- If a supermartingale is at least `f` at the time `T`, and `f` is integrable and known at
`t ≤ T`, then it is at least `f` at `t`. -/
theorem Supermartingale.ae_le_of_ae_le {f : Ω → ℝ} (hX : Supermartingale X 𝓖 Q) {t T : I}
    (ht : t ≤ T) (hf : StronglyMeasurable[𝓖 t] f) (hfi : Integrable f Q) (h : f ≤ᵐ[Q] X T) :
    f ≤ᵐ[Q] X t := by
  filter_upwards [condExp_mono (m := 𝓖 t) hfi (hX.integrable T) h, hX.condExp_ae_le ht]
    with ω h1 h2
  rw [condExp_of_stronglyMeasurable (𝓖.le t) hf hfi] at h1
  exact h1.trans h2

/-- Let `φ` be nonnegative, bounded and known at `a`. The mean of the increment of a supermartingale
after `a`, weighted with `φ`, is not positive. -/
theorem Supermartingale.integral_mul_sub_nonpos
    (hX : Supermartingale X 𝓖 Q) {a b : I} (hab : a ≤ b) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[𝓖 a] φ) (h0 : ∀ ω, 0 ≤ φ ω) {c : ℝ} (hc : ∀ ω, φ ω ≤ c) :
    ∫ ω, φ ω * (X b ω - X a ω) ∂Q ≤ 0 := by
  have hφ' : AEStronglyMeasurable φ Q := (hφ.mono (𝓖.le a)).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂Q, ‖φ ω‖ ≤ c := .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
    exact hc ω
  have hi (t) : Integrable (φ * X t) Q := (hX.integrable t).bdd_mul hφ' hb
  have h1 : ∫ ω, (φ * X b) ω ∂Q ≤ ∫ ω, (φ * X a) ω ∂Q := by
    rw [← integral_condExp (𝓖.le a)]
    refine integral_mono_ae integrable_condExp (hi a) ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hφ (hi b) (hX.integrable b),
      hX.condExp_ae_le hab] with ω h1 h2
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (h0 ω)
  have h2 := integral_sub (hi b) (hi a)
  simp only [Pi.mul_apply, ← mul_sub] at h1 h2
  rw [h2]
  exact sub_nonpos.2 h1

end Preorder

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {X : ℝ≥0 → Ω → ℝ}

/-- The gain of a holding `φ` on `(s, r]` in a supermartingale is a supermartingale, if `φ` is
nonnegative, bounded and known at `s`. -/
theorem Supermartingale.mul_min_sub_min [SigmaFiniteFiltration Q 𝓕]
    (hX : Supermartingale X 𝓕 Q) {s r : ℝ≥0} (hsr : s ≤ r) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[𝓕 s] φ) (h0 : ∀ ω, 0 ≤ φ ω) {c : ℝ} (hc : ∀ ω, φ ω ≤ c) :
    Supermartingale (fun u ω ↦ φ ω * (X (min r u) ω - X (min s u) ω)) 𝓕 Q := by
  have hφ' : AEStronglyMeasurable φ Q := (hφ.mono (𝓕.le s)).aestronglyMeasurable
  have hi (u) : Integrable (fun ω ↦ φ ω * (X (min r u) ω - X (min s u) ω)) Q :=
    ((hX.integrable _).sub (hX.integrable _)).bdd_mul (c := c) hφ' (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
      exact hc ω)
  refine supermartingale_of_setIntegral_le (fun u ↦ ?_) hi fun u v huv A hA ↦ ?_
  · rcases le_total u s with hu | hu
    · simp only [min_eq_right hu, min_eq_right (hu.trans hsr), sub_self, mul_zero]
      exact stronglyMeasurable_const
    · exact (hφ.mono (𝓕.mono hu)).mul (((hX.stronglyAdapted _).mono (𝓕.mono (min_le_right _ _))).sub
        ((hX.stronglyAdapted _).mono (𝓕.mono (min_le_right _ _))))
  · rw [← sub_nonpos, ← integral_sub (hi v).integrableOn (hi u).integrableOn,
      ← integral_indicator (𝓕.le u _ hA)]
    rcases le_total v s with hv | hv
    · refine (integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)).le
      have hu := huv.trans hv
      simp [min_eq_right hv, min_eq_right hu, min_eq_right (hv.trans hsr),
        min_eq_right (hu.trans hsr)]
    rcases le_total r u with hu | hu
    · refine (integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)).le
      have hr := hu.trans huv
      simp [min_eq_left hr, min_eq_left hu, min_eq_left (hsr.trans hr), min_eq_left (hsr.trans hu)]
    have hab : max u s ≤ min r v := max_le (le_min hu huv) (le_min hsr hv)
    have hA' : StronglyMeasurable[𝓕 (max u s)] (A.indicator φ) :=
      (hφ.mono (𝓕.mono (le_max_right _ _))).indicator (𝓕.mono (le_max_left _ _) _ hA)
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω ↦ ?_)))
      (hX.integral_mul_sub_nonpos hab hA' (fun ω ↦ indicator_nonneg (fun ω _ ↦ h0 ω) ω) (c := c)
        fun ω ↦ (indicator_le_self' (fun ω _ ↦ h0 ω) ω).trans (hc ω))
    by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω, min_eq_left hv, min_eq_right hu]
      rcases le_total u s with hus | hus
      · rw [min_eq_right hus, max_eq_right hus]
        ring
      · rw [min_eq_left hus, max_eq_left hus]
        ring
    · simp only [indicator_of_notMem hω, zero_mul]

/-- A nonnegative adapted process which has a mean at the time `0` under `Q`, and is a
supermartingale under laws whose densities are arbitrarily near `1` in `L¹(Q)`, is one under
`Q`. -/
theorem supermartingale_of_forall_exists_withDensity [IsFiniteMeasure Q] (ha : StronglyAdapted 𝓕 X)
    (h0 : ∀ t, 0 ≤ᵐ[Q] X t) (hi : Integrable (X 0) Q)
    (h : ∀ ε : ℝ, 0 < ε → ∃ ζ : Ω → ℝ, Measurable ζ ∧ (∀ ω, 0 < ζ ω) ∧ Integrable ζ Q ∧
      ∫ ω, |ζ ω - 1| ∂Q ≤ ε ∧ Supermartingale X 𝓕 (Q.withDensity fun ω ↦ ENNReal.ofReal (ζ ω))) :
    Supermartingale X 𝓕 Q := by
  have hXm (t : ℝ≥0) : Measurable (X t) := ((ha t).mono (𝓕.le t)).measurable
  have key {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
      ∫⁻ ω in A, ENNReal.ofReal (X t ω) ∂Q ≤ ∫⁻ ω in A, ENNReal.ofReal (X s ω) ∂Q := by
    let B (k : ℕ) : Set Ω := A ∩ {ω | X s ω ≤ k}
    have hB (k : ℕ) : MeasurableSet[𝓕 s] (B k) :=
      hA.inter (measurableSet_le (ha s).measurable measurable_const)
    have hBm : Monotone B := fun k l hkl ω h ↦
      ⟨h.1, (show X s ω ≤ k from h.2).trans (Nat.cast_le.2 hkl)⟩
    have hBU : ⋃ k, B k = A := by
      rw [← inter_iUnion, inter_eq_left]
      intro ω _
      obtain ⟨k, hk⟩ := exists_nat_ge (X s ω)
      exact mem_iUnion.2 ⟨k, hk⟩
    rw [← hBU, setLIntegral_iUnion_of_directed _ hBm.directed_le,
      setLIntegral_iUnion_of_directed _ hBm.directed_le]
    refine iSup_mono fun k ↦ ?_
    have hBk := 𝓕.le s _ (hB k)
    have hlim : Tendsto (fun l : ℕ ↦ ∫⁻ ω in B k, ENNReal.ofReal (min (X t ω) l) ∂Q) atTop
        (𝓝 (∫⁻ ω in B k, ENNReal.ofReal (X t ω) ∂Q)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun l ↦ ((hXm t).min measurable_const).ennreal_ofReal.aemeasurable)
        (.of_forall fun ω i j hij ↦ ENNReal.ofReal_le_ofReal
          (min_le_min_left _ (Nat.cast_le.2 hij))) (.of_forall fun ω ↦ ?_)
      obtain ⟨l, hl⟩ := exists_nat_ge (X t ω)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨l, fun j hj ↦ ?_⟩)
      exact congrArg ENNReal.ofReal (min_eq_left (hl.trans (Nat.cast_le.2 hj))).symm
    refine le_of_tendsto' hlim fun l ↦ ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    -- a law whose density differs from `1` by less than `δ / (l + k)` in the mean
    obtain ⟨ζ, hζm, hζ0, hζi, hζ1, hζX⟩ := h (δ / (l + k + 1)) (by positivity)
    have hcmp {u v : Ω → ℝ} (hv : Measurable v) (c : ℕ)
        (huv : ∀ᵐ ω ∂Q, ω ∈ B k → u ω ≤ v ω + c * |ζ ω - 1|) :
        ∫⁻ ω in B k, ENNReal.ofReal (u ω) ∂Q ≤
          ∫⁻ ω in B k, ENNReal.ofReal (v ω) ∂Q + ENNReal.ofReal (c * (δ / (l + k + 1))) := by
      calc ∫⁻ ω in B k, ENNReal.ofReal (u ω) ∂Q
          ≤ ∫⁻ ω in B k, (ENNReal.ofReal (v ω) + ENNReal.ofReal (c * |ζ ω - 1|)) ∂Q :=
            setLIntegral_mono_ae' hBk (huv.mono fun ω h hω ↦
              (ENNReal.ofReal_le_ofReal (h hω)).trans ENNReal.ofReal_add_le)
        _ ≤ ∫⁻ ω in B k, ENNReal.ofReal (v ω) ∂Q + ∫⁻ ω, ENNReal.ofReal (c * |ζ ω - 1|) ∂Q := by
            rw [lintegral_add_left hv.ennreal_ofReal]
            exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)
        _ ≤ _ := by
            rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ c * |ζ ω - 1|)
              ((hζi.sub (integrable_const 1)).abs.const_mul _)
              (.of_forall fun _ ↦ mul_nonneg c.cast_nonneg (abs_nonneg _)), integral_const_mul]
            gcongr
    have hw (u : ℝ≥0) : ∫⁻ ω in B k, ENNReal.ofReal (ζ ω * X u ω) ∂Q =
        ENNReal.ofReal (∫ ω in B k, X u ω ∂Q.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hζX.integrable u).integrableOn
        (ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le (h0 u))),
        restrict_withDensity hBk, lintegral_withDensity_eq_lintegral_mul _
          hζm.ennreal_ofReal (hXm u).ennreal_ofReal]
      exact lintegral_congr fun ω ↦ ENNReal.ofReal_mul (hζ0 ω).le
    have := isFiniteMeasure_withDensity_ofReal hζi.2
    calc ∫⁻ ω in B k, ENNReal.ofReal (min (X t ω) l) ∂Q
        ≤ ∫⁻ ω in B k, ENNReal.ofReal (ζ ω * X t ω) ∂Q + ENNReal.ofReal (l * (δ / (l + k + 1))) :=
          hcmp (hζm.mul (hXm t)) l (by
            filter_upwards [h0 t] with ω (h1 : 0 ≤ X t ω) _
            have h2 : 0 ≤ min (X t ω) l := le_min h1 l.cast_nonneg
            have h3 : min (X t ω) l ≤ X t ω := min_le_left _ _
            have h4 : min (X t ω) l ≤ l := min_le_right _ _
            change _ ≤ ζ ω * X t ω + _
            linarith [mul_le_mul_of_nonneg_left h3 (hζ0 ω).le,
              mul_le_mul_of_nonneg_right (neg_abs_le (ζ ω - 1)) h2,
              mul_le_mul_of_nonneg_left h4 (abs_nonneg (ζ ω - 1))])
      _ ≤ ∫⁻ ω in B k, ENNReal.ofReal (ζ ω * X s ω) ∂Q +
            ENNReal.ofReal (l * (δ / (l + k + 1))) := by
          rw [hw, hw]
          exact add_le_add (ENNReal.ofReal_le_ofReal (hζX.setIntegral_le hst (hB k))) le_rfl
      _ ≤ ∫⁻ ω in B k, ENNReal.ofReal (X s ω) ∂Q + ENNReal.ofReal (k * (δ / (l + k + 1))) +
            ENNReal.ofReal (l * (δ / (l + k + 1))) := by
          gcongr
          refine hcmp (hXm s) k ?_
          filter_upwards [h0 s] with ω (h1 : 0 ≤ X s ω) h2
          have h3 : X s ω ≤ k := h2.2
          nlinarith [le_abs_self (ζ ω - 1), abs_nonneg (ζ ω - 1)]
      _ ≤ ∫⁻ ω in B k, ENNReal.ofReal (X s ω) ∂Q + δ := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_coe_nnreal (p := δ)]
          gcongr
          rw [← add_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [δ.coe_nonneg]
  have hXi (t : ℝ≥0) : Integrable (X t) Q := by
    refine ⟨(hXm t).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (h0 t)).2 ?_⟩
    have h1 := key (zero_le (a := t)) MeasurableSet.univ
    rw [setLIntegral_univ, setLIntegral_univ] at h1
    exact h1.trans_lt ((hasFiniteIntegral_iff_ofReal (h0 0)).1 hi.2)
  refine supermartingale_of_setIntegral_le ha hXi fun s t hst A hA ↦ ?_
  have h1 := key hst hA
  rwa [← ofReal_integral_eq_lintegral_ofReal (hXi t).integrableOn (ae_restrict_of_ae (h0 t)),
    ← ofReal_integral_eq_lintegral_ofReal (hXi s).integrableOn (ae_restrict_of_ae (h0 s)),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (ae_restrict_of_ae (h0 s)))] at h1

end MeasureTheory

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {𝒬 : Set (Measure Ω)} {T : ℝ≥0} {V : ℝ≥0 → Ω → ℝ}

/-- `V` is a supermartingale on `[0, T]` under every law of the family `𝒬`. -/
def IsCommonSupermartingale (𝓕 : Filtration ℝ≥0 m) (𝒬 : Set (Measure Ω)) (T : ℝ≥0)
    (V : ℝ≥0 → Ω → ℝ) : Prop := ∀ Q ∈ 𝒬, Supermartingale (fun t ↦ V (min t T)) 𝓕 Q

/-- `V` is a supermartingale on `[0, T]` under every law of the family `𝒬`, and it is **maximal**:
if `C` is adapted, increasing, right-continuous and `0` at the time `0`, and `V + C` is still a
supermartingale under every law, then `C` is `0` up to `T`, almost surely. -/
def IsMaximalSupermartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (𝒬 : Set (Measure Ω))
    (T : ℝ≥0) (V : ℝ≥0 → Ω → ℝ) : Prop :=
  IsCommonSupermartingale 𝓕 𝒬 T V ∧ ∀ C, IsCadlagIncreasing 𝓕 C →
    IsCommonSupermartingale 𝓕 𝒬 T (V + C) → C T =ᵐ[P] 0

/-! ### Right limits along a dense set of times -/

section RightValue

variable {D : Set ℝ≥0} {x : D → ℝ} {t : ℝ≥0}

/-- The right limit at `t` of a function on a set `D` of times, and its last value from the last
time `T` on. It is written as an infimum, because the functions are nondecreasing. -/
private noncomputable def rightValue (D : Set ℝ≥0) (T : ℝ≥0) (x : D → ℝ) (t : ℝ≥0) : ℝ :=
  ⨅ d : {d : D // t < d ∨ (d : ℝ≥0) = T}, x d

private lemma rightValue_le (h0 : ∀ d, 0 ≤ x d) {d : D} (hd : t < d ∨ (d : ℝ≥0) = T) :
    rightValue D T x t ≤ x d :=
  ciInf_le (f := fun d : {d : D // t < d ∨ (d : ℝ≥0) = T} ↦ x d)
    ⟨0, forall_mem_range.2 fun d ↦ h0 d⟩ ⟨d, hd⟩

private lemma le_rightValue (hT : T ∈ D) {a : ℝ} (h : ∀ d : D, t < d ∨ (d : ℝ≥0) = T → a ≤ x d) :
    a ≤ rightValue D T x t :=
  have : Nonempty {d : D // t < d ∨ (d : ℝ≥0) = T} := ⟨⟨⟨T, hT⟩, .inr rfl⟩⟩
  le_ciInf fun d ↦ h d d.2

private lemma monotone_rightValue (hT : T ∈ D) (h0 : ∀ d, 0 ≤ x d) : Monotone (rightValue D T x) :=
  fun _ _ hst ↦ le_rightValue hT fun _ hd ↦ rightValue_le h0 (hd.imp_left hst.trans_lt)

private lemma exists_lt_of_rightValue_lt (hT : T ∈ D) {a : ℝ} (h : rightValue D T x t < a) :
    ∃ d : D, (t < d ∨ (d : ℝ≥0) = T) ∧ x d < a := by
  by_contra! h1
  exact h.not_ge (le_rightValue hT h1)

private lemma isRightContinuous_rightValue (hT : T ∈ D) (h0 : ∀ d, 0 ≤ x d) :
    IsRightContinuous (rightValue D T x) := fun t ↦ by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact ha.trans_le (monotone_rightValue hT h0 (le_of_lt hu))
  · obtain ⟨d, hd | hd, h⟩ := exists_lt_of_rightValue_lt hT ha
    · filter_upwards [Ioo_mem_nhdsGT hd] with u hu
      exact (rightValue_le h0 (.inl hu.2)).trans_lt h
    · exact .of_forall fun u ↦ (rightValue_le h0 (.inr hd)).trans_lt h

/-- There are times of `D` which decrease to `t`, and along them each increasing function tends to
its value `rightValue` at `t`. -/
private lemma exists_seq_tendsto_rightValue (hT : T ∈ D) (hDT : ∀ d ∈ D, d ≤ T)
    (hd : ∀ s t, s < t → t ≤ T → ∃ d ∈ D, s < d ∧ d < t) (ht : t ≤ T) :
    ∃ a : ℕ → D, (∀ n, t ≤ a n) ∧ Tendsto (fun n ↦ (a n : ℝ≥0)) atTop (𝓝 t) ∧
      ∀ x : D → ℝ, Monotone x → (∀ d, 0 ≤ x d) →
        Tendsto (fun n ↦ x (a n)) atTop (𝓝 (rightValue D T x t)) := by
  obtain ⟨a, ha, hta, hlim⟩ : ∃ a : ℕ → D, (∀ n, t < a n ∨ (a n : ℝ≥0) = T) ∧ (∀ n, t ≤ a n) ∧
      Tendsto (fun n ↦ (a n : ℝ≥0)) atTop (𝓝 t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨fun _ ↦ ⟨t, hT⟩, fun _ ↦ .inr rfl, fun _ ↦ le_rfl, tendsto_const_nhds⟩
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' ht
    choose a haD ha using fun n ↦ hd t (u n) (hu n).1 (hu n).2.le
    exact ⟨fun n ↦ ⟨a n, haD n⟩, fun n ↦ .inl (ha n).1, fun n ↦ (ha n).1.le,
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n ↦ (ha n).1.le)
        fun n ↦ (ha n).2.le⟩
  refine ⟨a, hta, hlim, fun x hx h0 ↦ tendsto_order.2 ⟨fun b hb ↦ .of_forall fun n ↦
    hb.trans_le (rightValue_le h0 (ha n)), fun b hb ↦ ?_⟩⟩
  obtain ⟨d, hd | hd, h⟩ := exists_lt_of_rightValue_lt hT hb
  · filter_upwards [hlim.eventually (gt_mem_nhds hd)] with n hn
    exact (hx (Subtype.coe_le_coe.1 hn.le)).trans_lt h
  · exact .of_forall fun n ↦
      (hx (Subtype.coe_le_coe.1 ((hDT _ (a n).2).trans_eq hd.symm))).trans_lt h

private lemma stronglyAdapted_rightValue [𝓕.IsRightContinuous] (hT : T ∈ D)
    (hDT : ∀ d ∈ D, d ≤ T) (hd : ∀ s t, s < t → t ≤ T → ∃ d ∈ D, s < d ∧ d < t) {x : Ω → D → ℝ}
    (hx : ∀ ω, Monotone (x ω)) (h0 : ∀ ω d, 0 ≤ x ω d)
    (hm : ∀ d : D, StronglyMeasurable[𝓕 d] fun ω ↦ x ω d) :
    StronglyAdapted 𝓕 fun t ω ↦ rightValue D T (x ω) t := fun t ↦ by
  rcases le_total T t with ht | ht
  · have e (ω : Ω) : rightValue D T (x ω) t = x ω ⟨T, hT⟩ :=
      le_antisymm (rightValue_le (h0 ω) (.inr rfl)) (le_rightValue hT fun d hd ↦ hx ω
        (Subtype.coe_le_coe.1 (hd.elim (fun h ↦ ht.trans h.le) fun h ↦ h.ge)))
    simp only [e]
    exact (hm ⟨T, hT⟩).mono (𝓕.mono ht)
  · obtain ⟨a, -, hlim, hax⟩ := exists_seq_tendsto_rightValue hT hDT hd ht
    refine ProbabilityTheory.stronglyMeasurable_of_forall_gt fun u hu ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hu))
    refine stronglyMeasurable_of_tendsto atTop (f := fun n ω ↦ x ω (a (n + N)))
      (fun n ↦ (hm _).mono (𝓕.mono (hN _ (Nat.le_add_left N n)).le)) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    exact (hax _ (hx ω) (h0 ω)).comp (tendsto_add_atTop_nat N)

end RightValue

/-- Finite sets of times which increase to a dense subset of `[0, T]` and contain `0` and `T`. -/
structure IsTimeExhaustion (E : ℕ → Finset ℝ≥0) (T : ℝ≥0) : Prop where
  mono : Monotone E
  le : ∀ n, ∀ t ∈ E n, t ≤ T
  zero_mem : 0 ∈ E 0
  last_mem : T ∈ E 0
  exists_between : ∀ s t, s < t → t ≤ T → ∃ n, ∃ d ∈ E n, s < d ∧ d < t

theorem exists_isTimeExhaustion (T : ℝ≥0) : ∃ E, IsTimeExhaustion E T := by
  classical
  refine ⟨fun n ↦ insert 0 (insert T (((Finset.range n).image
    (TopologicalSpace.denseSeq ℝ≥0)).filter (· ≤ T))), fun n k hnk ↦ ?_, fun n t ht ↦ ?_,
    by simp, by simp, fun s t hst ht ↦ ?_⟩
  · gcongr
  · simp only [Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl | rfl | ht
    exacts [zero_le, le_rfl, ht.2]
  · obtain ⟨_, ⟨n, rfl⟩, h⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between hst
    refine ⟨n + 1, _, ?_, h⟩
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    exact .inr (.inr ⟨⟨n, n.lt_succ_self, rfl⟩, h.2.le.trans ht⟩)

/-! ### Limits of convex combinations -/

section Limit

/-- The times of a set `D`, with the information known at them. -/
private def onTimes (𝓕 : Filtration ℝ≥0 m) (D : Set ℝ≥0) : Filtration D m where
  seq d := 𝓕 d
  mono' _ _ h := 𝓕.mono h
  le' d := 𝓕.le d

variable {D : Set ℝ≥0} {U : ℕ → ℝ≥0 → Ω → ℝ} {c : ℝ}

/-- Let `U n` be supermartingales up to `T` with the same initial value and a common lower bound
`-c`. Then some forward convex combinations of the functions `U n + c` converge almost surely at all
times of a countable set `D ⊆ [0, T]`. -/
theorem exists_convexHull_tendsto_of_supermartingale [IsProbabilityMeasure Q] (hD : D.Countable)
    (hDT : ∀ d ∈ D, d ≤ T) (hU : ∀ n, Supermartingale (fun t ↦ U n (min t T)) 𝓕 Q)
    (hU0 : ∀ n, U n 0 =ᵐ[Q] V 0) (hUb : ∀ n, ∀ᵐ ω ∂Q, ∀ t ≤ T, -c ≤ U n t ω) :
    ∃ (g : ℕ → Ω × D → ℝ) (W : Ω × D → ℝ),
      (∀ n, g n ∈ convexHull ℝ (range fun k ↦ fun z : Ω × D ↦ U (n + k) z.2 z.1 + c)) ∧
      ∀ᵐ ω ∂Q, ∀ d, Tendsto (fun n ↦ g n (ω, d)) atTop (𝓝 (W (ω, d))) := by
  have : Countable D := hD.to_subtype
  set ν : Measure D := (Measure.count : Measure D).toFinite with hν
  set f : ℕ → Ω × D → ℝ := fun n z ↦ U n z.2 z.1 + c with hf
  have hi (n) (d : D) : Integrable (U n d) Q ∧ ∫ ω, U n d ω ∂Q ≤ ∫ ω, U n 0 ω ∂Q := by
    have h1 := (hU n).integrable d
    have h2 := (hU n).setIntegral_le (zero_le (a := (d : ℝ≥0))) MeasurableSet.univ
    simp only [min_eq_left (hDT d d.2), min_eq_left (zero_le (a := T)), setIntegral_univ] at h1 h2
    exact ⟨h1, h2⟩
  have hm (n) : Measurable (f n) := measurable_from_prod_countable_left fun d ↦ by
    have h := (hU n).stronglyAdapted d
    simp only [min_eq_left (hDT d d.2)] at h
    exact (h.mono (𝓕.le d)).measurable.add_const c
  have h0 (n) (d : D) : ∀ᵐ ω ∂Q, 0 ≤ f n (ω, d) := (hUb n).mono fun ω h ↦ by
    linarith [h d (hDT d d.2)]
  have hle (n) (d : D) : ∫ ω, ‖f n (ω, d)‖ ∂Q ≤ ∫ ω, V 0 ω ∂Q + c := by
    rw [integral_congr_ae ((h0 n d).mono fun ω h ↦ Real.norm_of_nonneg h)]
    simp only [hf]
    rw [integral_add (hi n d).1 (integrable_const c), integral_const, probReal_univ, one_smul]
    exact add_le_add_left ((hi n d).2.trans_eq (integral_congr_ae (hU0 n))) c
  have hint (n) : Integrable (f n) (Q.prod ν) := by
    refine (integrable_prod_iff' (hm n).aestronglyMeasurable).2 ⟨.of_forall fun d ↦
      (hi n d).1.add (integrable_const c), .of_bound ?_ (∫ ω, V 0 ω ∂Q + c) (.of_forall fun d ↦ ?_)⟩
    · exact (measurable_of_countable _).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hle n d
  have hpos (n) : 0 ≤ᵐ[Q.prod ν] f n :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (hm n))).2
      ((ae_all_iff.2 (h0 n)).mono fun ω h ↦ .of_forall h)
  have hC (n) : ∫ z, f n z ∂(Q.prod ν) ≤ ν.real univ * (∫ ω, V 0 ω ∂Q + c) := by
    rw [integral_prod_symm _ (hint n), ← smul_eq_mul, ← integral_const]
    refine integral_mono (hint n).integral_prod_right (integrable_const _) fun d ↦ ?_
    exact (integral_mono_of_nonneg (h0 n d) ((hi n d).1.add (integrable_const c)).norm
      (.of_forall fun ω ↦ le_abs_self _)).trans (hle n d)
  obtain ⟨g, W, hg, -, -, h⟩ := exists_convexHull_tendsto_ae_of_integral_le hpos hint hC
  refine ⟨g, W, hg, (Measure.ae_ae_of_ae_prod h).mono fun ω hω ↦ ?_⟩
  rwa [hν, ae_toFinite, Measure.ae_count_iff] at hω

/-- The right limits of a supermartingale along a dense set of times form a supermartingale. -/
private lemma supermartingale_add_rightValue [IsFiniteMeasure Q] [𝓕.IsRightContinuous] (hT : T ∈ D)
    (h0D : 0 ∈ D) (hDT : ∀ d ∈ D, d ≤ T) (hd : ∀ s t, s < t → t ≤ T → ∃ d ∈ D, s < d ∧ d < t)
    (ha : StronglyAdapted 𝓕 V) (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ}
    (hb : ∀ᵐ ω ∂Q, ∀ t ≤ T, b ≤ V t ω) (hVi : ∀ t ≤ T, Integrable (V t) Q)
    (hV : ∀ s t, s ≤ t → t ≤ T → ∀ A, MeasurableSet[𝓕 s] A →
      ∫ ω in A, V t ω ∂Q ≤ ∫ ω in A, V s ω ∂Q) {x : Ω → D → ℝ}
    (hx : ∀ ω, Monotone (x ω)) (hx0 : ∀ ω d, 0 ≤ x ω d)
    (hm : ∀ d : D, StronglyMeasurable[𝓕 d] fun ω ↦ x ω d)
    (hS : Supermartingale (fun (d : D) ω ↦ V d ω + x ω d) (onTimes 𝓕 D) Q) :
    Supermartingale (fun t ω ↦ V (min t T) ω + rightValue D T (x ω) (min t T)) 𝓕 Q ∧
      ∫ ω, rightValue D T (x ω) 0 ∂Q ≤ ∫ ω, x ω ⟨0, h0D⟩ ∂Q := by
  have hCa := stronglyAdapted_rightValue (𝓕 := 𝓕) hT hDT hd hx hx0 hm
  have hxi (d : D) : Integrable (fun ω ↦ x ω d) Q :=
    ((hS.integrable d).sub (hVi d (hDT d d.2))).congr (.of_forall fun ω ↦
      add_sub_cancel_left _ _)
  have key {u : ℝ≥0} (hu : u ≤ T) {d : D} (hdu : d ≤ u) {A : Set Ω} (hA : MeasurableSet[𝓕 d] A) :
      Integrable (fun ω ↦ V u ω + rightValue D T (x ω) u) (Q.restrict A) ∧
        ∫ ω in A, (V u ω + rightValue D T (x ω) u) ∂Q ≤ ∫ ω in A, (V d ω + x ω d) ∂Q := by
    obtain ⟨a, ha2, hlim, hax⟩ := exists_seq_tendsto_rightValue hT hDT hd hu
    refine integrable_and_integral_le_of_tendsto (u := fun n ω ↦ V (a n) ω + x ω (a n))
      (b := fun _ ↦ ∫ ω in A, (V d ω + x ω d) ∂Q)
      (fun n ↦ (hS.integrable (a n)).integrableOn) (integrable_const b) (fun n ↦ ?_)
      (.of_forall fun n ↦ hS.setIntegral_le (hdu.trans (ha2 n)) hA) tendsto_const_nhds
      (.of_forall fun ω ↦ ?_)
    · filter_upwards [ae_restrict_of_ae hb] with ω h
      linarith [h (a n) (hDT _ (a n).2), hx0 ω (a n)]
    · refine Tendsto.add ?_ (hax _ (hx ω) (hx0 ω))
      exact (continuousWithinAt_Ioi_iff_Ici.1 (hr ω u)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall ha2⟩)
  have hi {u : ℝ≥0} (hu : u ≤ T) : Integrable (fun ω ↦ V u ω + rightValue D T (x ω) u) Q := by
    simpa using (key hu (d := ⟨0, h0D⟩) zero_le MeasurableSet.univ).1
  have hCi {u : ℝ≥0} (hu : u ≤ T) : Integrable (fun ω ↦ rightValue D T (x ω) u) Q :=
    ((hi hu).sub (hVi u hu)).congr (.of_forall fun ω ↦ add_sub_cancel_left _ _)
  refine ⟨?_, ?_⟩
  swap
  · have h1 := (key (zero_le (a := T)) (d := ⟨0, h0D⟩) le_rfl MeasurableSet.univ).2
    rw [setIntegral_univ, setIntegral_univ, integral_add (hVi 0 zero_le) (hCi zero_le),
      integral_add (hVi 0 zero_le) (hxi _)] at h1
    exact le_of_add_le_add_left h1
  refine supermartingale_of_setIntegral_le (fun t ↦ ((ha _).add (hCa _)).mono
    (𝓕.mono (min_le_left t T))) (fun t ↦ hi (min_le_right t T)) fun s t hst A hA ↦ ?_
  rcases le_total T s with hs | hs
  · rw [min_eq_right hs, min_eq_right (hs.trans hst)]
  rw [min_eq_left hs]
  set r := min t T with hr'
  have hsr : s ≤ r := le_min hst hs
  have hrT : r ≤ T := min_le_right t T
  rcases hsr.eq_or_lt with h | hsr
  · rw [← h]
  obtain ⟨a, ha2, hlim, hax⟩ := exists_seq_tendsto_rightValue hT hDT hd hs
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  have h1 : Tendsto (fun n ↦ ∫ ω in A, V s ω ∂Q + ∫ ω in A, x ω (a n) ∂Q) atTop
      (𝓝 (∫ ω in A, V s ω ∂Q + ∫ ω in A, rightValue D T (x ω) s ∂Q)) := by
    refine tendsto_const_nhds.add (tendsto_integral_of_dominated_convergence
      (fun ω ↦ x ω ⟨T, hT⟩) (fun n ↦ (hxi _).aestronglyMeasurable.restrict) (hxi _).integrableOn
      (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦
        hax _ (hx ω) (hx0 ω)))
    rw [Real.norm_of_nonneg (hx0 ω _)]
    exact hx ω (Subtype.coe_le_coe.1 (hDT _ (a n).2))
  rw [integral_add (hVi s hs).integrableOn (hCi hs).integrableOn]
  refine ge_of_tendsto h1 ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hsr)] with n hn
  refine (key hrT hn.le (𝓕.mono (ha2 n) _ hA)).2.trans ?_
  rw [integral_add (hVi _ (hDT _ (a n).2)).integrableOn (hxi _).integrableOn]
  exact add_le_add_left (hV _ _ (ha2 n) (hDT _ (a n).2) A hA) _

/-- **Compactness.** Let common supermartingales `U n` with the initial value of `V` and one lower
bound increase almost as much as `V` between the times of the finite sets `E n`, which exhaust a
dense set of times. Then forward convex combinations of their final values converge to the final
value of `V + C`, a common supermartingale with an increasing process `C`. -/
private lemma IsCommonSupermartingale.exists_isCadlagIncreasing_of_approx
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (h𝒬 : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    (hne : 𝒬.Nonempty) (hV : IsCommonSupermartingale 𝓕 𝒬 T V) (ha : StronglyAdapted 𝓕 V)
    (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ} (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, b ≤ V t ω)
    (hU : ∀ n, IsCommonSupermartingale 𝓕 𝒬 T (U n)) (hU0 : ∀ n, U n 0 =ᵐ[P] V 0)
    (hUb : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, -c ≤ U n t ω)
    {E : ℕ → Finset ℝ≥0} (hE : IsTimeExhaustion E T)
    (hUE : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ a ∈ E n, ∀ b ∈ E n, a ≤ b →
      U n a ω - V a ω ≤ U n b ω - V b ω + ε) :
    ∃ C, IsCadlagIncreasing 𝓕 C ∧ IsCommonSupermartingale 𝓕 𝒬 T (V + C) ∧
      ∃ g : ℕ → Ω → ℝ, (∀ n, g n ∈ convexHull ℝ (range fun k ↦ U (n + k) T)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ g n ω) atTop (𝓝 (V T ω + C T ω)) := by
  classical
  obtain ⟨hE, hET, h0, hT, hd⟩ := hE
  set D : Set ℝ≥0 := ⋃ n, (E n : Set ℝ≥0) with hD
  have hmem {d : ℝ≥0} : d ∈ D ↔ ∃ n, d ∈ E n := by simp [hD]
  have hDc : D.Countable := countable_iUnion fun n ↦ (E n).countable_toSet
  have hDT (d) (h : d ∈ D) : d ≤ T := let ⟨n, hn⟩ := hmem.1 h; hET n d hn
  have h0D : 0 ∈ D := hmem.2 ⟨0, h0⟩
  have hTD : T ∈ D := hmem.2 ⟨0, hT⟩
  have hd' (s t : ℝ≥0) (hst : s < t) (ht : t ≤ T) : ∃ d ∈ D, s < d ∧ d < t :=
    let ⟨n, d, hdn, h⟩ := hd s t hst ht; ⟨d, hmem.2 ⟨n, hdn⟩, h⟩
  have : Countable D := hDc.to_subtype
  let _ : OrderBot D := { bot := ⟨0, h0D⟩, bot_le := fun d ↦ zero_le (a := (d : ℝ≥0)) }
  obtain ⟨Q, hQ⟩ := hne
  obtain ⟨g, W, hg, hW⟩ : ∃ (g : ℕ → Ω × D → ℝ) (W : Ω × D → ℝ),
      (∀ n, g n ∈ convexHull ℝ (range fun k ↦ fun z : Ω × D ↦ U (n + k) z.2 z.1 + c)) ∧
      ∀ᵐ ω ∂P, ∀ d, Tendsto (fun n ↦ g n (ω, d)) atTop (𝓝 (W (ω, d))) := by
    have := (h𝒬 Q hQ).isProb
    obtain ⟨g, W, hg, hW⟩ := exists_convexHull_tendsto_of_supermartingale (V := V) hDc hDT
      (fun n ↦ hU n Q hQ) (fun n ↦ (h𝒬 Q hQ).ac.ae_eq (hU0 n)) fun n ↦ (h𝒬 Q hQ).ac.ae_le (hUb n)
    exact ⟨g, W, hg, (h𝒬 Q hQ).ac'.ae_le hW⟩
  -- each path of the combinations is a combination of the paths
  have hpath (ω : Ω) (n : ℕ) {K : Set (D → ℝ)} (hK : Convex ℝ K)
      (h : ∀ k, (fun d : D ↦ U (n + k) d ω + c) ∈ K) : (fun d ↦ g n (ω, d)) ∈ K :=
    (hK.linear_preimage (LinearMap.funLeft ℝ ℝ fun d : D ↦ (ω, d))).convexHull_subset_iff.2
      (range_subset_iff.2 h) (hg n)
  set y : Ω → D → ℝ := fun ω d ↦ W (ω, d) - c - V d ω with hy
  set G : Set Ω := {ω | (∀ d, Tendsto (fun n ↦ g n (ω, d)) atTop (𝓝 (W (ω, d)))) ∧
    Monotone (y ω) ∧ y ω ⊥ = 0} with hG
  have hGP : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hW, ae_all_iff.2 hU0, hUE] with ω h1 h2 h3
    refine ⟨h1, fun a b hab ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨na, hna⟩ := hmem.1 a.2
      obtain ⟨nb, hnb⟩ := hmem.1 b.2
      have h4 : Tendsto (fun n ↦ g n (ω, a) - c - V a ω) atTop (𝓝 (y ω a)) :=
        ((h1 a).sub_const c).sub_const _
      have h5 : Tendsto (fun n ↦ g n (ω, b) - c - V b ω + ε) atTop (𝓝 (y ω b + ε)) :=
        (((h1 b).sub_const c).sub_const _).add_const ε
      refine le_of_tendsto_of_tendsto h4 h5 ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h3 ε hε)
      filter_upwards [eventually_ge_atTop (max N (max na nb))] with n hn
      have hK : Convex ℝ {h : D → ℝ | h a - h b ≤ V a ω - V b ω + ε} :=
        convex_halfSpace_le (f := fun h : D → ℝ ↦ h a - h b)
          ⟨fun _ _ ↦ by simp only [Pi.add_apply]; ring, fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul]; ring⟩ _
      have h6 := hpath ω n hK fun k ↦ by
        have h7 := hN (n + k) (by omega) a (hE (by omega) hna) b (hE (by omega) hnb) hab
        change U (n + k) a ω + c - (U (n + k) b ω + c) ≤ _
        linarith
      have h8 : g n (ω, a) - g n (ω, b) ≤ V a ω - V b ω + ε := h6
      linarith
    · have hK : Convex ℝ {h : D → ℝ | h ⊥ = V 0 ω + c} :=
        convex_hyperplane (f := fun h : D → ℝ ↦ h ⊥) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ _
      have h4 (n) : g n (ω, ⊥) = V 0 ω + c := hpath ω n hK fun k ↦ by
        change U (n + k) 0 ω + c = _
        rw [h2]
      have h5 := h1 ⊥
      simp only [h4] at h5
      change W (ω, ⊥) - c - V 0 ω = 0
      rw [← tendsto_nhds_unique tendsto_const_nhds h5]
      ring
  have hGm (t : ℝ≥0) : MeasurableSet[𝓕 t] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hGP) t).of_compl
  set x : Ω → D → ℝ := fun ω ↦ if ω ∈ G then y ω else 0 with hxdef
  have hxG {ω : Ω} (hω : ω ∈ G) : x ω = y ω := ite_eq_left hω
  have hxG' {ω : Ω} (hω : ω ∉ G) : x ω = 0 := ite_eq_right hω
  have hx (ω) : Monotone (x ω) := by
    by_cases hω : ω ∈ G
    · rw [hxG hω]
      exact hω.2.1
    · rw [hxG' hω]
      exact monotone_const
  have hx00 (ω) : x ω ⊥ = 0 := by
    by_cases hω : ω ∈ G
    · rw [hxG hω]
      exact hω.2.2
    · rw [hxG' hω]
      rfl
  have hx0 (ω d) : 0 ≤ x ω d := (hx00 ω).symm.trans_le (hx ω bot_le)
  have hgm (n) (d : D) : StronglyMeasurable[𝓕 d] fun ω ↦ g n (ω, d) := by
    have hK : Convex ℝ {f : Ω → ℝ | StronglyMeasurable[𝓕 d] f} :=
      fun f hf h hh p q _ _ _ ↦ (hf.const_smul p).add (hh.const_smul q)
    refine (convexHull_min (range_subset_iff.2 fun k ↦ ?_)
      (hK.linear_preimage (LinearMap.funLeft ℝ ℝ fun ω : Ω ↦ (ω, d))) (hg n) :)
    have h := (hU (n + k) Q hQ).stronglyAdapted d
    simp only [min_eq_left (hDT d d.2)] at h
    exact h.add stronglyMeasurable_const
  have hxm (d : D) : StronglyMeasurable[𝓕 d] fun ω ↦ x ω d := by
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun n ↦ G.indicator fun ω ↦ g n (ω, d) - c - V d ω)
      (fun n ↦ (((hgm n d).sub stronglyMeasurable_const).sub (ha d)).indicator (hGm d))
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω, hxG hω]
      exact ((hω.1 d).sub_const c).sub_const _
    · simp only [indicator_of_notMem hω, hxG' hω]
      exact tendsto_const_nhds
  have hW' : ∀ᵐ ω ∂P, ∀ d, Tendsto (fun n ↦ g n (ω, d) - c) atTop (𝓝 (V d ω + x ω d)) := by
    filter_upwards [hGP] with ω hω d
    rw [hxG hω, hy]
    simpa using (hω.1 d).sub_const c
  have hS {R : Measure Ω} (hR : R ∈ 𝒬) :
      Supermartingale (fun (d : D) ω ↦ V d ω + x ω d) (onTimes 𝓕 D) R := by
    have := (h𝒬 R hR).isProb
    have hRP := (h𝒬 R hR).ac.ae_le
    have hgR (n) : Supermartingale (fun (d : D) ω ↦ g n (ω, d)) (onTimes 𝓕 D) R := by
      have hK : Convex ℝ {X : D → Ω → ℝ | Supermartingale X (onTimes 𝓕 D) R} :=
        fun f hf h hh p q hp hq _ ↦ (hf.smul_nonneg hp).add (hh.smul_nonneg hq)
      let L : (Ω × D → ℝ) →ₗ[ℝ] (D → Ω → ℝ) :=
        { toFun := fun f d ω ↦ f (ω, d), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      refine (convexHull_min (range_subset_iff.2 fun k ↦ ?_) (hK.linear_preimage L) (hg n) :)
      have h1 := hU (n + k) R hR
      have h2 : Supermartingale (fun (d : D) ω ↦ U (n + k) d ω) (onTimes 𝓕 D) R := by
        have e (d : D) : U (n + k) d = U (n + k) (min d T) := by rw [min_eq_left (hDT d d.2)]
        simp only [e]
        exact ⟨fun d ↦ (h1.stronglyAdapted d), fun d d' hdd ↦ h1.2.1 d d' hdd,
          fun d ↦ h1.integrable d⟩
      exact h2.add (martingale_const _ _ c).supermartingale
    refine supermartingale_of_lower_bounded_limits (Y := fun n d ω ↦ g n (ω, d) - c)
      (c := ∫ ω, V 0 ω ∂R) (fun d ↦ (ha d).add (hxm d))
      (fun n ↦ (hgR n).sub_martingale (martingale_const _ _ c)) (fun n ↦ ?_) (fun d ↦ ?_)
      fun d ↦ by filter_upwards [hRP hW'] with ω h using h d
    · refine (integral_congr_ae ?_).le
      filter_upwards [hRP (ae_all_iff.2 hU0)] with ω h
      have hK : Convex ℝ {h : D → ℝ | h ⊥ = V 0 ω + c} :=
        convex_hyperplane (f := fun h : D → ℝ ↦ h ⊥) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ _
      have h4 : g n (ω, ⊥) = V 0 ω + c := hpath ω n hK fun k ↦ by
        change U (n + k) 0 ω + c = _
        rw [h]
      rw [h4, add_sub_cancel_right]
    · refine ⟨fun _ ↦ -c, integrable_const _, fun n ↦ ?_⟩
      filter_upwards [hRP (ae_all_iff.2 hUb)] with ω h
      have hK : Convex ℝ {h : D → ℝ | 0 ≤ h d} :=
        convex_halfSpace_ge (f := fun h : D → ℝ ↦ h d) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ _
      have h4 : 0 ≤ g n (ω, d) := hpath ω n hK fun k ↦ by
        change 0 ≤ U (n + k) d ω + c
        linarith [h (n + k) d (hDT d d.2)]
      linarith
  have hlim {R : Measure Ω} (hR : R ∈ 𝒬) := by
    have := (h𝒬 R hR).isProb
    have hV' := hV R hR
    refine supermartingale_add_rightValue (Q := R) hTD h0D hDT hd' ha hr ((h𝒬 R hR).ac.ae_le hb)
      (fun t ht ↦ by simpa only [min_eq_left ht] using hV'.integrable t)
      (fun s t hst ht A hA ↦ ?_) hx hx0 hxm (hS hR)
    simpa only [min_eq_left ht, min_eq_left (hst.trans ht)] using hV'.setIntegral_le hst hA
  set C₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ rightValue D T (x ω) t with hC₀
  have hC₀a : StronglyAdapted 𝓕 C₀ := stronglyAdapted_rightValue hTD hDT hd' hx hx0 hxm
  have hC₀m (ω) : Monotone (C₀ · ω) := monotone_rightValue hTD (hx0 ω)
  have hC₀p (t ω) : 0 ≤ C₀ t ω := le_rightValue hTD fun d _ ↦ hx0 ω d
  have hC₀0 : ∀ᵐ ω ∂P, C₀ 0 ω = 0 := by
    have hi : Integrable (C₀ 0) Q := (((hlim hQ).1.integrable 0).sub
      ((hV Q hQ).integrable 0)).congr (.of_forall fun ω ↦ by simp [hC₀])
    refine (h𝒬 Q hQ).ac'.ae_le ((integral_eq_zero_iff_of_nonneg (hC₀p 0) hi).1
      (le_antisymm ((hlim hQ).2.trans_eq ?_) (integral_nonneg (hC₀p 0))))
    exact integral_eq_zero_of_ae (.of_forall hx00)
  set B : Set Ω := {ω | C₀ 0 ω = 0} with hB
  have hBm (t : ℝ≥0) : MeasurableSet[𝓕 t] B :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hC₀0) t).of_compl
  refine ⟨fun t ↦ B.indicator (C₀ t), ⟨fun t ↦ (hC₀a t).indicator (hBm t), fun ω ↦ ?_, fun ω ↦ ?_,
    fun ω ↦ ?_⟩, fun R hR ↦ ?_, fun n ω ↦ g n (ω, ⟨T, hTD⟩) - c, fun n ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ B
    · simp only [indicator_of_mem hω]
      exact isRightContinuous_rightValue hTD (hx0 ω)
    · simp only [indicator_of_notMem hω]
      exact continuous_const.isRightContinuous
  · by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]
      exact hω
    · rw [indicator_of_notMem hω]
  · by_cases hω : ω ∈ B
    · simp only [indicator_of_mem hω]
      exact hC₀m ω
    · simp only [indicator_of_notMem hω]
      exact monotone_const
  · have := (h𝒬 R hR).isProb
    refine (hlim hR).1.congr_ae (fun t ↦ ?_) fun t ↦ ?_
    · exact ((ha _).add ((hC₀a _).indicator (hBm _))).mono (𝓕.mono (min_le_left t T))
    · filter_upwards [(h𝒬 R hR).ac.ae_le hC₀0] with ω h
      simp only [Pi.add_apply, indicator_of_mem (show ω ∈ B from h), hC₀]
  · have hK : Convex ℝ ((fun h : Ω → ℝ ↦ (fun _ ↦ -c) + h) ⁻¹'
        convexHull ℝ (range fun k ↦ U (n + k) T)) :=
      (convex_convexHull ℝ _).translate_preimage_right _
    have h1 := (hK.linear_preimage (LinearMap.funLeft ℝ ℝ fun ω : Ω ↦
      (ω, (⟨T, hTD⟩ : D)))).convexHull_subset_iff.2 (range_subset_iff.2 fun k ↦
        subset_convexHull ℝ _ ⟨k, by
          funext ω
          simp [LinearMap.funLeft]⟩) (hg n)
    have e : (fun ω ↦ g n (ω, ⟨T, hTD⟩) - c) =
        (fun _ ↦ -c) + LinearMap.funLeft ℝ ℝ (fun ω ↦ (ω, (⟨T, hTD⟩ : D))) (g n) := by
      funext ω
      exact sub_eq_neg_add _ _
    change (fun ω ↦ g n (ω, ⟨T, hTD⟩) - c) ∈ _
    rw [e]
    exact h1
  · filter_upwards [hW', hC₀0] with ω h1 h2
    have h3 : B.indicator (C₀ T) ω = x ω ⟨T, hTD⟩ := by
      rw [indicator_of_mem h2]
      exact le_antisymm (rightValue_le (hx0 ω) (.inr rfl)) (le_rightValue hTD fun d hd ↦ hx ω
        (Subtype.coe_le_coe.1 (hd.elim le_of_lt fun h ↦ h.ge)))
    rw [h3]
    exact h1 ⟨T, hTD⟩

end Limit

/-! ### Maximal common supermartingales -/

section Maximal

variable {U : ℕ → ℝ≥0 → Ω → ℝ} {c : ℝ}

/-- The functions which are almost surely at least `-c`, and for which the mean of `exp (-f)` is at
most `r`, are a convex set. -/
theorem convex_setOf_integral_exp_neg_le [IsFiniteMeasure P] (c r : ℝ) :
    Convex ℝ {f : Ω → ℝ | AEStronglyMeasurable f P ∧ (∀ᵐ ω ∂P, -c ≤ f ω) ∧
      ∫ ω, Real.exp (-f ω) ∂P ≤ r} := by
  rintro f ⟨hf, hfc, hfr⟩ g ⟨hg, hgc, hgr⟩ p q hp hq hpq
  have hi {h : Ω → ℝ} (hh : AEStronglyMeasurable h P) (hhc : ∀ᵐ ω ∂P, -c ≤ h ω) :
      Integrable (fun ω ↦ Real.exp (-h ω)) P :=
    .of_bound (Real.continuous_exp.comp_aestronglyMeasurable hh.neg) (Real.exp c)
      (hhc.mono fun ω h ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.2 (by linarith))
  have hm : AEStronglyMeasurable (p • f + q • g) P := (hf.const_smul p).add (hg.const_smul q)
  have hb : ∀ᵐ ω ∂P, -c ≤ (p • f + q • g) ω := by
    filter_upwards [hfc, hgc] with ω h1 h2 using convex_Ici (-c) h1 h2 hp hq hpq
  refine ⟨hm, hb, ?_⟩
  calc ∫ ω, Real.exp (-(p • f + q • g) ω) ∂P
      ≤ ∫ ω, (p * Real.exp (-f ω) + q * Real.exp (-g ω)) ∂P := by
        refine integral_mono_ae (hi hm hb) (((hi hf hfc).const_mul p).add ((hi hg hgc).const_mul q))
          (.of_forall fun ω ↦ ?_)
        have := convexOn_exp.2 (mem_univ (-f ω)) (mem_univ (-g ω)) hp hq hpq
        simp only [smul_eq_mul] at this
        convert! this using 2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    _ = p * ∫ ω, Real.exp (-f ω) ∂P + q * ∫ ω, Real.exp (-g ω) ∂P := by
        rw [integral_add ((hi hf hfc).const_mul p) ((hi hg hgc).const_mul q), integral_const_mul,
          integral_const_mul]
    _ ≤ p * r + q * r := by gcongr
    _ = r := by rw [← add_mul, hpq, one_mul]

/-- Let the functions `f n` have a common lower bound, and let the upper limit of the means of
`exp (-f n)` be at most `r`. If forward convex combinations of the `f n` converge almost surely to
`h`, then the mean of `exp (-h)` is at most `r`. -/
theorem integral_exp_neg_le_of_tendsto [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ} {h : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hfc : ∀ n, ∀ᵐ ω ∂P, -c ≤ f n ω) {r : ℝ}
    (hfr : ∀ ε > 0, ∀ᶠ n in atTop, ∫ ω, Real.exp (-f n ω) ∂P ≤ r + ε)
    (hg : ∀ n, g n ∈ convexHull ℝ (range fun k ↦ f (n + k)))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ g n ω) atTop (𝓝 (h ω))) :
    ∫ ω, Real.exp (-h ω) ∂P ≤ r := by
  have h1 (n) : g n ∈ {f : Ω → ℝ | AEStronglyMeasurable f P ∧ (∀ᵐ ω ∂P, -c ≤ f ω)} := by
    refine convexHull_min (range_subset_iff.2 fun k ↦ ?_) ?_ (hg n)
    · exact ⟨hf _, hfc _⟩
    · rintro f ⟨hf, hfc⟩ g ⟨hg, hgc⟩ p q hp hq hpq
      refine ⟨(hf.const_smul p).add (hg.const_smul q), ?_⟩
      filter_upwards [hfc, hgc] with ω h1 h2 using convex_Ici (-c) h1 h2 hp hq hpq
  have h2 : Tendsto (fun n ↦ ∫ ω, Real.exp (-g n ω) ∂P) atTop (𝓝 (∫ ω, Real.exp (-h ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp c)
      (fun n ↦ Real.continuous_exp.comp_aestronglyMeasurable (h1 n).1.neg) (integrable_const _)
      (fun n ↦ (h1 n).2.mono fun ω h ↦ ?_)
      (hlim.mono fun ω h ↦ (Real.continuous_exp.tendsto _).comp h.neg)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (by linarith)
  refine le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto h2 ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfr ε hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h3 (k : ℕ) : f (n + k) ∈ {f : Ω → ℝ | AEStronglyMeasurable f P ∧ (∀ᵐ ω ∂P, -c ≤ f ω) ∧
      ∫ ω, Real.exp (-f ω) ∂P ≤ r + ε} := ⟨hf _, hfc _, hN _ (by omega)⟩
  exact (convexHull_min (range_subset_iff.2 h3) (convex_setOf_integral_exp_neg_le c _) (hg n)).2.2

/-- **There is a maximal common supermartingale above each one.** -/
theorem IsCommonSupermartingale.exists_isMaximalSupermartingale [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (h𝒬 : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    (hne : 𝒬.Nonempty) (hV : IsCommonSupermartingale 𝓕 𝒬 T V) (ha : StronglyAdapted 𝓕 V)
    (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ} (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, b ≤ V t ω) :
    ∃ C, IsCadlagIncreasing 𝓕 C ∧ IsMaximalSupermartingale 𝓕 P 𝒬 T (V + C) := by
  set 𝒞 : Set (ℝ≥0 → Ω → ℝ) := {C | IsCadlagIncreasing 𝓕 C ∧ IsCommonSupermartingale 𝓕 𝒬 T (V + C)}
    with h𝒞
  set J : (ℝ≥0 → Ω → ℝ) → ℝ := fun C ↦ ∫ ω, Real.exp (-(V + C) T ω) ∂P with hJ
  have hm {C} (hC : C ∈ 𝒞) : AEStronglyMeasurable ((V + C) T) P :=
    (((ha T).add (hC.1.adapted T)).mono (𝓕.le T)).aestronglyMeasurable
  have hbC {C} (hC : C ∈ 𝒞) : ∀ᵐ ω ∂P, ∀ t ≤ T, -(-b) ≤ (V + C) t ω := hb.mono fun ω h t ht ↦ by
    have := hC.1.nonneg t ω
    simp only [Pi.add_apply]
    linarith [h t ht]
  have hJ0 : BddBelow (J '' 𝒞) := ⟨0, forall_mem_image.2 fun C _ ↦
    integral_nonneg fun _ ↦ Real.exp_nonneg _⟩
  have hne𝒞 : (J '' 𝒞).Nonempty := by
    refine ⟨_, mem_image_of_mem J (x := 0) ⟨⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦
      continuous_const.isRightContinuous, fun _ ↦ rfl, fun _ ↦ monotone_const⟩, ?_⟩⟩
    rwa [add_zero]
  obtain ⟨j, -, hj, hj𝒞⟩ := exists_seq_tendsto_sInf hne𝒞 hJ0
  choose C hC hCj using hj𝒞
  obtain ⟨E, hE⟩ := exists_isTimeExhaustion T
  obtain ⟨C₁, hC₁, hVC₁, g, hg, hlim⟩ := hV.exists_isCadlagIncreasing_of_approx (c := -b)
    (U := fun n ↦ V + C n) h𝒬 hne ha hr hb (fun n ↦ (hC n).2)
    (fun n ↦ .of_forall fun ω ↦ by simp [(hC n).1.zero ω]) (fun n ↦ hbC (hC n)) hE
    (.of_forall fun ω ε hε ↦ .of_forall fun n a _ b _ hab ↦ by
      have := (hC n).1.mono ω hab
      simp only [Pi.add_apply, add_sub_cancel_left]
      linarith)
  have hC₁' : C₁ ∈ 𝒞 := ⟨hC₁, hVC₁⟩
  have hmin : J C₁ ≤ sInf (J '' 𝒞) :=
    integral_exp_neg_le_of_tendsto (fun n ↦ hm (hC n))
      (fun n ↦ (hbC (hC n)).mono fun ω h ↦ h T le_rfl)
      (fun ε hε ↦ by
        filter_upwards [hj.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn
        exact ((hCj n).trans_lt hn).le) hg hlim
  have hi {C} (hC : C ∈ 𝒞) : Integrable (fun ω ↦ Real.exp (-(V + C) T ω)) P :=
    .of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hm hC).neg) (Real.exp (-b))
      ((hbC hC).mono fun ω h ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.2 (neg_le.1 (h T le_rfl)))
  refine ⟨C₁, hC₁, hVC₁, fun C₂ hC₂ hV₂ ↦ ?_⟩
  have hC₂' : C₁ + C₂ ∈ 𝒞 := ⟨hC₁.add hC₂, by rwa [← add_assoc]⟩
  have hle : (fun ω ↦ Real.exp (-(V + (C₁ + C₂)) T ω)) ≤ᵐ[P] fun ω ↦ Real.exp (-(V + C₁) T ω) :=
    .of_forall fun ω ↦ Real.exp_le_exp.2 (by
      have := hC₂.nonneg T ω
      simp only [Pi.add_apply]
      linarith)
  have h1 := (integral_eq_iff_of_ae_le (hi hC₂') (hi hC₁') hle).1
    (le_antisymm (integral_mono_ae (hi hC₂') (hi hC₁') hle)
      (hmin.trans (csInf_le hJ0 (mem_image_of_mem J hC₂'))))
  filter_upwards [h1] with ω h
  have := Real.exp_injective h
  simp only [Pi.add_apply] at this
  simp only [Pi.zero_apply]
  linarith

/-- **Little can be gained above a maximal common supermartingale.** A common supermartingale with
the same initial value whose excess over `V` falls by at least `η` between two times of a finite set
with a probability of at most `η` is hardly larger than `V` at the time `T`. The numbers `η` and the
finite set do not depend on it, only on its lower bound. -/
theorem IsMaximalSupermartingale.exists_measure_le [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (h𝒬 : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    (hne : 𝒬.Nonempty) (hV : IsMaximalSupermartingale 𝓕 P 𝒬 T V) (ha : StronglyAdapted 𝓕 V)
    (hr : ∀ ω, IsRightContinuous (V · ω)) (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ V t ω)
    {E : ℕ → Finset ℝ≥0} (hE : IsTimeExhaustion E T) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ N, ∀ U : ℝ≥0 → Ω → ℝ, IsCommonSupermartingale 𝓕 𝒬 T U → U 0 =ᵐ[P] V 0 →
      (∀ᵐ ω ∂P, ∀ t ≤ T, -c ≤ U t ω) →
      P {ω | ∃ a ∈ E N, ∃ b ∈ E N, a ≤ b ∧ U b ω - V b ω + η < U a ω - V a ω} ≤ ENNReal.ofReal η →
      P {ω | ε ≤ U T ω - V T ω} ≤ ENNReal.ofReal ε := by
  by_contra! h
  choose U hU hU0 hUb hUE hUT using fun n : ℕ ↦ h ((1 / 2) ^ n) (by positivity) n
  have hsum : ∑' n : ℕ, P {ω | ∃ a ∈ E n, ∃ b ∈ E n, a ≤ b ∧
      U n b ω - V b ω + (1 / 2) ^ n < U n a ω - V a ω} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hUE)
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).tsum_ofReal_ne_top
  have hUE' : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ a ∈ E n, ∀ b ∈ E n, a ≤ b →
      U n a ω - V a ω ≤ U n b ω - V b ω + ε := by
    filter_upwards [ae_eventually_notMem hsum] with ω h1 δ hδ
    filter_upwards [h1, (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity)
      (by norm_num)).eventually (gt_mem_nhds hδ)] with n h2 h3 a ha b hb hab
    by_contra! h4
    exact h2 ⟨a, ha, b, hb, hab, by linarith⟩
  obtain ⟨C, hC, hVC, g, hg, hlim⟩ := hV.1.exists_isCadlagIncreasing_of_approx h𝒬 hne ha hr hb hU
    hU0 hUb hE hUE'
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n ↦ g n ω) atTop (𝓝 (V T ω)) := by
    filter_upwards [hlim, hV.2 C hC hVC] with ω h1 h2
    rwa [h2, Pi.zero_apply, add_zero] at h1
  have hUm (n) : AEStronglyMeasurable (U n T) P := by
    obtain ⟨Q, hQ⟩ := hne
    have h1 := (hU n Q hQ).stronglyAdapted T
    rw [min_self] at h1
    exact (h1.mono (𝓕.le T)).aestronglyMeasurable
  have hVm : Measurable (V T) := ((ha T).mono (𝓕.le T)).measurable
  -- a level below which `V T` lies except on an event of probability `ε / 2`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, P {ω | (M : ℝ) ≤ V T ω} ≤ ENNReal.ofReal (ε / 2) := by
    have h1 : Tendsto (fun M : ℕ ↦ P {ω | (M : ℝ) ≤ V T ω}) atTop (𝓝 0) := by
      have h2 := tendsto_measure_iInter_atTop (μ := P) (s := fun M : ℕ ↦ {ω | (M : ℝ) ≤ V T ω})
        (fun M ↦ (measurableSet_le measurable_const hVm).nullMeasurableSet)
        (fun M N hMN ω (h : (N : ℝ) ≤ V T ω) ↦ show (M : ℝ) ≤ V T ω from
          (Nat.cast_le.2 hMN).trans h) ⟨0, measure_ne_top P _⟩
      have h3 : ⋂ M : ℕ, {ω | (M : ℝ) ≤ V T ω} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
        obtain ⟨M, hM⟩ := exists_nat_gt (V T ω)
        exact hM.not_ge (mem_iInter.1 hω M)
      rwa [h3, measure_empty] at h2
    exact (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hε)))).exists
  set κ : ℝ := (1 - Real.exp (-ε)) * Real.exp (-M) with hκ
  have hκ0 : 0 < κ :=
    mul_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε))) (Real.exp_pos _)
  set B : ℕ → Set Ω := fun n ↦ {ω | ε ≤ U n T ω - V T ω ∧ V T ω < M} with hB
  have hBm (n) : NullMeasurableSet (B n) P :=
    (nullMeasurableSet_le aemeasurable_const ((hUm n).aemeasurable.sub hVm.aemeasurable)).inter
      (measurableSet_lt hVm measurable_const).nullMeasurableSet
  have hBP (n) : ε / 2 ≤ P.real (B n) := by
    have h1 : ENNReal.ofReal ε < P (B n) + ENNReal.ofReal (ε / 2) := by
      refine (hUT n).trans_le ((measure_mono fun ω hω ↦ ?_).trans ((measure_union_le (B n)
        {ω | (M : ℝ) ≤ V T ω}).trans (add_le_add_right hM _)))
      rcases lt_or_ge (V T ω) M with h | h
      exacts [.inl ⟨hω, h⟩, .inr h]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (B n)),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (half_pos hε).le,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le] at h1
    change ε / 2 ≤ (P (B n)).toReal
    linarith
  set e : ℕ → Ω → ℝ := fun n ω ↦ max (Real.exp (-U n T ω) - Real.exp (-V T ω)) 0 with he
  have hem (n) : AEStronglyMeasurable (e n) P :=
    ((Real.continuous_exp.comp_aestronglyMeasurable (hUm n).neg).sub
      (Real.continuous_exp.comp_aestronglyMeasurable hVm.aestronglyMeasurable.neg)).sup
        aestronglyMeasurable_const
  have hexp (n) : ∀ᵐ ω ∂P, Real.exp (-U n T ω) ≤ Real.exp c := (hUb n).mono fun ω h ↦
    Real.exp_le_exp.2 (neg_le.1 (h T le_rfl))
  have heb (n) : ∀ᵐ ω ∂P, ‖e n ω‖ ≤ Real.exp c := (hexp n).mono fun ω h ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [Real.exp_pos (-V T ω)]) (Real.exp_nonneg _)
  have helim : Tendsto (fun n ↦ ∫ ω, e n ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence _ hem (integrable_const (Real.exp c)) heb ?_
    filter_upwards [hUE', ae_all_iff.2 hU0] with ω h1 h2
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le (le_max_right _ _),
      fun a ha ↦ ?_⟩
    have h3 : Tendsto (fun δ : ℝ ↦ Real.exp (-V T ω + δ)) (𝓝[>] 0) (𝓝 (Real.exp (-V T ω))) := by
      have : Continuous fun δ : ℝ ↦ Real.exp (-V T ω + δ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hδ0⟩ := ((h3.eventually (gt_mem_nhds (lt_add_of_pos_right _ ha))).and
      self_mem_nhdsWithin).exists
    filter_upwards [h1 δ hδ0] with n hn
    have h4 := hn 0 (hE.mono (Nat.zero_le n) hE.zero_mem) T (hE.mono (Nat.zero_le n) hE.last_mem)
      zero_le
    rw [h2 n, sub_self] at h4
    refine max_lt ?_ ha
    have h5 : Real.exp (-U n T ω) ≤ Real.exp (-V T ω + δ) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hVi : Integrable (fun ω ↦ Real.exp (-V T ω)) P :=
    .of_bound (Real.continuous_exp.comp_aestronglyMeasurable hVm.aestronglyMeasurable.neg) 1
      (hb.mono fun ω h ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        exact neg_nonpos.2 (h T le_rfl))
  have hle (n) : ∫ ω, Real.exp (-U n T ω) ∂P ≤
      ∫ ω, Real.exp (-V T ω) ∂P - κ * (ε / 2) + ∫ ω, e n ω ∂P := by
    have hei : Integrable (e n) P := .of_bound (hem n) _ (heb n)
    have hBi : Integrable ((B n).indicator fun _ ↦ κ) P := (integrable_const κ).indicator₀ (hBm n)
    calc ∫ ω, Real.exp (-U n T ω) ∂P
        ≤ ∫ ω, (Real.exp (-V T ω) - (B n).indicator (fun _ ↦ κ) ω + e n ω) ∂P := by
          refine integral_mono_ae (.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
            (hUm n).neg) (Real.exp c) ((hexp n).mono fun ω h ↦ by
              rwa [Real.norm_of_nonneg (Real.exp_nonneg _)])) ((hVi.sub hBi).add hei)
            (.of_forall fun ω ↦ ?_)
          by_cases hω : ω ∈ B n
          · have h1 : Real.exp (-U n T ω) ≤ Real.exp (-V T ω) * Real.exp (-ε) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith [hω.1])
            have h2 : Real.exp (-M) ≤ Real.exp (-V T ω) := Real.exp_le_exp.2 (by linarith [hω.2])
            have h3 : κ ≤ (1 - Real.exp (-ε)) * Real.exp (-V T ω) :=
              mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
            simp only [indicator_of_mem hω]
            linarith [le_max_right (Real.exp (-U n T ω) - Real.exp (-V T ω)) 0]
          · simp only [indicator_of_notMem hω, he]
            linarith [le_max_left (Real.exp (-U n T ω) - Real.exp (-V T ω)) 0]
      _ = ∫ ω, Real.exp (-V T ω) ∂P - κ * P.real (B n) + ∫ ω, e n ω ∂P := by
          rw [integral_add (f := fun ω ↦ Real.exp (-V T ω) - (B n).indicator (fun _ ↦ κ) ω)
            (hVi.sub hBi) hei, integral_sub hVi hBi,
            integral_indicator₀ (hBm n), setIntegral_const, smul_eq_mul, mul_comm κ]
      _ ≤ _ := by gcongr; exact hBP n
  have h1 := integral_exp_neg_le_of_tendsto (r := ∫ ω, Real.exp (-V T ω) ∂P - κ * (ε / 2)) hUm
    (fun n ↦ (hUb n).mono fun ω h ↦ h T le_rfl) (fun δ hδ ↦ by
      filter_upwards [helim.eventually (gt_mem_nhds hδ)] with n hn
      linarith [hle n]) hg hlim'
  linarith [mul_pos hκ0 (half_pos hε)]

end Maximal

end MathFinLib
