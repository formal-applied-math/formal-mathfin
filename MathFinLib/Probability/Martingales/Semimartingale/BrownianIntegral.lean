/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral

/-!
# The Brownian integral is the integral against a semimartingale

The library integrates against a Brownian motion `B` in two ways. The Itô integral `localItoMod`
starts from the isometry between `L²(dt ⊗ P)` and `L²(P)` and is extended by stopping to predictable
integrands that are square integrable in time on every path. An integral operator
(`IsIntegralOperator`) integrates locally bounded predictable processes against any semimartingale,
with jumps or without, and starts from simple processes and dominated convergence. Here the two are
shown to agree wherever both are defined: for every predictable, locally bounded integrand that is
square integrable in time.

The proof is a monotone class argument. For a simple process both integrals are the same finite sum.
Both are linear, and both pass to limits of uniformly bounded sequences, the Itô integral by Doob's
inequality and the operator by definition. So they agree for bounded integrands. A locally bounded
integrand is bounded up to stopping times that tend to infinity, and both integrals up to a stopping
time depend only on the integrand up to that time.

The Itô integral keeps a wider class of integrands in one respect: a predictable process can be
square integrable in time on every path without being locally bounded.

## Main results

* `IsIntegralOperator.localItoMod_ae_eq`: the Itô integral is the integral of the operator.
* `localItoMod_simpleProcess_ae_eq`: the Itô integral of a simple process is its finite sum.
* `exists_isLocalMartingale_localItoMod_ae_eq`: one local martingale on the half-line is the Itô
  integral on every horizon.

## References

* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], chapter IV

## Tags

stochastic integral, Itô integral, Brownian motion, semimartingale, monotone class theorem,
predictable process, local martingale, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonContinuous
  MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonProcess MathFinLib.FilteredIto.CommonProcessGeneral
  MathFinLib.FilteredIto.CommonProcessLocalMartingale MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {B σ : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ}
  {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit [IsProbabilityMeasure P] in
/-- A bounded predictable process is square integrable in time on every path. -/
theorem _root_.MathFinLib.FilteredIto.LocalIto.PathwiseSquareIntegrable.of_bounded
    (hσ : IsStronglyPredictable 𝓕 σ) {c : ℝ} (hc : ∀ t ω, |σ t ω| ≤ c) :
    PathwiseSquareIntegrable 𝓕 T σ := by
  have h1 : PathwiseSquareIntegrable 𝓕 T fun _ (_ : Ω) ↦ (1 : ℝ) :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ continuous_const
  simpa using h1.bdd_mul hσ hc

/-- **The Itô integral of a simple process is its finite sum**, almost surely at all times of the
horizon at once. The intervals of the simple process may end after the horizon. -/
theorem localItoMod_simpleProcess_ae_eq (hB : IsFilteredPreBrownian B 𝓕 P)
    (hBc : ∀ ω, Continuous (B · ω)) (V : SimpleProcess ℝ 𝓕) (h : PathwiseSquareIntegrable 𝓕 T ⇑V) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = simpleInt V B t ω := by
  -- a horizon after the last interval
  set S : ℝ≥0 := max T (V.value.support.sup Prod.snd)
  let W : TBoundedSP S 𝓕 := ⟨V, fun p hp ↦
    (Finset.le_sup (f := Prod.snd) hp).trans (le_max_right T _)⟩
  obtain ⟨c, hc⟩ := V.coe_bounded
  have h' : PathwiseSquareIntegrable 𝓕 S ⇑V := .of_bounded V.isStronglyPredictable hc
  have h1 : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 S, localItoMod hB h' t ω = simpleInt V B t ω := by
    refine ae_forall_eq_of_continuousOn (localItoMod_continuousOn hB hBc h') (.of_forall fun ω ↦
      (itoSimpleProcess_pathContinuous hB.measurable_eval hBc V ω).continuousOn) fun t ht ↦ ?_
    have h2 := itoContinuousMod_modification hB S hB.measurable_eval hBc
      (simpleAssemblyT (μ := P) S 𝓕 W) ht.2
    rw [itoProcessCLM_simpleAssemblyT] at h2
    filter_upwards [localItoMod_eq_continuousMod hB hBc h' (simpleAssemblyT (μ := P) S 𝓕 W)
      (coeFn_simpleAssemblyOfMeasure S 𝓕 _ W), h2,
      (memLp_itoSimpleProcess hB hB.measurable_eval V t).coeFn_toLp] with ω a b c
    exact (a t ht.2).trans (b.trans c)
  filter_upwards [localItoMod_eq_of_le_horizon hB hBc h h' (le_max_left T _), h1] with ω a b t ht
  rw [a t ht, b t ⟨zero_le, ht.trans (le_max_left T _)⟩]

/-- The two integrals agree for a bounded predictable integrand. -/
private theorem localItoMod_ae_eq_of_bounded (hI : IsIntegralOperator 𝓕 P B I)
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω))
    (hH : StronglyMeasurable[𝓕.predictable] H) (hb : ∃ c, ∀ z, |H z| ≤ c)
    (h : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ H (s, ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = I H t ω := by
  refine predictable_induction_of_bounded (𝓕 := 𝓕) (H := H)
    (C := fun H ↦ ∀ h : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ H (s, ω),
      ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = I H t ω)
    (fun V h ↦ ?_) (fun a H G hH ⟨c, hc⟩ hG ⟨c', hc'⟩ hCH hCG h ↦ ?_)
    (fun Hn H c hHn hH hc hlim hC h ↦ ?_) hH hb h
  · filter_upwards [localItoMod_simpleProcess_ae_eq hB hBc V h, hI.simple V] with ω h1 h2 t ht
    exact (h1 t ht).trans (h2 t).symm
  · have hH' : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ H (s, ω) :=
      .of_bounded hH fun s ω ↦ hc (s, ω)
    have hG' : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ G (s, ω) :=
      .of_bounded hG fun s ω ↦ hc' (s, ω)
    filter_upwards [hCH hH', hCG hG', localItoMod_linearCombination hB hBc hH' hG' h 1 a
      (.of_forall fun ω ↦ .of_forall fun s ↦ by simp), hI.add_smul a H G hH
      (isLocallyBounded_of_bounded hc) hG (isLocallyBounded_of_bounded hc')] with ω h1 h2 h3 h4 t ht
    rw [h3 t ht, h1 t ht, h2 t ht, h4 t, one_mul]
  · have hn (n : ℕ) : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ Hn n (s, ω) :=
      .of_bounded (hHn n) fun s ω ↦ hc n (s, ω)
    obtain ⟨ns, hns, h1⟩ := exists_subseq_tendstoUniformlyOn_localItoMod (κ := Unit)
      (W := fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ hBc) (σ := fun _ n s ω ↦ Hn n (s, ω))
      (σ₀ := fun _ s ω ↦ H (s, ω)) (G := fun _ _ ↦ c) (fun _ ↦ hn) (fun _ ↦ h) (memLp_const c)
      (fun _ n t ω ↦ hc n (t, ω)) fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ hlim (t, ω)
    obtain ⟨φ, hφ, h2⟩ := (hI.isBoundedIntegralOperator.tendsto (fun n ↦ Hn (ns n)) H c
      (fun n ↦ hHn _) hH (fun n ↦ hc _)
      fun z ↦ (hlim z).comp hns.tendsto_atTop).exists_subseq_ae_tendsto
    filter_upwards [h1, h2, ae_all_iff.2 fun n ↦ hC n (hn n)] with ω h1 h2 h3 t ht
    exact tendsto_nhds_unique (((h1 ()).tendsto_at ⟨zero_le, ht⟩).comp hφ)
      ((h2 t).congr fun k ↦ (h3 _ t ht).symm)

/-- **The Itô integral is the integral of the operator.** Let `B` be a Brownian motion with
continuous paths for a filtration, and let `I` be an integral operator of `B`. Let `σ` be
predictable, locally bounded and square integrable in time on `[0, T]`. Then the Itô integral of `σ`
is `∫ σ dB` in the sense of `I`, almost surely at all times of `[0, T]` at once. The filtration need
not be complete. -/
theorem IsIntegralOperator.localItoMod_ae_eq (hI : IsIntegralOperator 𝓕 P B I)
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω))
    (hb : IsLocallyBounded 𝓕 P (Function.uncurry σ)) (h : PathwiseSquareIntegrable 𝓕 T σ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = I (Function.uncurry σ) t ω := by
  have ⟨ρ, c, hρ, hc⟩ := hb
  have hσ : StronglyMeasurable[𝓕.predictable] (Function.uncurry σ) := h.predictable
  -- the integrand cut off at a bound that holds up to `ρ n`
  let G (n : ℕ) : ℝ≥0 × Ω → ℝ := fun z ↦ clampM ⌈c n⌉₊ (Function.uncurry σ z)
  have hG (n : ℕ) : StronglyMeasurable[𝓕.predictable] (G n) :=
    (continuous_clampM _).comp_stronglyMeasurable hσ
  have hGc (n : ℕ) (z : ℝ≥0 × Ω) : |G n z| ≤ ⌈c n⌉₊ := clampM_abs_le (Nat.cast_nonneg _) _
  have hG' (n : ℕ) : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ G n (s, ω) :=
    .of_bounded (hG n) fun s ω ↦ hGc n (s, ω)
  have he (n : ℕ) (ω : Ω) (t : ℝ≥0) (h0 : 0 < t) (ht : (t : WithTop ℝ≥0) ≤ ρ n ω) :
      Function.uncurry σ (t, ω) = G n (t, ω) :=
    (clampM_eq_self ((hc n ω t h0 ht).trans (Nat.le_ceil _))).symm
  filter_upwards [hρ.tendsto_top,
    ae_all_iff.2 fun n ↦ localItoMod_eq_until hB hBc h (hG' n) (isStop_cap (hρ.isStoppingTime n) T)
      (.of_forall fun ω t ht hle ↦ he n ω t ht.1 <| by
        have := WithTop.coe_le_coe.2 hle
        rw [coe_untopA_min] at this
        exact this.trans (min_le_right _ _)),
    ae_all_iff.2 fun n ↦ localItoMod_ae_eq_of_bounded hI hB hBc (hG n) ⟨_, hGc n⟩ (hG' n),
    ae_all_iff.2 fun n ↦ hI.stoppedProcess_ae_eq (hρ.isStoppingTime n) hσ hb,
    ae_all_iff.2 fun n ↦ hI.stoppedProcess_ae_eq (hρ.isStoppingTime n) (hG n)
      (isLocallyBounded_of_bounded (hGc n))] with ω h1 h2 h3 h4 h5 t ht
  obtain ⟨n, hn⟩ := (h1.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
  have htn : (t : WithTop ℝ≥0) ≤ ρ n ω := (WithTop.coe_le_coe.2 ht).trans hn.le
  have h6 := (h4 n t).trans ((congrFun (congrFun (congrArg I (cutIoc_congr (he n))) t) ω).trans
    (h5 n t).symm)
  rw [stoppedProcess_eq_of_le htn, stoppedProcess_eq_of_le htn] at h6
  rw [h2 n t ht ?_, h3 n t ht, h6]
  rw [← WithTop.coe_le_coe, coe_untopA_min]
  exact le_min (WithTop.coe_le_coe.2 ht) htn

/-- **The Itô integral on every horizon at once.** Let `B` be a Brownian motion with continuous
paths for a complete filtration, and let `σ` be predictable and locally bounded. There is one local
martingale `Y` on the half-line, with almost surely continuous paths, which is the Itô integral of
`σ` on `[0, T]` for every horizon `T` on which `σ` is square integrable in time. -/
theorem exists_isLocalMartingale_localItoMod_ae_eq [𝓕.IsComplete P]
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω))
    (hσ : IsStronglyPredictable 𝓕 σ) (hb : IsLocallyBounded 𝓕 P (Function.uncurry σ)) :
    ∃ Y, IsLocalMartingale Y 𝓕 P ∧ StronglyAdapted 𝓕 Y ∧ (∀ᵐ ω ∂P, Continuous (Y · ω)) ∧
      ∀ (T : ℝ≥0) (h : PathwiseSquareIntegrable 𝓕 T σ),
        ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = Y t ω := by
  have hBl : IsLocalMartingale B 𝓕 P :=
    .of_prop ⟨hB.isMarkovMartingale.martingale, fun ω ↦ (hBc ω).isCadlag⟩
  obtain ⟨I, hI⟩ := (isIntegrator_of_isLocalMartingale hBl hB.stronglyAdapted fun ω ↦
    (hBc ω).isCadlag).exists_isIntegralOperator
  exact ⟨_, hI.isLocalMartingale hBl hσ hb, hI.adapted _ hσ hb,
    hI.ae_continuous (.of_forall hBc) hσ hb, fun T h ↦ hI.localItoMod_ae_eq hB hBc hb h⟩

end MathFinLib
