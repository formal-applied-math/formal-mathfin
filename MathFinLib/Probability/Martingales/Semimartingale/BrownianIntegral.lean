/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableItoFormula
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHalfLine
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon
public import MathFinLib.Probability.Martingales.Semimartingale.CovariationOfIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.LocalMartingaleIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracket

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

Neither class of integrands contains the other. A predictable process can be square integrable in
time on every path without being locally bounded. Local boundedness is a property of almost every
path, while the Itô integral asks for square integrability on every path; for a complete filtration
a locally bounded process has a version that both integrals accept.

## Main results

* `IsIntegralOperator.localItoMod_ae_eq`: the Itô integral is the integral of the operator.
* `localItoMod_simpleProcess_ae_eq`: the Itô integral of a simple process is its finite sum.
* `exists_isVectorIntegral_localItoMod_ae_eq`: an integrand which is square integrable in time on
  every path, locally bounded or not, is integrable against `B` in the sense of `IsVectorIntegral`,
  and the two integrals agree.
* `IsLocallyBounded.exists_pathwiseSquareIntegrable`: a predictable, locally bounded process has a
  version that is square integrable in time on every path, for a complete filtration.
* `exists_isLocalMartingale_localItoMod_ae_eq`: one local martingale on the half-line is the Itô
  integral of all such versions on every horizon.
* `tendsto_measure_leftSum_localItoMod`: the left-point sums over any sequence of grids whose steps
  tend to `0` converge to the Itô integral, uniformly on `[0, T]` in probability.
* `IsIntegralOperator.martingale_of_lintegral_sq_ne_top`: the integral `∫ H dB` is a martingale if
  `E ∫₀ᵗ H² ds` is finite for all `t`.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2.D
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter II
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], chapter IV

## Tags

stochastic integral, Itô integral, Brownian motion, semimartingale, monotone class theorem,
predictable process, local martingale, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonContinuous
  MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonProcess MathFinLib.FilteredIto.CommonProcessGeneral
  MathFinLib.FilteredIto.CommonStopping MathFinLib.FilteredIto.LocalIto
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {B σ : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ}
  {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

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
  have h1 : ∀ᵐ ω ∂P, ∀ t ≤ S, localItoMod hB h' t ω = simpleInt V B t ω := by
    refine ae_forall_eq_of_continuousOn S (localItoMod_continuousOn hB hBc h') (.of_forall fun ω ↦
      (itoSimpleProcess_pathContinuous hBc V ω).continuousOn) fun t ht ↦ ?_
    have h2 := itoContinuousMod_modification hB S hBc
      (simpleAssemblyT (μ := P) S 𝓕 W) ht
    rw [itoProcessCLM_simpleAssemblyT] at h2
    filter_upwards [localItoMod_eq_continuousMod hB hBc h' (simpleAssemblyT (μ := P) S 𝓕 W)
      (coeFn_simpleAssemblyOfMeasure S 𝓕 _ W), h2,
      (memLp_itoSimpleProcess hB V t).coeFn_toLp] with ω a b c
    exact (a t ht).trans (b.trans c)
  filter_upwards [localItoMod_eq_of_le_horizon hB hBc h h' (le_max_left T _), h1] with ω a b t ht
  rw [a t ht, b t (ht.trans (le_max_left T _))]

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
      fun z ↦ (hlim z).comp hns.tendsto_atTop).exists_subseq
    filter_upwards [h1, h2, ae_all_iff.2 fun n ↦ hC n (hn n)] with ω h1 h2 h3 t ht
    exact tendsto_nhds_unique (((h1 ()).tendsto_at ⟨zero_le, ht⟩).comp hφ.tendsto_atTop)
      ((tendsto_of_supUpTo le_rfl (h2 t)).congr fun k ↦ (h3 _ t ht).symm)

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
      (.of_forall fun ω t ht hle ↦ he n ω t ht.1 (le_untopA_min_iff.1 hle).2),
    ae_all_iff.2 fun n ↦ localItoMod_ae_eq_of_bounded hI hB hBc (hG n) ⟨_, hGc n⟩ (hG' n),
    ae_all_iff.2 fun n ↦ hI.ae_eq_of_eqOn (hρ.isStoppingTime n) hσ hb (hG n)
      (isLocallyBounded_of_bounded (hGc n)) (he n)] with ω h1 h2 h3 h4 t ht
  obtain ⟨n, hn⟩ := (h1.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
  have htn : (t : WithTop ℝ≥0) ≤ ρ n ω := (WithTop.coe_le_coe.2 ht).trans hn.le
  rw [h2 n t ht (le_untopA_min_iff.2 ⟨ht, htn⟩), h3 n t ht, h4 n t htn]

omit [IsProbabilityMeasure P] in
/-- **A predictable, locally bounded process has a version that the Itô integral accepts**, for a
complete filtration: it is set to zero on the null event on which its path is not bounded. The
version is square integrable in time on every path and on every horizon, and it is locally bounded
too. -/
theorem IsLocallyBounded.exists_pathwiseSquareIntegrable [𝓕.IsComplete P]
    (hb : IsLocallyBounded 𝓕 P (Function.uncurry σ)) (hσ : IsStronglyPredictable 𝓕 σ) :
    ∃ v : ℝ≥0 → Ω → ℝ, (∀ T, PathwiseSquareIntegrable 𝓕 T v) ∧
      IsLocallyBounded 𝓕 P (Function.uncurry v) ∧ ∀ᵐ ω ∂P, ∀ t, v t ω = σ t ω := by
  set G : Set Ω := {ω | IsPathBounded (Function.uncurry σ) ω} with hG
  have hG0 : MeasurableSet[𝓕 0] G :=
    (Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓕) (ae_iff.1 hb.ae_isPathBounded)
      0).of_compl
  have hv : IsStronglyPredictable 𝓕 fun t ↦ G.indicator (σ t) := hσ.indicator_of_bot hG0
  have he : ∀ᵐ ω ∂P, ∀ t, G.indicator (σ t) ω = σ t ω :=
    hb.ae_isPathBounded.mono fun ω hω t ↦ indicator_of_mem (s := G) hω _
  refine ⟨fun t ↦ G.indicator (σ t), fun T ↦ ⟨hv, fun ω ↦ ?_⟩,
    hb.congr_ae (he.mono fun ω h t ↦ (h t).symm), he⟩
  by_cases hω : ω ∈ G
  · obtain ⟨c, hc⟩ := hω T
    have hm : Measurable fun s ↦ G.indicator (σ s) ω :=
      (hv.mono 𝓕.predictable_le_prod).measurable.comp measurable_prodMk_right
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (c ^ 2)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [indicator_of_mem hω, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc s hs) 2
  · simp [indicator_of_notMem hω]

/-- **The Itô integral on every horizon at once.** Let `B` be a Brownian motion with continuous
paths for a complete filtration, and let `σ` be predictable and locally bounded. There is one local
martingale `Y` on the half-line, with continuous paths, which on every horizon is the Itô integral of
every version of `σ` that is square integrable in time on every path. There is such a version by
`IsLocallyBounded.exists_pathwiseSquareIntegrable`, and `Y` is its integral on the half-line,
`exists_isLocalMartingale_forall_sum_localItoMod` with one Brownian motion. -/
theorem exists_isLocalMartingale_localItoMod_ae_eq [𝓕.IsComplete P]
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω))
    (hσ : IsStronglyPredictable 𝓕 σ) (hb : IsLocallyBounded 𝓕 P (Function.uncurry σ)) :
    ∃ Y, IsLocalMartingale Y 𝓕 P ∧ StronglyAdapted 𝓕 Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ (T : ℝ≥0) (v : ℝ≥0 → Ω → ℝ) (h : PathwiseSquareIntegrable 𝓕 T v),
        (∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, v s ω = σ s ω) →
          ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB h t ω = Y t ω := by
  obtain ⟨w, hw, -, hwσ⟩ := hb.exists_pathwiseSquareIntegrable hσ
  obtain ⟨Y, hY, hYa, hYc, -, hYe⟩ := exists_isLocalMartingale_forall_sum_localItoMod (κ := Unit)
    (ItoLocalMartingale.nullsAlg_le_of_isComplete 0) (W := fun _ ↦ B) (σ := fun _ ↦ w)
    (fun _ ↦ hB) (fun _ ↦ hBc) fun T _ ↦ hw T
  refine ⟨Y, hY, hYa, hYc, fun T v h hv ↦ ?_⟩
  have hvw : ∀ᵐ ω ∂P, ∀ᵐ s ∂timeMeasureT T, v s ω = w s ω := by
    filter_upwards [hv, hwσ] with ω h1 h2
    exact h1.mono fun s h3 ↦ h3.trans (h2 s).symm
  filter_upwards [localItoMod_congr hB hBc (hw T) h hvw, hYe T] with ω h1 h2 t ht
  exact (h1 t ht).trans ((h2 t ht).trans (Fintype.sum_unique _)).symm

/-- **Left-point Riemann sums converge to the Itô integral**, uniformly on `[0, T]` in probability.
The integrand is adapted, left-continuous and locally bounded, the filtration is complete, and the
grids are any deterministic ones whose steps tend to `0`. -/
theorem tendsto_measure_leftSum_localItoMod [𝓕.IsComplete P] (hB : IsFilteredPreBrownian B 𝓕 P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : StronglyAdapted 𝓕 σ)
    (hσc : ∀ ω, IsLeftContinuous (σ · ω)) (hb : IsLocallyBounded 𝓕 P (Function.uncurry σ))
    (h : PathwiseSquareIntegrable 𝓕 T σ) {g : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ} (hg : IsGridSequence g n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ∃ t ≤ T, ε ≤ |leftSum σ B (g m) (n m) t ω - localItoMod hB h t ω|})
      atTop (𝓝 0) := by
  obtain ⟨I, hI⟩ := (isIntegrator_brownian hB hBc).exists_isIntegralOperator
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoUcp_iff_forall_exists_le.1 (hI.tendstoUcp_leftSum_of_leftContinuous hσ hσc hb hg) T ε
      hε) (fun _ ↦ zero_le) fun m ↦ measure_mono_ae ?_
  filter_upwards [hI.localItoMod_ae_eq hB hBc hb h] with ω h1
  rintro ⟨t, ht, h2⟩
  exact ⟨t, ht, by rwa [h1 t ht] at h2⟩

/-- **An integral against a Brownian motion is a martingale** if its integrand has a finite second
moment. Let `P` be a probability measure, `𝓕` complete, `W` a Brownian motion of `𝓕` with continuous
paths and `J` an integral operator of `W`. If `H` is predictable and locally bounded with
`E ∫₀ᵗ H² ds < ∞` for all `t`, then `∫ H dW` is a martingale. -/
theorem IsIntegralOperator.martingale_of_lintegral_sq_ne_top [𝓕.IsComplete P]
    {W : ℝ≥0 → Ω → ℝ} {J : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hJ : IsIntegralOperator 𝓕 P W J) (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) (hH : StronglyMeasurable[𝓕.predictable] H)
    (hHb : IsLocallyBounded 𝓕 P H)
    (hHi : ∀ t, ∫⁻ ω, ∫⁻ s in Ioc 0 t, ‖H (s, ω)‖ₑ ^ 2 ∂timeMeasure ∂P ≠ ∞) :
    Martingale (J H) 𝓕 P := by
  have hWm := isLocalMartingale_brownian hW hWc
  have hN := hJ.isLocalMartingale hWm hH hHb
  have hNa := hJ.adapted H hH hHb
  have hNc := hJ.cadlag H hH hHb
  -- the quadratic variation of the integral
  obtain ⟨Y, I, L, hY, hYc, hYe, hI, hL, hIL⟩ := exists_isIntegralOperator_itoProcess hW hWc hJ
    (b := 0) stronglyMeasurable_const (isLocallyBounded_of_bounded (c := 0) (by simp)) hH hHb
    (X₀ := 0) stronglyMeasurable_const
  have hYN : ∀ᵐ ω ∂P, ∀ t, Y t ω = J H t ω := hYe.mono fun ω h t ↦ by simp [h t]
  have hIN : IsIntegralOperator 𝓕 P (J H) I :=
    hI.iff_of_sub_zero.2 (hYN.mono fun ω h t ↦ by rw [h, h])
  have hYc' (ω : Ω) : IsCadlag (Y · ω) := (hYc ω).isCadlag
  have hV : ∀ᵐ ω ∂P, ∀ t, covariation I I (J H) (J H) t ω
      = ∫ s in Ioc 0 t, H (s, ω) ^ 2 ∂timeMeasure := by
    filter_upwards [hL.one_ae_eq, ae_covariation_zero hI hI hY hYc' hY hYc',
      hIL 1 stronglyMeasurable_const (isLocallyBounded_of_bounded (c := 1) (by simp)),
      covariation_ae_eq_of_sub_zero hIN hI hIN hI hNa hNc hY hYc' hNa hNc hY hYc'
        (hYN.mono fun ω h t ↦ by rw [h, h]) (hYN.mono fun ω h t ↦ by rw [h, h])]
      with ω h1 h2 h3 h4 t
    rw [h4 t, ← sub_zero (covariation I I Y Y t ω), ← h2, ← h1 t, (h3 t).2]
    simp
  have h0 : ∀ᵐ ω ∂P, J H 0 ω = 0 := hJ.zero_ae_eq hH hHb
  have hs (T : ℝ≥0) : ∫⁻ ω, supUpTo T (J H) ω ^ 2 ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hHi T))
      ((lintegral_sq_supUpTo_le_covariation hN hNa hNc h0 hIN T).trans
        (mul_le_mul_right (lintegral_mono_ae ?_) _))
    filter_upwards [hV] with ω h
    rw [h T]
    exact (Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun s ↦ eNorm_pow _ _))
  have hsm (T : ℝ≥0) := (memLp_toReal_supUpTo (P := P) hNa hNc (hs T)).integrable one_le_two
  exact Locally.martingale_of_dominated hN.left hNa fun T ↦ ⟨_, hsm T,
    .of_forall fun ω t ht ↦ norm_le_toReal_supUpTo (hNc ω) ht⟩

/-- **The Itô integral is the vector integral.** Let `B` be a Brownian motion with continuous paths
for a complete filtration, and let `σ` be predictable and square integrable in time on every path,
on every horizon. It need be neither continuous nor locally bounded. Then `σ` is integrable against
`B` in the sense of `IsVectorIntegral`, and there is one integral `Y` which on every horizon is the
Itô integral of `σ`, almost surely at all times of the horizon at once. -/
theorem exists_isVectorIntegral_localItoMod_ae_eq [𝓕.IsComplete P]
    (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ ω, Continuous (B · ω))
    (h : ∀ T, PathwiseSquareIntegrable 𝓕 T σ) :
    ∃ Y, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ Function.uncurry σ) Y ∧
      ∀ T, ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB (h T) t ω = Y t ω := by
  have hσ : StronglyMeasurable[𝓕.predictable] (Function.uncurry σ) := (h 0).predictable
  have hBi := isIntegrator_brownian hB hBc
  have hI := hBi.isIntegralOperator_stochInt
  -- `σ` is integrable: `B - B 0` has the bracket `t`
  obtain ⟨hMa, hMc, hM0, hM, hA⟩ :=
    isLocalBracket_brownian_sub_zero hB hBc (M := fun t ω ↦ B t ω - B 0 ω) rfl
  have hfin : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖Function.uncurry σ (s, ω)‖ₑ ^ 2
      ∂hA.toIsCadlagIncreasing.pathMeasure T ω ≠ ∞ := by
    refine .of_forall fun ω T ↦ ?_
    rw [hA.toIsCadlagIncreasing.pathMeasure_eq_timeMeasureT T fun _ ↦ rfl]
    have h1 := ((h T).integrable_sq ω).hasFiniteIntegral
    simp only [HasFiniteIntegral, enorm_pow] at h1
    exact h1.ne
  obtain ⟨Y, hYM⟩ := (hA.isVectorIntegrable_iff hM hMa hMc hM0 hσ).2 hfin
  have hY : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ Function.uncurry σ) Y :=
    (isVectorIntegral_congr_integrator
      (fun _ ↦ isIntegrator_of_isLocalMartingale hM hMa fun ω ↦ (hMc ω).isCadlag)
      (fun _ ↦ hBi) fun _ ↦ .of_forall fun ω t ↦ by simp).1 hYM
  refine ⟨Y, hY, fun T ↦ ?_⟩
  -- the integrals of the truncations of `σ` converge to `Y`
  let K (n : ℕ) : ℝ≥0 × Ω → ℝ := truncate n (fun _ : Unit ↦ Function.uncurry σ) ()
  have hK (n : ℕ) : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ K n (s, ω) :=
    .of_bounded (predictable_truncate n (fun _ ↦ hσ) ()) fun s ω ↦
      abs_truncate_apply_le n _ () (s, ω)
  have hKI (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, localItoMod hB (hK n) t ω = stochInt 𝓕 P B (K n) t ω :=
    hI.localItoMod_ae_eq (σ := fun s ω ↦ K n (s, ω)) hB hBc
      (isLocallyBounded_truncate n _ ()) (hK n)
  obtain ⟨φ, hφ, hlim⟩ := hY.tendstoEmery.tendstoUcp.exists_subseq_ae_tendsto
  -- up to the `N`th energy stop the integrands are dominated in `L²`
  have key (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, t ≤ energyStop T σ N ω →
      localItoMod hB (h T) t ω = Y t ω := by
    let u : ℝ≥0 → Ω → ℝ := fun s ω ↦ energyTrunc T σ N (s, ω)
    let w (n : ℕ) : ℝ≥0 × Ω → ℝ := truncate n (fun _ : Unit ↦ energyTrunc T σ N) ()
    have hum : StronglyMeasurable[𝓕.predictable] (energyTrunc T σ N) :=
      stronglyMeasurable_energyTrunc (h T) N
    have hu : PathwiseSquareIntegrable 𝓕 T u := by
      refine ⟨hum, fun ω ↦ ?_⟩
      have h1 : (fun s ↦ u s ω ^ 2)
          = (Set.Iic (energyStop T σ N ω)).indicator fun s ↦ σ s ω ^ 2 := by
        funext s
        by_cases hs : s ≤ energyStop T σ N ω <;> simp [u, energyTrunc_apply, hs]
      rw [h1]
      exact ((h T).integrable_sq ω).indicator measurableSet_Iic
    have hw (n : ℕ) : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ w n (s, ω) :=
      .of_bounded (predictable_truncate n (fun _ ↦ hum) ()) fun s ω ↦
        abs_truncate_apply_le n _ () (s, ω)
    obtain ⟨ns, hns, h1⟩ := exists_subseq_tendstoUniformlyOn_localItoMod (κ := Unit)
      (W := fun _ ↦ B) (fun _ ↦ hB) (fun _ ↦ hBc) (σ := fun _ k s ω ↦ w (φ k) (s, ω))
      (σ₀ := fun _ ↦ u) (G := fun s ω ↦ |u s ω|) (fun _ k ↦ hw (φ k)) (fun _ ↦ hu)
      (memLp_energyTrunc (μ := P) (h T) N).abs
      (fun _ k t ω ↦ by
        change ‖Set.indicator {z | ∀ _ : Unit, |energyTrunc T σ N z| ≤ (φ k : ℝ)}
          (energyTrunc T σ N) (t, ω)‖ ≤ ‖energyTrunc T σ N (t, ω)‖
        exact norm_indicator_le_norm_self _ _)
      fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ).eventually_ge_atTop |u t ω|]
          with k hk
        exact (indicator_of_mem (s := {z | ∀ _ : Unit, |energyTrunc T σ N z| ≤ (φ k : ℝ)})
          (a := (t, ω)) (fun _ ↦ hk) (energyTrunc T σ N)).symm
    have h2 (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, t ≤ energyStop T σ N ω →
        localItoMod hB (hK n) t ω = localItoMod hB (hw n) t ω := by
      refine localItoMod_eq_until hB hBc (hK n) (hw n) (isStop_energyStop (h T) N)
        (.of_forall fun ω t _ hle ↦ ?_)
      have he : energyTrunc T σ N (t, ω) = Function.uncurry σ (t, ω) := by
        rw [energyTrunc_apply, ite_eq_left hle]
        rfl
      simp only [K, w, truncate, indicator_apply, mem_ofPred_eq, he]
    have h3 : ∀ᵐ ω ∂P, ∀ t ≤ T, t ≤ energyStop T σ N ω →
        localItoMod hB (h T) t ω = localItoMod hB hu t ω := by
      refine localItoMod_eq_until hB hBc (h T) hu (isStop_energyStop (h T) N)
        (.of_forall fun ω t _ hle ↦ ?_)
      simp only [u, energyTrunc_apply, ite_eq_left hle]
    filter_upwards [h1, h3, hlim, ae_all_iff.2 h2, ae_all_iff.2 hKI] with ω h1 h3 hlim h2 hKI t ht
      hle
    rw [h3 t ht hle]
    refine tendsto_nhds_unique ((h1 ()).tendsto_at ⟨zero_le, ht⟩)
      (((hlim t).comp hns.tendsto_atTop).congr fun m ↦ ?_)
    simp only [Function.comp_apply, sumInt, Finset.univ_unique, Finset.sum_singleton]
    exact (hKI (φ (ns m)) t ht).symm.trans (h2 (φ (ns m)) t ht hle)
  filter_upwards [ae_all_iff.2 key] with ω hω t ht
  obtain ⟨N, hN⟩ := exists_nat_ge (energy T σ T ω)
  exact hω N t ht (le_energyStop_of_lt (h T) N ht
    ((energy_monotone (h T) ω ht).trans_lt (hN.trans_lt (lt_add_one _))))

end MathFinLib
