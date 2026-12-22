/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Girsanov.NovikovIto
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovHorizon

/-!
# Girsanov's theorem under Novikov's condition

For a predictable `θ` with `E exp(½∫₀ᵀθ² ds) < ∞`, the drift-corrected process
`B^θ_u = B_u + ∫₀ᵘθ ds` is a Brownian motion on `[0, T]` under `Q = Z_T·μ`, where
`Z_T = exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds)`. The integrand is not bounded.

The proof passes to the limit in the bounded theorem
(`isExpQMartingale_BthetaPredictable`, applied to the clips `θₙ = clip n θ`), with no uniform
moment bound on the densities:

* `NovikovIto` gives `E Z_T = 1`, and a subsequence along which the densities `Zⁿ_T` of the clips
  converge almost surely to `Z_T` (`exists_subseq_ae_tendsto_clip`); Scheffé's lemma turns that
  into `L¹` convergence (`tendsto_integral_abs_sub_of_ae_tendsto`).
* The drifts `∫₀ᵘθₙ ds` converge almost surely to `∫₀ᵘθ ds`, since the slices of `θ` are almost
  surely integrable.
* Each bounded theorem says `∫_A g(Y^n_t − Y^n_s) dQₙ = Qₙ(A)·∫ g dN(0,t−s)` for `A ∈ 𝓕_s` and
  `g` bounded continuous (`IsExpQMartingale.setIntegral_comp_increment`). Bounded integrands against
  `L¹`-convergent densities pass to the limit (`tendsto_setIntegral_mul_of_ae_tendsto`).
* The limit identity is the exponential-martingale data of `B^θ` under `Q`
  (`isExpQMartingale_of_setIntegral_comp_increment`), so that the whole characterisation of the
  library applies: `IsBrownianOn`, independence of the increments from the past.
* Past `T` the drift is frozen and `Z_T` is known at `T`, so the data extend to every horizon and
  `B^θ` is a Brownian motion for the filtration on all of `ℝ≥0`. The bounded theorems of
  `GirsanovFiltered` are instances.

## Main results

* `MathFinLib.isExpQMartingale_of_novikov`: `IsExpQMartingale Q 𝓕 B^θ T` for the class `φ` of `θ` in
  `L²(trimMeasureT T)`, with the drift `driftContinuousMod T φ` of the bounded theorems.
* `MathFinLib.girsanov_of_novikov`: for a predictable `θ` with almost surely integrable slices
  `θ_·(ω)²` and `E exp(½∫₀ᵀθ² ds) < ∞`, the measure `Q` is a probability measure and `B^θ` is
  Brownian on `[0,T]` under it (`IsBrownianOn`) with every increment independent of the past.
* `MathFinLib.isFilteredPreBrownian_of_novikov`: `B^θ` is an `𝓕`-pre-Brownian motion under `Q`;
  `MathFinLib.isBrownianReal_of_novikov`: with continuous paths when `B` has them.

## What is not here

The predictable `θ` is for the natural filtration of `B`, which is Saporito's setting; the
condition is Novikov's at the horizon `T`, and the measure `Q = Z_T·μ` depends on `T`. The process
`t ↦ Z_t` is not shown to be a martingale.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Corollary 3.5.13
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], §VIII.1
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Theorem 9.1.8

## Tags

Girsanov theorem, Novikov condition, Doléans exponential, exponential martingale, Scheffé lemma,
Brownian motion with drift, MSC 60H05, MSC 60G44, MSC 60J65
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open scoped NNReal ENNReal
open ItoIntegralL2 ItoIntegralCLM ItoIsometryAdapted ItoIntegralBrownian
  ItoIntegralRiemannBridge SimpleDoleansMoments ItoIntegralProcessContinuousModification
  ItoIntegralLocalised

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-! ### Slices and drifts -/

/-- **A class agrees with its representative on almost every `ω`-slice.** If
`φ ∈ L²(trimMeasureT T)` is almost everywhere `f` for the trimmed product measure, then for
`μ`-almost every `ω` the path `s ↦ φ(s, ω)` is `s ↦ f s ω` for `timeMeasureT T`-almost every
`s`. -/
lemma ae_ae_slice_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) {f : ℝ≥0 → Ω → ℝ}
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry f) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasureT T), φ (s, ω) = f s ω :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)).quasiMeasurePreserving.ae
      (ae_eq_of_ae_eq_trim hφ))

/-- **The drift of a class is the integral of any representative.** For `u ≤ T` and a class
`g ∈ L²(trimMeasureT T)` that is `f` almost everywhere, `driftContinuousMod T g u` is almost surely
`∫₀ᵘ f(s, ω) ds`. -/
lemma driftContinuousMod_ae_eq_integral (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : ℝ≥0 → Ω → ℝ} (g : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hg : g =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry f) {u : ℝ≥0}
    (hu : u ≤ T) :
    ∀ᵐ ω ∂μ, driftContinuousMod T hBmeas g u ω
      = ∫ s in Set.Ioc (0 : ℝ≥0) u, f s ω ∂timeMeasure := by
  filter_upwards [driftContinuousMod_eq_setIntegral T hBmeas g hu,
    ae_ae_slice_eq T hBmeas g hg] with ω h1 h2
  rw [h1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hu) h2)

omit mΩ in
/-- **The drifts of the clips converge.** If the slice `s ↦ θ s ω` is measurable with `θ²`
integrable on `(0, T]`, then `∫₀ᵘ clip N θ ds → ∫₀ᵘ θ ds` for `u ≤ T`: dominated convergence, with
`|clip N θ| ≤ |θ| ≤ 1 + θ²`. -/
lemma tendsto_setIntegral_clip {θ : ℝ≥0 → Ω → ℝ} {T u : ℝ≥0} (hu : u ≤ T) {ω : Ω}
    (hmeas : Measurable fun s ↦ θ s ω)
    (hω : Integrable (fun s ↦ θ s ω ^ 2) (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T))) :
    Tendsto (fun N : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ≥0) u, clip N θ s ω ∂timeMeasure) atTop
      (𝓝 (∫ s in Set.Ioc (0 : ℝ≥0) u, θ s ω ∂timeMeasure)) := by
  have hfin : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) u)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun s ↦ θ s ω ^ 2) (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) u)) :=
    hω.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hu) le_rfl)
  refine tendsto_integral_of_dominated_convergence (fun s ↦ 1 + θ s ω ^ 2)
    (fun N ↦ ((continuous_clampM (N : ℝ)).measurable.comp hmeas).aestronglyMeasurable)
    ((integrable_const 1).add hint) (fun N ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
  · rw [Real.norm_eq_abs]
    refine (abs_clampM_le_abs (Nat.cast_nonneg N) (θ s ω)).trans ?_
    nlinarith [sq_nonneg (|θ s ω| - 1), sq_abs (θ s ω)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|θ s ω|⌉₊] with N hN
    have hle : |θ s ω| ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.2 hN)
    rw [clip_eq_self hle]

/-! ### The bounded theorem on the clips -/

/-- **The bounded Girsanov density is integrable with unit mean, and `Q` is a probability measure.**
The three facts of the bounded theorem that the limit uses, bundled. -/
lemma girsanov_bounded_density (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (T : ℝ≥0) {ψ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) ψ) {C : ℝ}
    (hbdd : ∀ t ω, |ψ t ω| ≤ C) :
    Integrable (ZTpred hB T hBmeas hpred hbdd) μ ∧ ∫ ω, ZTpred hB T hBmeas hpred hbdd ω ∂μ = 1 ∧
      IsProbabilityMeasure (μ.withDensity fun ω ↦
        ENNReal.ofReal (ZTpred hB T hBmeas hpred hbdd ω)) := by
  obtain ⟨V, hV⟩ := exists_approxSeq (μ := μ) hBmeas T hpred hbdd
  exact ⟨(memLp_ZTpred_one hB hBmeas T hpred hbdd V hV).integrable le_rfl,
    integral_ZTpred_eq_one hB hBmeas T hpred hbdd V hV,
    isProbabilityMeasure_predGirsanov hB hBmeas T hpred hbdd V hV⟩

/-- **The bounded density of a clip is the Doléans exponential of the clip**
(`ZTpred_ae_eq_contDoleansExp_itoIntPred`). -/
lemma ZTpred_ae_eq_clip (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0)
    {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) θ) (N : ℕ) :
    ZTpred hB T hBmeas (clip_isStronglyPredictable hBmeas hpred N) (abs_clip_le N θ)
      =ᵐ[μ] contDoleansExp (⇑(itoIntegralCLM hB T hBmeas (processToLpPredictable (μ := μ) T hBmeas
        (clip_isStronglyPredictable hBmeas hpred N) (abs_clip_le N θ)))) (clip N θ) T :=
  ZTpred_ae_eq_contDoleansExp_itoIntPred hB T hBmeas _ _

/-! ### The change of measure -/

/-- The Doléans density of the Itô integral of a class `φ` and a predictable `θ` is measurable. -/
lemma measurable_contDoleansExp (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    Measurable (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T) :=
  Real.measurable_exp.comp (((Lp.stronglyMeasurable _).measurable.neg).sub
    ((measurable_integral_sq (stronglyMeasurable_uncurry_of_predictable hBmeas hpred) T).const_mul
      (2⁻¹ : ℝ)))

/-- **The Novikov density is positive, measurable, of unit mean.** The Doléans density
`Z_T = exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds)` of a predictable `θ` with class `φ` under Novikov's condition
defines a probability measure `Z_T·μ`. -/
theorem isProbabilityMeasure_withDensity_of_novikov (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    IsProbabilityMeasure (μ.withDensity fun ω ↦
      ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) := by
  have hone := integral_contDoleansExp_eq_one_of_novikov hB hBmeas T hpred φ hφ hNov
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hone)
      (ae_of_all _ fun ω ↦ (contDoleansExp_pos _ _ _ ω).le), hone, ENNReal.ofReal_one]

omit [IsProbabilityMeasure μ] in
/-- **The `Q`-measure of a set is the `μ`-integral of the density over it.** -/
lemma measureReal_withDensity_ofReal {Z : Ω → ℝ} (hZ : AEStronglyMeasurable Z μ)
    (hZ0 : ∀ ω, 0 ≤ Z ω) {A : Set Ω} (hA : MeasurableSet A) :
    (μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)).real A = ∫ ω in A, Z ω ∂μ := by
  have h := setIntegral_withDensity_ofReal hZ hZ0 (fun _ ↦ (1 : ℝ)) hA
  simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one] using h

/-- **The densities of the clips converge to the Novikov density.** Along a subsequence the
quadratic variations of `clip n θ` and the bounded densities converge almost surely, the latter to
`Z_T = exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds)`. -/
lemma exists_subseq_ae_tendsto_ZTpred_clip (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ZTpred hB T hBmeas
      (clip_isStronglyPredictable hBmeas hpred (ns k)) (abs_clip_le (ns k) θ) ω) atTop
      (𝓝 (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) := by
  obtain ⟨ns, hns, hW, hAlim⟩ := exists_subseq_ae_tendsto_clip hB hBmeas T hpred φ hφ
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hW, hAlim,
    ae_all_iff.2 fun k ↦ ZTpred_ae_eq_clip hB hBmeas T hpred (ns k)] with ω h1 h2 h3
  exact ((Real.continuous_exp.tendsto _).comp (h1.neg.sub (h2.const_mul 2⁻¹))).congr
    fun k ↦ (h3 k).symm

/-- **The Novikov density is known at `T`**: it is a.e. `𝓕_T`-measurable, as the a.e. limit of the
bounded densities of the clips. -/
theorem aestronglyMeasurable_contDoleansExp (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ) :
    AEStronglyMeasurable[natFiltration hBmeas T]
      (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T) μ := by
  obtain ⟨ns, -, hlim⟩ := exists_subseq_ae_tendsto_ZTpred_clip hB hBmeas T hpred φ hφ
  have hk (k : ℕ) := aestronglyMeasurable_ZTpred hB hBmeas
    (clip_isStronglyPredictable hBmeas hpred (ns k)) (abs_clip_le (ns k) θ) T
  have hmeas : StronglyMeasurable[natFiltration hBmeas T]
      (fun ω ↦ limUnder atTop (fun k ↦ (hk k).mk _ ω)) := by
    let _ : MeasurableSpace Ω := natFiltration hBmeas T
    exact StronglyMeasurable.limUnder fun k ↦ (hk k).stronglyMeasurable_mk
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [hlim, ae_all_iff.2 fun k ↦ (hk k).ae_eq_mk] with ω h1 h2
  exact ((h1.congr h2).limUnder_eq).symm

/-- **Girsanov's theorem under Novikov's condition, as exponential-martingale data.** Let `θ` be
predictable for the natural filtration of a Brownian motion `B`, let `φ ∈ L²(trimMeasureT T)` be
its class, and suppose `E exp(½∫₀ᵀθ² ds) < ∞`. Under `Q = μ.withDensity(Z_T)` with
`Z_T = exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds)`, the drift-corrected process `B^θ_u = B_u + ∫₀ᵘθ ds` (in Lean
its `𝓕`-adapted modification `B_u + driftContinuousMod T φ u`, equal to it almost surely at each
`u ≤ T`) is `𝓕`-adapted, starts at `0`, and every `exp(a·B^θ_t − ½a²t)` is a `Q`-martingale on
`[0,T]`.

The identity is the limit of the bounded one for the clips `clip n θ`: for `A ∈ 𝓕_s` and bounded
continuous `g`, `∫_A g(Yⁿ_t − Yⁿ_s) Zⁿ dμ = (∫_A Zⁿ dμ)·∫ g dN(0,t−s)`, where `Yⁿ → Y` almost
surely and `Zⁿ → Z` almost surely and in `L¹` along a subsequence. -/
theorem isExpQMartingale_of_novikov (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    IsExpQMartingale (μ.withDensity fun ω ↦
        ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω))
      (natFiltration hBmeas) (fun u ω ↦ B u ω + driftContinuousMod T hBmeas φ u ω) T := by
  have hQ := isProbabilityMeasure_withDensity_of_novikov hB hBmeas T hpred φ hφ hNov
  have hFB : IsFilteredPreBrownian B (natFiltration hBmeas) μ := hB.isFilteredPreBrownian hBmeas
  have hSMθ := stronglyMeasurable_uncurry_of_predictable hBmeas hpred
  have hZmeas := measurable_contDoleansExp hB hBmeas T hpred φ
  have hZ0 : ∀ ω, 0 ≤ contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω :=
    fun ω ↦ (contDoleansExp_pos _ _ _ ω).le
  have hZone := integral_contDoleansExp_eq_one_of_novikov hB hBmeas T hpred φ hφ hNov
  have hZint := integrable_of_integral_eq_one hZone
  have hp : ∀ N : ℕ, IsStronglyPredictable (natFiltration hBmeas) (clip N θ) :=
    fun N ↦ clip_isStronglyPredictable hBmeas hpred N
  obtain ⟨ns, hns, hZlim⟩ := exists_subseq_ae_tendsto_ZTpred_clip hB hBmeas T hpred φ hφ
  have hbd := fun N : ℕ ↦ girsanov_bounded_density hB hBmeas T (hp N) (abs_clip_le N θ)
  have hY (N : ℕ) : IsExpQMartingale (μ.withDensity fun ω ↦
        ENNReal.ofReal (ZTpred hB T hBmeas (hp N) (abs_clip_le N θ) ω))
      (natFiltration hBmeas) (BthetaPred (μ := μ) T hBmeas (hp N) (abs_clip_le N θ)) T := by
    obtain ⟨V, hV⟩ := exists_approxSeq (μ := μ) hBmeas T (hp N) (abs_clip_le N θ)
    exact isExpQMartingale_BthetaPredictable hB hBmeas (hp N) (abs_clip_le N θ) T V hV
  have hYmeas : ∀ u, Measurable fun ω ↦ B u ω + driftContinuousMod T hBmeas φ u ω := fun u ↦
    ((hFB.stronglyAdapted u).add (driftContinuousMod_stronglyAdapted T hBmeas φ u)).mono
      ((natFiltration hBmeas).le u) |>.measurable
  -- the drift-corrected processes of the clips converge to `B^θ` almost surely along `ns`
  have hYlim : ∀ u, u ≤ T → ∀ᵐ ω ∂μ, Tendsto (fun k ↦ BthetaPred (μ := μ) T hBmeas (hp (ns k))
      (abs_clip_le (ns k) θ) u ω) atTop (𝓝 (B u ω + driftContinuousMod T hBmeas φ u ω)) := by
    intro u hu
    filter_upwards [ae_integrable_sq_slice hBmeas T φ hφ,
      driftContinuousMod_ae_eq_integral T hBmeas φ hφ hu,
      ae_all_iff.2 fun k ↦ driftContinuousMod_ae_eq_integral T hBmeas
        (processToLpPredictable (μ := μ) T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ))
        (processToLpPredictable_coeFn (μ := μ) T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ))
        hu] with ω h1 h2 h3
    have hmeas : Measurable fun s ↦ θ s ω :=
      hSMθ.measurable.comp (measurable_prodMk_right (y := ω))
    have h4 := (tendsto_const_nhds (x := B u ω)).add
      ((tendsto_setIntegral_clip hu hmeas h1).comp hns.tendsto_atTop)
    simp only [BthetaPred, h2, h3]
    exact h4
  refine isExpQMartingale_of_setIntegral_comp_increment (fun u ↦
    (hFB.stronglyAdapted u).add (driftContinuousMod_stronglyAdapted T hBmeas φ u)) ?_ ?_
  · have hd0 : ∀ᵐ ω ∂μ, driftContinuousMod T hBmeas φ 0 ω = 0 := by
      filter_upwards [driftContinuousMod_eq_setIntegral T hBmeas φ (zero_le : (0 : ℝ≥0) ≤ T)]
        with ω hω
      rw [hω]
      simp
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (X0_ae_eq_zero (X := B) (𝓕 := natFiltration hBmeas) (P := μ)),
      (withDensity_absolutelyContinuous _ _).ae_le hd0] with ω h1 h2
    simp only [Pi.zero_apply, h1, h2, add_zero]
  · intro s t hst htT A hA g
    have hAm : MeasurableSet A := (natFiltration hBmeas).le s A hA
    -- the bounded identity for the `k`-th clip, read under `μ`
    have hstep : ∀ k, ∫ ω in A, g (BthetaPred (μ := μ) T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ)
          t ω - BthetaPred (μ := μ) T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ) s ω)
          * ZTpred hB T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ) ω ∂μ
        = (∫ ω in A, ZTpred hB T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ) ω ∂μ)
          * ∫ x, g x ∂gaussianReal 0 (t - s) := by
      intro k
      have := (hbd (ns k)).2.2
      have hZk : AEStronglyMeasurable
          (ZTpred hB T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ)) μ :=
        (hbd (ns k)).1.1
      have hZk0 : ∀ ω, 0 ≤ ZTpred hB T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ) ω :=
        fun ω ↦ (contDoleansExp_pos _ _ _ ω).le
      have h := (hY (ns k)).setIntegral_comp_increment hst htT hA g
      rwa [setIntegral_withDensity_ofReal hZk hZk0 _ hAm,
        measureReal_withDensity_ofReal hZk hZk0 hAm] at h
    have hG := tendsto_setIntegral_mul_of_ae_tendsto (P := μ) (A := A)
      (Zn := fun k ↦ ZTpred hB T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ))
      (Z := contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T)
      (G := fun k ω ↦ g (BthetaPred (μ := μ) T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ) t ω
        - BthetaPred (μ := μ) T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ) s ω))
      (G' := fun ω ↦ g ((B t ω + driftContinuousMod T hBmeas φ t ω)
        - (B s ω + driftContinuousMod T hBmeas φ s ω))) (norm_nonneg g)
      (fun k ↦ (hbd (ns k)).1) hZint (fun k ω ↦ (contDoleansExp_pos _ _ _ ω).le) hZ0
      (fun k ↦ (hbd (ns k)).2.1.trans hZone.symm) hZlim
      (fun k ↦ (g.continuous.measurable.comp
        (((hY (ns k)).measurable t).sub ((hY (ns k)).measurable s))).aestronglyMeasurable)
      (g.continuous.measurable.comp ((hYmeas t).sub (hYmeas s))).aestronglyMeasurable
      (fun k ω ↦ by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm _)
      (by
        filter_upwards [hYlim t htT, hYlim s (hst.trans htT)] with ω h1 h2
        exact (g.continuous.tendsto _).comp (h1.sub h2))
    have hone := tendsto_setIntegral_mul_of_ae_tendsto (P := μ) (A := A)
      (Zn := fun k ↦ ZTpred hB T hBmeas (hp (ns k)) (abs_clip_le (ns k) θ))
      (Z := contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T)
      (G := fun _ _ ↦ (1 : ℝ)) (G' := fun _ ↦ (1 : ℝ)) (C := 1) zero_le_one
      (fun k ↦ (hbd (ns k)).1) hZint (fun k ω ↦ (contDoleansExp_pos _ _ _ ω).le) hZ0
      (fun k ↦ (hbd (ns k)).2.1.trans hZone.symm) hZlim
      (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const (fun _ _ ↦ by simp)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)
    simp only [one_mul] at hone
    have key := tendsto_nhds_unique hG
      ((hone.mul_const (∫ x, g x ∂gaussianReal 0 (t - s))).congr fun k ↦ (hstep k).symm)
    exact ((setIntegral_withDensity_ofReal hZmeas.aestronglyMeasurable hZ0
      (fun ω ↦ g ((B t ω + driftContinuousMod T hBmeas φ t ω)
        - (B s ω + driftContinuousMod T hBmeas φ s ω))) hAm).trans key).trans
      (by rw [measureReal_withDensity_ofReal hZmeas.aestronglyMeasurable hZ0 hAm])

/-- **Girsanov's theorem under Novikov's condition.** Let `θ` be a predictable integrand for the
natural filtration `𝓕` of a Brownian motion `B`, with almost surely integrable slices `θ_·(ω)²` on
`(0,T]` and `E exp(½∫₀ᵀθ² ds) < ∞`. Then `θ` has a class `φ ∈ L²(trimMeasureT T)`, the measure
`Q = μ.withDensity(Z_T)` with `Z_T = exp(−∫₀ᵀθ dB − ½∫₀ᵀθ² ds)` is a probability measure, and the
drift-corrected process `B^θ_u = B_u + ∫₀ᵘθ ds` (the adapted modification
`B_u + driftContinuousMod T φ u`) is Brownian on `[0,T]` under `Q`: it starts at `0`, has
`N(0, t−s)` increments, independent increments in Mathlib's sense, and each increment is
independent of `𝓕_s` under `Q`. `θ` is not bounded. -/
theorem girsanov_of_novikov (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (hslice : ∀ᵐ ω ∂μ,
      Integrable (fun s ↦ θ s ω ^ 2) (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)))
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ ∧
      IsProbabilityMeasure (μ.withDensity fun ω ↦
          ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) ∧
        IsBrownianOn (μ.withDensity fun ω ↦
            ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) T
          (fun u ω ↦ B u ω + driftContinuousMod T hBmeas φ u ω) ∧
        ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T →
          Indep (MeasurableSpace.comap
            (fun ω ↦ (B t ω + driftContinuousMod T hBmeas φ t ω)
              - (B s ω + driftContinuousMod T hBmeas φ s ω)) inferInstance)
            (natFiltration hBmeas s)
            (μ.withDensity fun ω ↦
              ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) := by
  have hL := memLp_trim_of_novikov hBmeas T hpred hslice hNov
  have hφ := hL.coeFn_toLp
  have hQ := isProbabilityMeasure_withDensity_of_novikov hB hBmeas T hpred _ hφ hNov
  have h := isExpQMartingale_of_novikov hB hBmeas T hpred _ hφ hNov
  exact ⟨hL.toLp _, hφ, hQ, isBrownianOn_of_expMartingale h,
    fun _ _ hst htT ↦ indep_increment_of_expMartingale h hst htT⟩

/-! ### Brownian motion for the filtration -/

/-- **The exponential-martingale data at every horizon.** On `[0, T]` it is
`isExpQMartingale_of_novikov`; past `T` the drift is frozen and the density is known at `T`
(`setIntegral_expDrift_tail`), and a pair `s < T < t` goes through `T`. -/
theorem isExpQMartingale_of_novikov_all (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) (T' : ℝ≥0) :
    IsExpQMartingale (μ.withDensity fun ω ↦
        ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω))
      (natFiltration hBmeas) (fun u ω ↦ B u ω + driftContinuousMod T hBmeas φ u ω) T' := by
  have hT := isExpQMartingale_of_novikov hB hBmeas T hpred φ hφ hNov
  have htail (a : ℝ) {s t : ℝ≥0} (hTs : T ≤ s) (hst : s ≤ t) {A : Set Ω}
      (hA : MeasurableSet[natFiltration hBmeas s] A) :=
    setIntegral_expDrift_tail hB hBmeas T φ
      (aestronglyMeasurable_contDoleansExp hB hBmeas T hpred φ hφ)
      (fun ω ↦ (contDoleansExp_pos _ _ _ ω).le) a hTs hst hA
  refine ⟨hT.adapted, hT.zero_start, fun a s t hst _ A hA ↦ ?_⟩
  rcases le_or_gt T s with hsT | hsT
  · exact htail a hsT hst hA
  rcases le_or_gt t T with htT | htT
  · exact hT.martingale a hst htT hA
  · exact (htail a le_rfl htT.le ((natFiltration hBmeas).mono hsT.le A hA)).trans
      (hT.martingale a hsT.le le_rfl hA)

/-- **Girsanov's theorem for the filtration, under Novikov's condition.** For a predictable `θ` of
class `φ` with `E exp(½∫₀ᵀθ² ds) < ∞`, the drift-corrected process
`B^θ_u = B_u + driftContinuousMod T φ u` is an `𝓕`-pre-Brownian motion under `Q = Z_T·μ`, for the
natural filtration `𝓕` of `B`: adapted, started at `0`, with `N(0, t−s)` increments, each
independent of `𝓕_s`, on all of `ℝ≥0` (past `T` it continues as `B` plus the frozen drift). -/
theorem isFilteredPreBrownian_of_novikov (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    IsFilteredPreBrownian (fun u ω ↦ B u ω + driftContinuousMod T hBmeas φ u ω)
      (natFiltration hBmeas) (μ.withDensity fun ω ↦
        ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) := by
  have := isProbabilityMeasure_withDensity_of_novikov hB hBmeas T hpred φ hφ hNov
  exact isFilteredPreBrownian_of_expMartingale
    (isExpQMartingale_of_novikov_all hB hBmeas T hpred φ hφ hNov)

/-- **Continuous paths under Novikov's condition.** If `B` has almost surely continuous paths, the
drift-corrected process is a Brownian motion (`IsBrownianReal`) under `Q = Z_T·μ`. -/
theorem isBrownianReal_of_novikov (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ B t ω) (T : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable (natFiltration hBmeas) θ)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : φ =ᵐ[trimMeasureT (μ := μ) T (natFiltration hBmeas)] Function.uncurry θ)
    (hNov : ∫⁻ ω, ENNReal.ofReal (Real.exp (2⁻¹ *
      ∫ s in Set.Ioc (0 : ℝ≥0) T, θ s ω ^ 2 ∂timeMeasure)) ∂μ ≠ ⊤) :
    IsBrownianReal (fun u ω ↦ B u ω + driftContinuousMod T hBmeas φ u ω)
      (μ.withDensity fun ω ↦
        ENNReal.ofReal (contDoleansExp (⇑(itoIntegralCLM hB T hBmeas φ)) θ T ω)) := by
  have := isProbabilityMeasure_withDensity_of_novikov hB hBmeas T hpred φ hφ hNov
  have hae : ∀ᵐ ω ∂μ, Continuous fun t ↦ B t ω + driftContinuousMod T hBmeas φ t ω := by
    filter_upwards [hcont, ae_continuous_driftContinuousMod T hBmeas φ] with ω h1 h2
    exact h1.add h2
  exact isBrownianReal_of_expMartingale
    (isExpQMartingale_of_novikov_all hB hBmeas T hpred φ hφ hNov)
    ((withDensity_absolutelyContinuous _ _).ae_le hae)

end MathFinLib
