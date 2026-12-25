/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoDifferential

/-!
# Localisation of Itô differentials

Let `B` be a finite Brownian family with continuous paths. A process has the differential
`dX = a dt + ∑ⱼ σⱼ dBʲ` on `[0, T]` as soon as it has one up to each of the stopping times `τₙ`, if
almost every path has `T ≤ τₙ` for all large `n` and the filtration contains the null sets. The
coefficients found up to `τₙ` and up to `τₘ` agree before both times, because the coefficients of a
differential are unique, so they fit together to one pair of coefficients. No bound that is uniform
in `n` is needed. In the same way differentials on `[0, n]` for all `n` have common coefficients.

## Main results

* `PredictableMemLp.exists_glue`: coefficients that agree up to stopping times fit together.
* `HasItoDifferential.stop`: the differential of a stopped process.
* `HasItoDifferential.exists_of_forall_stop`: from the stopping times to the horizon.
* `HasItoDifferential.exists_forall_horizon`: one pair of coefficients for all horizons.
* `HasItoDifferential.unique_of_forall_ae_eq`: equal values at each time give equal coefficients.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  §3.2

## Tags

Itô process, localisation, stopping time, predictable process, MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto.CommonPredictable MathFinLib.FilteredIto.CommonStopping
  MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}

/-- **Coefficients that agree up to stopping times fit together.** Let `uₙ` have predictable
versions with paths in `Lᵖ(0, T]`, let `uₘ` and `uₙ` agree before `τₘ` and `τₙ`, and let almost
every path have `T ≤ τₙ` for all large `n`. Then one coefficient agrees with each `uₙ` before `τₙ`.
The filtration contains the null sets. -/
theorem PredictableMemLp.exists_glue (h0 : nullsAlg mΩ μ ≤ ℱ 0) {p : ℝ≥0∞}
    {u : ℕ → ℝ≥0 → Ω → ℝ} (hu : ∀ n, PredictableMemLp ℱ μ T p (u n)) {τ : ℕ → Ω → ℝ≥0}
    (hτ : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, T ≤ τ n ω)
    (h : ∀ m n, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, s ≤ τ m ω → s ≤ τ n ω → u m s ω = u n s ω) :
    ∃ v, PredictableMemLp ℱ μ T p v ∧
      ∀ n, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, s ≤ τ n ω → v s ω = u n s ω := by
  choose w hw hwp he using hu
  have hv : IsStronglyPredictable ℱ fun s ω ↦ limUnder atTop fun n ↦ w n s ω :=
    letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    StronglyMeasurable.limUnder (l := atTop) hw
  have key : ∀ᵐ ω ∂μ, ∃ N, T ≤ τ N ω ∧
      ∀ᵐ s ∂timeMeasureT T, (limUnder atTop fun n ↦ w n s ω) = w N s ω := by
    filter_upwards [hτ, ae_all_iff.2 he, ae_all_iff.2 fun m ↦ ae_all_iff.2 (h m)] with ω h1 h2 h3
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine ⟨N, hN N le_rfl, ?_⟩
    filter_upwards [ae_all_iff.2 h2, ae_all_iff.2 fun m ↦ ae_all_iff.2 (h3 m),
      ae_restrict_mem measurableSet_Ioc] with s h4 h5 hs
    refine (tendsto_const_nhds.congr' ?_).limUnder_eq
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [h4 n, h4 N, h5 N n (hs.2.trans (hN N le_rfl)) (hs.2.trans (hN n hn))]
  refine ⟨_, .of_ae h0 hv ?_, fun n ↦ ?_⟩
  · filter_upwards [key] with ω ⟨N, _, h1⟩
    exact (hwp N ω).ae_eq (h1.mono fun _ ↦ Eq.symm)
  · filter_upwards [key, ae_all_iff.2 he, ae_all_iff.2 fun m ↦ h m n] with ω ⟨N, hN, h1⟩ h2 h3
    filter_upwards [h1, h2 N, h3 N, ae_restrict_mem measurableSet_Ioc] with s h4 h5 h6 hs hsn
    rw [h4, h5, h6 (hs.2.trans hN) hsn]

section Differential

variable [IsProbabilityMeasure μ] {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {X a : ℝ≥0 → Ω → ℝ} {σ : J → ℝ≥0 → Ω → ℝ}

namespace HasItoDifferential

/-- **The differential of a stopped process**: `dX^τ = 1_{t ≤ τ} a dt + ∑ⱼ 1_{t ≤ τ} σⱼ dBʲ`. -/
theorem stop (hX : HasItoDifferential hB T X a σ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    HasItoDifferential hB T (fun t ω ↦ X (min t (τ ω)) ω) (fun s ω ↦ stopFactor τ (s, ω) * a s ω)
      fun j s ω ↦ stopFactor τ (s, ω) * σ j s ω := by
  obtain ⟨x, a', σ', hσ', hx, ha', hai, hae, hσe, he⟩ := hX
  have hind (u : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
      stopFactor τ (s, ω) * u s ω = (Iic (τ ω)).indicator (u · ω) s := by
    by_cases hs : s ≤ τ ω <;> simp [stopFactor_apply, hs]
  refine ⟨x, fun s ω ↦ stopFactor τ (s, ω) * a' s ω, _, fun j ↦ (hσ' j).stopFactor_mul hτ, hx,
    (measurable_stopFactor hτ).stronglyMeasurable.mul ha', fun ω ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · simpa only [hind] using (hai ω).indicator measurableSet_Iic
  · filter_upwards [hae] with ω h1
    filter_upwards [h1] with s h2 using by rw [h2]
  · filter_upwards [hσe j] with ω h1
    filter_upwards [h1] with s h2 using by rw [h2]
  · filter_upwards [he, ae_all_iff.2 fun j ↦ localItoMod_stop (hB.filtered j) (hBc j) (hσ' j)
      ((hσ' j).stopFactor_mul hτ) hτ (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)]
      with ω h1 h2 t ht
    rw [h1 _ ((min_le_left _ _).trans ht), Finset.sum_congr rfl fun j _ ↦ h2 j t ht]
    simp only [driftPath, hind]
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]

/-- **Localisation.** Let almost every path have `T ≤ τₙ` for all large `n`. If `X` stopped at each
stopping time `τₙ` has a differential on `[0, T]`, then `X` has one, with coefficients that agree
with those of the stopped process before `τₙ`. The filtration contains the null sets. -/
theorem exists_of_forall_stop (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    {τ : ℕ → Ω → ℝ≥0} (hτ : ∀ n, IsStop ℱ (τ n)) (hτT : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, T ≤ τ n ω)
    {a : ℕ → ℝ≥0 → Ω → ℝ} {σ : ℕ → J → ℝ≥0 → Ω → ℝ}
    (h : ∀ n, HasItoDifferential hB T (fun t ω ↦ X (min t (τ n ω)) ω) (a n) (σ n)) :
    ∃ (b : ℝ≥0 → Ω → ℝ) (θ : J → ℝ≥0 → Ω → ℝ), HasItoDifferential hB T X b θ ∧
      ∀ n, (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, s ≤ τ n ω → b s ω = a n s ω) ∧
        ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, s ≤ τ n ω → θ j s ω = σ n j s ω := by
  -- the stopped processes have the same coefficients before both stopping times
  have hcons (m n : ℕ) := ((h m).stop hBc (hτ n)).unique hBc (((h n).stop hBc (hτ m)).congr
    (ae_of_all _ fun ω t _ ↦ by rw [min_right_comm])
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
  have hagree {u v : ℝ≥0 → Ω → ℝ} {m n : ℕ} (huv : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
      stopFactor (τ n) (s, ω) * u s ω = stopFactor (τ m) (s, ω) * v s ω) :
      ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, s ≤ τ m ω → s ≤ τ n ω → u s ω = v s ω := by
    filter_upwards [huv] with ω h1
    filter_upwards [h1] with s h2 hm hn
    simpa [stopFactor_apply, hm, hn] using h2
  obtain ⟨b, hb, hba⟩ := PredictableMemLp.exists_glue h0 (fun n ↦ (h n).drift) hτT
    fun m n ↦ hagree (hcons m n).1
  choose θ hθ hθσ using fun j ↦ PredictableMemLp.exists_glue h0 (fun n ↦ (h n).noise j) hτT
    fun m n ↦ hagree ((hcons m n).2 j)
  refine ⟨b, θ, ?_, fun n ↦ ⟨hba n, fun j ↦ hθσ j n⟩⟩
  -- the process with these coefficients agrees with `X` up to each stopping time
  choose ψ hψ hψe using fun j ↦ (hθ j).exists_pathwiseSquareIntegrable
  obtain ⟨x, hx, hX0⟩ : ∃ x : Ω → ℝ, Measurable[ℱ 0] x ∧ X 0 =ᵐ[μ] x := by
    obtain ⟨x, a', σ', hσ', hx, -, -, -, -, he⟩ := h 0
    refine ⟨x, hx, ?_⟩
    filter_upwards [he, ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ' j)]
      with ω h1 h2
    simpa [driftPath, h2] using h1 0 zero_le
  let Z (t : ℝ≥0) (ω : Ω) : ℝ := x ω + driftPath b t ω + ∑ j, localItoMod (hB.filtered j) (hψ j) t ω
  have hZ : HasItoDifferential hB T Z b θ := of_eq hx hb hψ hψe (ae_of_all _ fun _ _ _ ↦ rfl)
  have hZ0 : ∀ᵐ ω ∂μ, Z 0 ω = x ω := by
    filter_upwards [ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hψ j)]
      with ω h1
    simp [Z, driftPath, h1]
  have hstop (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ T, X (min t (τ n ω)) ω = Z (min t (τ n ω)) ω := by
    have hfac {u v : ℝ≥0 → Ω → ℝ} (huv : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, s ≤ τ n ω → u s ω = v s ω) :
        ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T,
          stopFactor (τ n) (s, ω) * u s ω = stopFactor (τ n) (s, ω) * v s ω := by
      filter_upwards [huv] with ω h1
      filter_upwards [h1] with s h2
      by_cases hs : s ≤ τ n ω
      · rw [h2 hs]
      · simp [stopFactor_apply, hs]
    have h1 := ((h n).stop hBc (hτ n)).congr (Y := fun t ω ↦ X (min t (τ n ω)) ω)
      (ae_of_all _ fun ω t _ ↦ by rw [min_assoc, min_self])
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
      fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
    have h2 := (hZ.stop hBc (hτ n)).congr (ae_of_all _ fun _ _ _ ↦ rfl) (hfac (hba n))
      fun j ↦ hfac (hθσ j n)
    filter_upwards [h1.ae_forall_sub_eq hBc h2, hX0, hZ0] with ω h3 h4 h5 t ht
    have h6 := h3 t ht
    simp only [min_eq_left (zero_le (a := τ n ω)), h4, h5, sub_self] at h6
    exact sub_eq_zero.1 h6
  refine hZ.congr ?_ (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl
  filter_upwards [hτT, ae_all_iff.2 hstop] with ω h1 h2 t ht
  obtain ⟨n, hn⟩ := h1.exists
  simpa only [min_eq_left (ht.trans hn)] using (h2 n t ht).symm

/-- **One pair of coefficients for all horizons.** A process with a differential on `[0, n]` for
each `n` has predictable coefficients that serve on every `[0, T]`. -/
theorem exists_forall_horizon (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (h : ∀ n : ℕ, ∃ a σ, HasItoDifferential hB n X a σ) :
    ∃ (a : ℝ≥0 → Ω → ℝ) (σ : J → ℝ≥0 → Ω → ℝ), IsStronglyPredictable ℱ a ∧
      (∀ j, IsStronglyPredictable ℱ (σ j)) ∧ ∀ T, HasItoDifferential hB T X a σ := by
  choose a σ h using h
  choose a' ha' hap hae using fun n ↦ (h n).drift
  choose σ' hσ' hσp hσe using fun n j ↦ (h n).noise j
  -- read the coefficients found on `[0, n]` at the times of `(n - 1, n]`
  have hpred {u : ℕ → ℝ≥0 → Ω → ℝ} (hu : ∀ n, IsStronglyPredictable ℱ (u n)) :
      IsStronglyPredictable ℱ fun s ω ↦ u ⌈(s : ℝ)⌉₊ s ω := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hceil : Measurable fun q : ℝ≥0 × Ω ↦ ⌈(q.1 : ℝ)⌉₊ :=
      Nat.measurable_ceil.comp FilteredIto.CommonClock.measurable_time_predictable
    exact (LocalisationInMeasure.measurable_apply_countable (fun n ↦ (hu n).measurable)
      hceil).stronglyMeasurable
  have hglue {T : ℝ≥0} {n : ℕ} (hn : T ≤ n) {u u' : ℕ → ℝ≥0 → Ω → ℝ}
      (hu : ∀ m, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT m, u' m s ω = u m s ω)
      (hc : ∀ m ≤ n, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT m, u n s ω = u m s ω) :
      ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, u n s ω = u' ⌈(s : ℝ)⌉₊ s ω := by
    filter_upwards [ae_all_iff.2 hu, ae_all_iff.2 fun m ↦ eventually_imp_distrib_left.2 (hc m)]
      with ω h1 h2
    have h3 (m : ℕ) : ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 (m : ℝ≥0) → m ≤ n → u n s ω = u' m s ω := by
      by_cases hm : m ≤ n
      · filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 (h1 m),
          (ae_restrict_iff' measurableSet_Ioc).1 (h2 m hm)] with s h4 h5 hs _
        rw [h4 hs, h5 hs]
      · exact ae_of_all _ fun s _ h ↦ absurd h hm
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [ae_all_iff.2 h3] with s h4 hs
    refine h4 _ ⟨hs.1, ?_⟩ (Nat.ceil_le.2 ?_)
    · exact_mod_cast Nat.le_ceil (s : ℝ)
    · exact_mod_cast hs.2.trans hn
  refine ⟨_, _, hpred ha', fun j ↦ hpred fun n ↦ hσ' n j, fun T ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge T
  have hc (m : ℕ) (hm : m ≤ n) :=
    ((h n).mono_horizon hBc (Nat.cast_le.2 hm)).unique hBc (h m)
  exact ((h n).mono_horizon hBc hn).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (hglue hn hae fun m hm ↦ (hc m hm).1)
    fun j ↦ hglue hn (fun m ↦ hσe m j) fun m hm ↦ (hc m hm).2 j

/-- **Processes with the same values have the same coefficients.** If `X` and `Y` have
differentials on `[0, T]` and `X_t = Y_t` almost surely for each `t ≤ T`, then the coefficients
agree at almost every time on almost every path. -/
theorem unique_of_forall_ae_eq (hX : HasItoDifferential hB T X a σ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {Y b : ℝ≥0 → Ω → ℝ} {τ : J → ℝ≥0 → Ω → ℝ}
    (hY : HasItoDifferential hB T Y b τ) (h : ∀ t ≤ T, X t =ᵐ[μ] Y t) :
    (∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, a s ω = b s ω) ∧
      ∀ j, ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, σ j s ω = τ j s ω := by
  have h1 := LocalisationInMeasure.ae_forall_eq_of_continuousOn (hX.ae_continuousOn hBc)
    (hY.ae_continuousOn hBc) fun t ht ↦ h t ht.2
  exact hX.unique hBc (hY.congr (h1.mono fun ω h2 t ht ↦ (h2 t ⟨zero_le, ht⟩).symm)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)

end HasItoDifferential

end Differential

end MathFinLib
