/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.GeneralGains
public import MathFinLib.Probability.Analysis.MaximalInProbability
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralClosed
public import MathFinLib.Probability.Martingales.Semimartingale.WealthProcesses

/-!
# Superhedgeable claims are Fatou closed without free lunches

Let the prices `S i` of finitely many assets be integrators, possibly with jumps and not locally
bounded. If there is no free lunch with vanishing risk, then the claims superhedged by the final
gains of admissible strategies are **Fatou closed**: if the claims `u n ≥ -1` tend almost surely to
`f` and each of them is superhedgeable, then so is `f`. This is the main step of the proof of the
fundamental theorem of asset pricing by Delbaen and Schachermayer.

**The proof.**
* The **wealth processes** `1 + ∫ H dS ≥ 0` form a convex and fork-convex set: at a time `s` the
  wealth can be divided, in proportions known at `s`, between two other strategies.
* Without a free lunch with vanishing risk their final values are bounded in probability. So above
  the limit of superhedgeable claims there is a limit `ξ` of final wealths which is asymptotically
  maximal (`exists_isAsymptoticallyMaximal`).
* Wealth processes whose final values tend to `ξ` converge in the semimartingale topology
  (`IsWealthProcessSet.exists_tendstoEmery`). Vector integrals are closed for that topology, so the
  limit is again a wealth process, and its final value is `ξ`.

Neither canonical decompositions of semimartingales nor changes of measure are used.

## Main definitions

* `admissibleWealth`: the wealth processes of admissible strategies with the initial capital `1`.

## Main results

* `isWealthProcessSet_admissibleWealth`: the wealth processes of admissible strategies are convex
  and fork convex.
* `exists_mem_admissibleWealth_of_tendsto`: an asymptotically maximal limit of final wealths is a
  final wealth.
* `isFatouClosed_admissibleGains`: without a free lunch with vanishing risk the superhedgeable
  claims are Fatou closed.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Theorem 4.2
* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], Section 4
* [C. Cuchiero and J. Teichmann, *A convergence result for the Emery topology and a variant of the
  proof of the fundamental theorem of asset pricing*][CuchieroTeichmann2015], Sections 3 and 4

## Tags

Fatou closed, superhedging, admissible strategy, fork convexity, semimartingale topology,
no free lunch with vanishing risk, fundamental theorem of asset pricing, JEL G13, MSC 60H05,
MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {S : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {X Y : ℝ≥0 → Ω → ℝ}
  {T s : ℝ≥0} {η : Ω → ℝ}

/-! ### Wealth processes -/

/-- The **wealth processes** `1 + ∫ H dS` of the strategies which start with the capital `1` and
keep a nonnegative wealth on `[0, T]`. As for `admissibleGains`, the set is empty if some `S i` is
not an integrator. -/
def admissibleWealth (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    Set (ℝ≥0 → Ω → ℝ) :=
  {X | IsAdmissibleIntegral 𝓕 P S T 1 (X - 1)}

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

omit [IsFiniteMeasure P] [𝓕.IsComplete P] in
private lemma stronglyMeasurable_of_mem_admissibleWealth (hX : X ∈ admissibleWealth 𝓕 P S T)
    (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (X t) := by
  obtain ⟨H, hH⟩ := hX.exists_integrand
  have h := (hH.adapted t).add (stronglyMeasurable_const (b := (1 : ℝ)))
  rwa [show (X - 1) t + (fun _ ↦ (1 : ℝ)) = X t by funext ω; simp] at h

/-- **The wealth processes of admissible strategies are convex and fork convex**, for prices which
are integrators for a finite measure and a complete filtration. -/
theorem isWealthProcessSet_admissibleWealth (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    IsWealthProcessSet 𝓕 P T (admissibleWealth 𝓕 P S T) where
  adapted X hX := stronglyMeasurable_of_mem_admissibleWealth hX
  cadlag X hX ω := by
    obtain ⟨H, hH⟩ := hX.exists_integrand
    have h := (hH.cadlag ω).add (IsCadlag.const (c := (1 : ℝ)))
    rwa [show ((X - 1) · ω) + (fun _ ↦ (1 : ℝ)) = (X · ω) by funext t; simp] at h
  nonneg X hX := by
    filter_upwards [hX.le] with ω hω t ht
    simpa using hω t ht
  zero X hX := by
    obtain ⟨H, hH⟩ := hX.exists_integrand
    filter_upwards [hH.zero_ae_eq] with ω hω
    simpa [sub_eq_zero] using hω
  one_mem := by
    have h := (isAdmissibleIntegral_zero hS T).mono zero_le_one
    rwa [← sub_self (1 : ℝ≥0 → Ω → ℝ)] at h
  convex X hX Y hY a b ha hb hab := by
    have h := (hX.smul ha).add (hY.smul hb)
    rw [mul_one, mul_one, hab] at h
    have e : a • (X - 1) + b • (Y - 1) = a • X + b • Y - 1 := by
      funext t ω
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      linear_combination -hab
    rwa [e] at h
  fork X hX Y hY Z hZ hY0 hZ0 s hs θ hθ hθ1 := by
    obtain ⟨H, hH⟩ := hX.exists_integrand
    obtain ⟨G, hG⟩ := hY.exists_integrand
    obtain ⟨K, hK⟩ := hZ.exists_integrand
    have hXs := stronglyMeasurable_of_mem_admissibleWealth hX s
    have hYs := stronglyMeasurable_of_mem_admissibleWealth hY s
    have hZs := stronglyMeasurable_of_mem_admissibleWealth hZ s
    obtain ⟨H₁, U, hU, hUe⟩ := hH.exists_mul_after (s := s)
      (stronglyMeasurable_const (b := (-1 : ℝ)))
    obtain ⟨G₁, V, hV, hVe⟩ := hG.exists_mul_after
      ((hXs.mul hθ).measurable.div hYs.measurable).stronglyMeasurable
    obtain ⟨K₁, W, hW, hWe⟩ := hK.exists_mul_after
      ((hXs.mul (stronglyMeasurable_const.sub hθ)).measurable.div hZs.measurable).stronglyMeasurable
      (η := fun ω ↦ X s ω * (1 - θ ω) / Z s ω)
    have hsum := ((hH.add_smul hU 1).add_smul hV 1).add_smul hW 1
    simp only [one_smul] at hsum
    set R : ℝ≥0 → Ω → ℝ := X - 1 + U + V + W with hR
    have e : ∀ᵐ ω ∂P, ∀ t ≤ T, (R + 1) t ω = if t ≤ s then X t ω else
        X s ω * (θ ω * (Y t ω / Y s ω) + (1 - θ ω) * (Z t ω / Z s ω)) := by
      filter_upwards [hUe, hVe, hWe, hY0, hZ0] with ω h1 h2 h3 h4 h5 t ht
      have h6 := (h4 s hs).ne'
      have h7 := (h5 s hs).ne'
      simp only [hR, Pi.add_apply, Pi.sub_apply, Pi.one_apply, h1 t, h2 t, h3 t, Pi.mul_apply,
        Pi.div_apply]
      split_ifs with hts
      · rw [min_eq_right hts]
        ring
      · rw [min_eq_left (not_le.1 hts).le]
        field_simp
        ring
    refine ⟨R + 1, ⟨⟨_, by rwa [add_sub_cancel_right]⟩, ?_⟩, e⟩
    filter_upwards [e, hX.le, hY0, hZ0] with ω h1 h2 h3 h4 t ht
    rw [Pi.sub_apply, Pi.sub_apply, h1 t ht, Pi.one_apply, Pi.one_apply, neg_le_sub_iff_le_add,
      le_add_iff_nonneg_left]
    have h5 (r : ℝ≥0) (hr : r ≤ T) : 0 ≤ X r ω := by simpa using h2 r hr
    split_ifs with hts
    · exact h5 t ht
    · have h6 := hθ1 ω
      exact mul_nonneg (h5 s hs) (add_nonneg
        (mul_nonneg h6.1 (div_nonneg (h3 t ht).le (h3 s hs).le))
        (mul_nonneg (sub_nonneg.2 h6.2) (div_nonneg (h4 t ht).le (h4 s hs).le)))

/-! ### Closedness -/

/-- **Maximal final wealth is attained**, for a finite measure and a complete filtration. Let the
final values of the wealth processes of admissible strategies be bounded in probability. If `ξ` is
asymptotically maximal for these final values and is the limit in probability of some of them, then
it is the final value of the wealth process of an admissible strategy. The prices are integrators by
`hX`. -/
theorem exists_mem_admissibleWealth_of_tendsto {ξ : Ω → ℝ}
    (hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ admissibleWealth 𝓕 P S T, P {ω | R ≤ X T ω} ≤ ε)
    (hξ : IsAsymptoticallyMaximal P ((· T) '' admissibleWealth 𝓕 P S T) ξ)
    {X : ℕ → ℝ≥0 → Ω → ℝ} (hX : ∀ n, X n ∈ admissibleWealth 𝓕 P S T)
    (hlim : TendstoInMeasure P (fun n ↦ X n T) atTop ξ) :
    ∃ Y ∈ admissibleWealth 𝓕 P S T, Y T =ᵐ[P] ξ := by
  have hW := isWealthProcessSet_admissibleWealth
    (hX 0).exists_integrand.choose_spec.integrator T
  obtain ⟨Y, ha, hc, hY, hYT⟩ := hW.exists_tendstoEmery hb hξ hX hlim
  refine ⟨Y, ⟨?_, ?_⟩, hYT⟩
  · -- the gains `X n - 1`, stopped at `T`, are vector integrals, and so is their limit
    refine exists_isVectorIntegral_of_tendstoEmery (l := atTop)
      (Yn := fun n ↦ stoppedProcess (X n - 1) fun _ ↦ (T : WithTop ℝ≥0)) (fun n ↦ ?_) ?_
      (fun t ↦ (ha t).sub stronglyMeasurable_const) fun ω ↦ (hc ω).sub .const
    · obtain ⟨H, hH⟩ := (hX n).exists_integrand
      exact ⟨_, hH.stoppedProcess (isStoppingTime_const 𝓕 T)⟩
    · exact hY.sub (tendstoEmery_const 1)
  · obtain ⟨φ, -, hφ⟩ := hY.tendstoUcp.exists_subseq_ae_tendsto
    filter_upwards [hφ, ae_all_iff.2 fun n ↦ hW.nonneg _ (hX n)] with ω h1 h2 t ht
    have h3 : 0 ≤ Y t ω := ge_of_tendsto' (h1 t) fun k ↦ by
      have e : stoppedProcess (X (φ k)) (fun _ ↦ (T : WithTop ℝ≥0)) t ω = X (φ k) t ω :=
        stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 ht)
      exact (h2 _ t ht).trans_eq e.symm
    simpa using h3

/-- **The claims superhedged by admissible gains are Fatou closed** (Delbaen–Schachermayer): let the
prices `S i` of finitely many assets be integrators, possibly with jumps and not locally bounded,
for a finite measure and a complete filtration. If there is no free lunch with vanishing risk, then
the almost sure limit of superhedgeable claims `u n ≥ -1` is superhedgeable. -/
theorem isFatouClosed_admissibleGains (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (h : Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T)) :
    Payoff.IsFatouClosed P (admissibleGains 𝓕 P S T) := by
  obtain ⟨hNA, hbd⟩ := (noFreeLunchVanishingRisk_admissibleGains_iff hS).1 h
  intro u f hum hu1 hug hlim
  choose g hg hug using hug
  choose a Y hY hgY using hg
  -- by the absence of arbitrage all losses are at most `1`
  have hY1 (n : ℕ) : IsAdmissibleIntegral 𝓕 P S T 1 (Y n) := (hY n).of_noArbitrage hNA (by
    filter_upwards [hu1 n, hug n] with ω h1 h2
    exact h1.trans (h2.trans_eq (congrFun (hgY n) ω)))
  have hW := isWealthProcessSet_admissibleWealth (P := P) (𝓕 := 𝓕) hS T
  have hb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ X ∈ admissibleWealth 𝓕 P S T,
      P {ω | R ≤ X T ω} ≤ ε := by
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hε'
    · exact ⟨0, fun _ _ ↦ le_top⟩
    obtain ⟨R, -, hR⟩ := hbd ε.toReal (ENNReal.toReal_pos hε.ne' hε')
    refine ⟨R + 1, fun X hX ↦ ?_⟩
    have h1 := (hR _ hX).le
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_measureReal,
      ENNReal.ofReal_toReal hε'] at h1
    refine (measure_mono fun ω hω ↦ ?_).trans h1
    exact le_sub_iff_add_le.2 (show R + 1 ≤ X T ω from hω)
  -- half of each strategy, with the capital `1`, keeps the wealth above `1 / 2`
  have hmem (n : ℕ) : (1 / 2 : ℝ) • Y n + 1 ∈ admissibleWealth 𝓕 P S T := by
    have h1 := ((hY1 n).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).mono
      (by norm_num : (1 / 2 : ℝ) * 1 ≤ 1)
    rwa [← add_sub_cancel_right ((1 / 2 : ℝ) • Y n) 1] at h1
  obtain ⟨X, ξ, hX, hXξ, hfξ, hξ⟩ := exists_isAsymptoticallyMaximal (P := P)
    (𝒞 := (· T) '' admissibleWealth 𝓕 P S T) (c := 0) (f := fun ω ↦ 1 / 2 * f ω + 1)
    (u := fun n ω ↦ 1 / 2 * u n ω + 1) (g := fun n ↦ ((1 / 2 : ℝ) • Y n + 1) T)
    (hW.convex.is_linear_image ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
    (by
      rintro _ ⟨X, hX, rfl⟩
      exact ((hW.adapted X hX T).mono (𝓕.le T)).aestronglyMeasurable)
    (by
      rintro _ ⟨X, hX, rfl⟩
      filter_upwards [hW.nonneg X hX] with ω hω using hω T le_rfl)
    (fun ε hε ↦ (hb ε hε).imp fun R hR ↦ by
      rintro _ ⟨X, hX, rfl⟩
      exact hR X hX)
    (fun n ↦ ((hum n).const_mul _).add aestronglyMeasurable_const)
    (fun n ↦ ⟨_, hmem n, rfl⟩)
    (fun n ↦ by
      filter_upwards [hug n] with ω hω
      rw [hgY n] at hω
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      linarith)
    (tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((hum n).const_mul _).add aestronglyMeasurable_const) (by
        filter_upwards [hlim] with ω hω
        exact (hω.const_mul _).add_const _))
  choose x hx hxX using hX
  obtain ⟨Z, hZ, hZξ⟩ := exists_mem_admissibleWealth_of_tendsto hb hξ hx
    (by simpa only [hxX] using hXξ)
  have hZ2 := hZ.smul (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨_, hZ2.mem_admissibleGains, ?_⟩
  filter_upwards [hfξ, hZξ] with ω h1 h2
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, h2]
  linarith

end MathFinLib
