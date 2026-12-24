/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.Entropy.Bounds
public import MathFinLib.Probability.Martingales.LowerBoundedLimit
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import MathFinLib.Probability.Martingales.Semimartingale.SigmaMartingale
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralClosed
import MathFinLib.Probability.Martingales.Semimartingale.BurkholderInequality
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Stochastic integrals which are martingales

Let `S i`, for `i` in a finite type, be integrators, for a finite measure `P` and a complete
filtration.

**Closedness in `L¹`.** If the integrals `Yₙ = ∫ Hₙ dS` are martingales on `[0, T]` and `Yₙ(T)`
tends to `f` in `L¹(P)`, then `f = Y(T)` for an integral `Y = ∫ H dS` which is a martingale on
`[0, T]`. For one local martingale this is a theorem of Yor. For several prices the integral is the
vector integral, whose components need not exist one by one. Here the prices are only integrators,
and their paths may jump. By Burkholder's weak-type inequality the `Yₙ` are a Cauchy sequence in the
semimartingale topology, in which the vector integrals are complete.

**Exponential moments of the maximum.** If `M` is a right-continuous martingale and `exp (M T)` is
integrable, then `sup_{t ≤ T} M t` has the exponential moments of all orders `q < 1`. The order `1`
is not claimed here.

**Another law.** Let the gain `Y` be a martingale under `P` with `E_P[exp (-Y T)] < ∞`, and let `Q`
have finite entropy with respect to `P`. The maximum of `-Y` is then integrable under `Q`. So if the
prices are σ-martingales under `Q`, then `Y` is a supermartingale under `Q`, and a martingale if its
last value has a nonnegative mean.

## Main results

* `exists_isVectorIntegral_martingale_of_tendsto`: the integrals which are martingales are closed
  under convergence in `L¹` at each time.
* `exists_isVectorIntegral_martingale_min_of_tendsto`: the same on `[0, T]`, with convergence at the
  time `T` only.
* `IsVectorIntegral.integral_eq_zero_of_martingale_min`: gains which are martingales on `[0, T]`
  have the mean zero.
* `Martingale.exists_forall_le_integrable_exp`: exponential moments of the maximum.
* `isLocalMartingale_iff_forall_martingale_stoppedProcess`: locally bounded local martingales by
  their stopped processes.
* `IsVectorIntegral.supermartingale_of_klDiv_ne_top`, `IsVectorIntegral.martingale_of_klDiv_ne_top`:
  martingale gains under another law of finite entropy.

## References

* [M. Yor, *Sous-espaces denses dans L¹ ou H¹ et représentation des martingales*][Yor1978]
* [J.-P. Ansel and C. Stricker, *Couverture des actifs contingents et prix
  maximum*][AnselStricker1994], corollary 3.5
* [Y. Kabanov and C. Stricker, *On the optimal portfolio for the exponential utility maximization:
  remarks to the six-author paper*][KabanovStricker2002]

## Tags

stochastic integral, martingale, Yor's theorem, Burkholder's inequality, semimartingale topology,
maximal inequality, relative entropy, MSC 60G44, MSC 60H05, MSC 94A17
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {T : ℝ≥0}

/-! ### Closedness in `L¹` -/

section Closed

variable [Fintype ι] [IsFiniteMeasure P] [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ}

/-- **The integrals which are martingales are closed in `L¹`.** Let `Yₙ = ∫ Hₙ dS` be martingales
under the finite measure `P`, for a complete filtration and integrators `S i`. If `Yₙ(t)` tends to
`f t` in `L¹(P)` for each `t`, then `f t = Y t` almost surely for an integral `Y = ∫ H dS` which is
a martingale. -/
theorem exists_isVectorIntegral_martingale_of_tendsto {Yn : ℕ → ℝ≥0 → Ω → ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, ∃ H, IsVectorIntegral 𝓕 P S H (Yn n)) (hM : ∀ n, Martingale (Yn n) 𝓕 P)
    (h : ∀ t, Tendsto (fun n ↦ eLpNorm (Yn n t - f t) 1 P) atTop (𝓝 0)) :
    ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧ Martingale Y 𝓕 P ∧ ∀ t, Y t =ᵐ[P] f t := by
  choose Hn hHn using hYn
  obtain ⟨H, Y, hY, hlim⟩ := exists_isVectorIntegral_tendstoEmery_of_cauchy
    (fun n ↦ ⟨Hn n, hHn n⟩) fun T ε hε ↦ by
      rcases eq_or_ne ε ∞ with rfl | hε'
      · exact ⟨0, fun _ _ _ _ ↦ le_top⟩
      have hδ : 0 < ε * ε / 4 := ENNReal.div_pos (mul_ne_zero hε.ne' hε.ne') (by norm_num)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (h T) _ hδ)
      refine ⟨N, fun m hm n hn ↦ emerySup_le_iff.2 fun V hV ↦ ?_⟩
      have h1 := mul_measure_supUpTo_simpleInt_le ((hM m).sub (hM n)) (fun ω ↦
        ((hHn m).cadlag ω).isRightContinuous.sub ((hHn n).cadlag ω).isRightContinuous) V
        (c := 1) hV T (r := ε)
      have h2 : ∫⁻ ω, ‖(Yn m - Yn n) T ω - (Yn m - Yn n) 0 ω‖ₑ ∂P ≤ ε * ε / 4 + ε * ε / 4 := by
        have e : ∫⁻ ω, ‖(Yn m - Yn n) T ω - (Yn m - Yn n) 0 ω‖ₑ ∂P
            = eLpNorm ((Yn m T - f T) - (Yn n T - f T)) 1 P := by
          rw [sub_sub_sub_cancel_right, eLpNorm_one_eq_lintegral_eNorm
            (((hM m).integrable T).sub ((hM n).integrable T)).1]
          refine lintegral_congr_ae ?_
          filter_upwards [(hHn m).zero_ae_eq, (hHn n).zero_ae_eq] with ω h3 h4
          simp only [Pi.sub_apply, h3, h4, sub_zero]
        rw [e]
        exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hN m hm) (hN n hn))
      rw [ENNReal.coe_one, mul_one] at h1
      have h3 : ε * P {ω | ε ≤ supUpTo T (simpleInt V (Yn m - Yn n)) ω} ≤ ε * ε := by
        refine (h1.trans (mul_le_mul_right h2 2)).trans_eq ?_
        rw [← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
          ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      exact (ENNReal.mul_le_mul_iff_right hε.ne' hε').1 h3
  obtain ⟨φ, hφ, hae⟩ := hlim.tendstoUcp.exists_subseq_ae_tendsto
  have he (t : ℝ≥0) : Y t =ᵐ[P] f t := by
    refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae
      (fun k ↦ ((hM (φ k)).integrable t).1) (hae.mono fun ω hω ↦ hω t))
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ((h t).comp hφ))
  have hs (t : ℝ≥0) (A : Set Ω) :
      Tendsto (fun n ↦ ∫ ω in A, Yn n t ω ∂P) atTop (𝓝 (∫ ω in A, Y t ω ∂P)) := by
    rw [integral_congr_ae (ae_restrict_of_ae (he t))]
    exact tendsto_setIntegral_of_L1' _ (.of_forall fun n ↦ (hM n).integrable t) (h t) A
  refine ⟨H, Y, hY, martingale_iff_setIntegral_eq.2 ⟨hY.adapted, fun t ↦ ?_,
    fun s t hst A hA ↦ ?_⟩, he⟩
  · obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 (h t)) 1 one_pos).exists
    have h1 : MemLp (Yn n t - f t) 1 P := hn.trans_lt ENNReal.one_lt_top
    refine (((hM n).integrable t).sub (memLp_one_iff_integrable.1 h1)).congr ?_
    filter_upwards [he t] with ω hω
    simp only [Pi.sub_apply, hω, sub_sub_cancel]
  · exact tendsto_nhds_unique (hs s A) ((hs t A).congr fun n ↦
      ((hM n).setIntegral_eq hst hA).symm)

/-- **The gains of martingale strategies on `[0, T]` are closed in `L¹`.** Let the filtration be
complete for the finite measure `P`, the `S i` integrators, and `Yₙ = ∫ Hₙ dS` martingales on
`[0, T]`. If `Yₙ(T)` tends to `f` in `L¹(P)`, then `f = Y T` almost surely for an integral
`Y = ∫ H dS` which is a martingale on `[0, T]`. -/
theorem exists_isVectorIntegral_martingale_min_of_tendsto {Yn : ℕ → ℝ≥0 → Ω → ℝ} {f : Ω → ℝ}
    (hYn : ∀ n, ∃ H, IsVectorIntegral 𝓕 P S H (Yn n))
    (hM : ∀ n, Martingale (fun t ↦ Yn n (min t T)) 𝓕 P)
    (h : Tendsto (fun n ↦ eLpNorm (Yn n T - f) 1 P) atTop (𝓝 0)) :
    ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧ Martingale (fun t ↦ Y (min t T)) 𝓕 P ∧ Y T =ᵐ[P] f := by
  choose Hn hHn using hYn
  have hs (n : ℕ) := (hHn n).stoppedProcess (isStoppingTime_const 𝓕 T)
  simp only [stoppedProcess_coe_const] at hs
  have hf : Integrable f P := by
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 h) 1 one_pos).exists
    have h1 : MemLp (Yn n T - f) 1 P := hn.trans_lt ENNReal.one_lt_top
    have h2 := (hM n).integrable T
    rw [min_self] at h2
    simpa only [sub_sub_cancel] using h2.sub (memLp_one_iff_integrable.1 h1)
  obtain ⟨H, Y, hY, hYM, hYf⟩ := exists_isVectorIntegral_martingale_of_tendsto
    (f := fun t ↦ if t < T then P[f | 𝓕 t] else f) (fun n ↦ ⟨_, hs n⟩) hM fun t ↦ by
      split_ifs with ht
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
          fun n ↦ ?_
        have h2 := (hM n).integrable T
        rw [min_self] at h2
        have h1 : Yn n (min t T) - P[f | 𝓕 t] =ᵐ[P] P[Yn n T - f | 𝓕 t] := by
          have h3 := (hM n).condExp_ae_eq ht.le
          rw [min_self] at h3
          exact (h3.symm.sub .rfl).trans (condExp_sub h2 hf _).symm
        exact (eLpNorm_congr_ae h1).trans_le (eLpNorm_condExp_le_eLpNorm _ le_rfl)
      · simpa only [min_eq_right (not_lt.1 ht)] using h
  refine ⟨H, Y, hY, martingale_min_of_martingale hYM T, ?_⟩
  simpa only [lt_irrefl, ite_false] using hYf T

/-- A gain which is a martingale on `[0, T]` under a probability `Q ≪ P` is integrable at `T` and
has the mean zero there. -/
theorem IsVectorIntegral.integral_eq_zero_of_martingale_min [IsProbabilityMeasure Q]
    {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} (hY : IsVectorIntegral 𝓕 P S H Y) (hac : Q ≪ P)
    (hM : Martingale (fun t ↦ Y (min t T)) 𝓕 Q) :
    Integrable (Y T) Q ∧ ∫ ω, Y T ω ∂Q = 0 := by
  refine ⟨by simpa only [min_self] using hM.integrable T, ?_⟩
  have e := hM.setIntegral_eq (zero_le (a := T)) .univ
  simp only [setIntegral_univ, min_self, min_eq_left (zero_le (a := T))] at e
  rw [← e]
  exact integral_eq_zero_of_ae (hac.ae_le hY.zero_ae_eq)

end Closed

/-! ### Exponential moments of the maximum -/

/-- **Exponential moments of the maximum.** Let `M` be a right-continuous martingale under a finite
measure and `exp (M T)` integrable. Then one random variable `B` bounds almost all paths of `M` from
above on `[0, T]`, and `exp (q B)` is integrable for all `0 ≤ q < 1`. -/
theorem _root_.MeasureTheory.Martingale.exists_forall_le_integrable_exp [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) (hc : ∀ ω, IsRightContinuous (M · ω))
    (hexp : Integrable (fun ω ↦ Real.exp (M T ω)) P) :
    ∃ B : Ω → ℝ, (∀ᵐ ω ∂P, ∀ t ≤ T, M t ω ≤ B ω) ∧
      ∀ q, 0 ≤ q → q < 1 → Integrable (fun ω ↦ Real.exp (q * B ω)) P := by
  -- the positive submartingale `exp M`, frozen at `T`
  set X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (M (min t T) ω) with hX
  have hN := martingale_min_of_martingale hM T
  have hXi (t : ℝ≥0) : Integrable (X t) P := by
    have h1 := convexOn_exp.map_condExp_le_univ (𝓕.le (min t T))
      Real.continuous_exp.lowerSemicontinuous (hM.integrable T) hexp
    refine (integrable_condExp (m := 𝓕 (min t T)) (f := Real.exp ∘ M T)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hN.integrable t).1) ?_
    filter_upwards [h1, hM.condExp_ae_eq (min_le_right t T)] with ω h1 h2
    rw [Real.norm_eq_abs, Real.abs_exp, ← h2]
    exact h1
  have hsub : Submartingale X 𝓕 P :=
    hN.submartingale_convex_comp convexOn_exp Real.continuous_exp hXi
  have hXc (ω : Ω) : IsRightContinuous (X · ω) :=
    ((hc ω).comp_of_monotone_of_continuous (ψ := (min · T)) (fun _ _ h ↦ min_le_min_right T h)
      (by fun_prop)).continuous_comp Real.continuous_exp
  set U := supUpTo T X with hU
  have hUm : Measurable U := (measurable_supUpTo hsub.stronglyAdapted hXc T).mono (𝓕.le T) le_rfl
  set C := ∫ ω, X T ω ∂P with hC
  have hC0 : 0 ≤ C := integral_nonneg fun ω ↦ (Real.exp_pos _).le
  have hmax (r : ℝ≥0) : r * P.real {ω | (r : ℝ≥0∞) ≤ U ω} ≤ C := by
    have h1 := maximal_ineq_ennreal hsub (fun _ _ ↦ (Real.exp_pos _).le) r T hXc
    have e : {ω | (r : ℝ≥0∞) ≤ ⨆ i : Iic T, ENNReal.ofReal (X i ω)} = {ω | (r : ℝ≥0∞) ≤ U ω} := by
      simp only [hU, supUpTo, Real.eNorm_eq_ofReal (Real.exp_pos _).le, hX]
    rw [e] at h1
    exact h1.trans (setIntegral_le_integral (hXi T) (.of_forall fun _ ↦ (Real.exp_pos _).le))
  have htop : ∀ᵐ ω ∂P, U ω ≠ ∞ := by
    suffices h : P.real {ω | U ω = ∞} = 0 from
      measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top P _)).1 h)
    by_contra hne
    have hpos : 0 < P.real {ω | U ω = ∞} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have h1 := hmax (C / P.real {ω | U ω = ∞} + 1).toNNReal
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    have h2 : P.real {ω | U ω = ∞} ≤ P.real {ω |
        ((C / P.real {ω | U ω = ∞} + 1).toNNReal : ℝ≥0∞) ≤ U ω} :=
      measureReal_mono fun ω (hω : U ω = ∞) ↦ by simp [hω]
    have h3 := (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    rw [add_mul, div_mul_cancel₀ _ hne] at h3
    linarith
  refine ⟨fun ω ↦ Real.log (U ω).toReal, htop.mono fun ω hω t ht ↦ ?_, fun q hq hq1 ↦ ?_⟩
  · have h1 : Real.exp (M t ω) ≤ (U ω).toReal := by
      have h2 := enorm_le_supUpTo X ht ω
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le] at h2
      have h3 := (ENNReal.ofReal_le_iff_le_toReal hω).1 h2
      simpa only [hX, min_eq_left ht] using h3
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).2 h1
  rcases hq.eq_or_lt with rfl | hq0
  · simp
  have hUp : ∀ᵐ ω ∂P, 0 < (U ω).toReal := htop.mono fun ω hω ↦ by
    have h2 := enorm_le_supUpTo X (le_refl T) ω
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le] at h2
    exact (Real.exp_pos _).trans_le ((ENNReal.ofReal_le_iff_le_toReal hω).1 h2)
  -- the tail of `exp B` is at most `C / t`
  have htail {t : ℝ} (ht : 0 < t) : P {ω | t ≤ (U ω).toReal} ≤ ENNReal.ofReal (C * t⁻¹) := by
    have h1 := hmax t.toNNReal
    rw [Real.coe_toNNReal _ ht.le] at h1
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, le_div_iff₀ ht, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ ?_) ht.le) h1
    exact ENNReal.ofReal_le_of_le_toReal hω
  have hint : ∫⁻ ω, ENNReal.ofReal ((U ω).toReal ^ q) ∂P < ∞ := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul P (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      hUm.ennreal_toReal.aemeasurable hq0, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine (lintegral_mono fun t ↦ mul_le_mul_left (measure_mono (subset_univ _)) _).trans_lt ?_
      rw [lintegral_const_mul' _ _ (measure_ne_top P _)]
      exact ENNReal.mul_lt_top (measure_lt_top P _) h1.lintegral_lt_top
    · have h1 : IntegrableOn (fun t : ℝ ↦ C * t ^ (q - 2)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_)
        h1.lintegral_lt_top
      have ht0 : (0 : ℝ) < t := one_pos.trans ht
      refine (mul_le_mul_left (htail ht0) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_neg_one t,
        ← Real.rpow_add ht0]
      congr 3
      ring
  have hm : AEStronglyMeasurable (fun ω ↦ (U ω).toReal ^ q) P :=
    (hUm.ennreal_toReal.pow_const q).aestronglyMeasurable
  have h1 : Integrable (fun ω ↦ (U ω).toReal ^ q) P :=
    ⟨hm, by rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
      Real.rpow_nonneg ENNReal.toReal_nonneg q)]⟩
  refine h1.congr (hUp.mono fun ω hω ↦ ?_)
  simp only [Real.rpow_def_of_pos hω, mul_comm q]

/-! ### Locally bounded local martingales -/

/-- **Locally bounded local martingales.** Let `X` be adapted with càdlàg paths from `0`, and
bounded up to each time `ρ n` of a localising sequence for the finite measure `P`. Then `X` is a
local martingale under `P` if and only if all the stopped processes are martingales. -/
theorem isLocalMartingale_iff_forall_martingale_stoppedProcess [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {ρ : ℕ → Ω → WithTop ℝ≥0} {c : ℕ → ℝ} (ha : StronglyAdapted 𝓕 X)
    (hc : ∀ ω, IsCadlag (X · ω)) (h0 : ∀ ω, X 0 ω = 0) (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hb : ∀ n t ω, |stoppedProcess X (ρ n) t ω| ≤ c n) :
    IsLocalMartingale X 𝓕 P ↔ ∀ n, Martingale (stoppedProcess X (ρ n)) 𝓕 P := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ⟨ρ, hρ, fun n ↦ ?_⟩⟩
  · have h1 := (isStable_martingale (𝓕 := 𝓕) (P := P)).locally X h _ (hρ.isStoppingTime n)
    rw [stoppedProcess_indicator_of_zero h0] at h1
    exact bounded_localMartingale_is_martingale h1
      (stronglyAdapted_stoppedProcess ha (fun ω ↦ (hc ω).isRightContinuous) (hρ.isStoppingTime n))
      (hb n)
  · have h1 := isStable_isCadlag X hc _ (hρ.isStoppingTime n)
    rw [stoppedProcess_indicator_of_zero h0] at h1 ⊢
    exact ⟨h n, h1⟩

/-! ### Another law of finite entropy -/

section Law

variable [Fintype ι] [IsFiniteMeasure P] [IsProbabilityMeasure Q] [𝓕.IsComplete Q]
  {S : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}

/-- **Gains with an exponential moment are supermartingales under every law of finite entropy.** Let
`Y = ∫ H dS` be a martingale on `[0, T]` under the finite measure `P` with `exp (-Y T)` integrable.
Let `Q ≪ P` be a probability of finite entropy with respect to `P` for which the filtration is
complete, the prices `S i` are σ-martingales and `Y` is the same integral. Then `Y` is a
supermartingale on `[0, T]` under `Q`. -/
theorem IsVectorIntegral.supermartingale_of_klDiv_ne_top (hY : IsVectorIntegral 𝓕 Q S H Y)
    (hS : ∀ i, IsSigmaMartingale 𝓕 Q (S i)) (hP : Martingale (fun t ↦ Y (min t T)) 𝓕 P)
    (hexp : Integrable (fun ω ↦ Real.exp (-Y T ω)) P) (hfin : klDiv Q P ≠ ∞) :
    Supermartingale (fun t ↦ Y (min t T)) 𝓕 Q := by
  have hZ := hY.stoppedProcess (isStoppingTime_const 𝓕 T)
  rw [stoppedProcess_coe_const] at hZ
  obtain ⟨B, hB, hBi⟩ := Martingale.exists_forall_le_integrable_exp (T := T) hP.neg
    (fun ω ↦ (hZ.cadlag ω).isRightContinuous.neg) (by simpa using hexp)
  have hB1 := integrable_max_zero_of_klDiv_ne_top (Φ := fun ω ↦ (1 / 2) * B ω) hfin
    (hBi (1 / 2) (by norm_num) (by norm_num))
  refine hZ.supermartingale_of_le hS fun _ ↦ ⟨fun ω ↦ -(2 * max ((1 / 2) * B ω) 0),
    (hB1.const_mul 2).neg, ?_⟩
  filter_upwards [(klDiv_ne_top_iff.1 hfin).1.ae_le hB] with ω hω t _
  have h1 := hω (min t T) (min_le_right t T)
  simp only [Pi.neg_apply, min_assoc, min_self] at h1
  linarith [le_max_left ((1 / 2) * B ω) 0]

/-- **Gains with an exponential moment stay martingales under another law** of finite entropy if
their last value has a nonnegative mean. The hypotheses on `Y`, `P` and `Q` are those of
`IsVectorIntegral.supermartingale_of_klDiv_ne_top`. -/
theorem IsVectorIntegral.martingale_of_klDiv_ne_top (hY : IsVectorIntegral 𝓕 Q S H Y)
    (hS : ∀ i, IsSigmaMartingale 𝓕 Q (S i)) (hP : Martingale (fun t ↦ Y (min t T)) 𝓕 P)
    (hexp : Integrable (fun ω ↦ Real.exp (-Y T ω)) P) (hfin : klDiv Q P ≠ ∞)
    (h0 : 0 ≤ ∫ ω, Y T ω ∂Q) : Martingale (fun t ↦ Y (min t T)) 𝓕 Q := by
  have h1 := (hY.supermartingale_of_klDiv_ne_top hS hP hexp hfin).martingale_min_of_integral_le
    (T := T) (by
      rw [min_self, integral_congr_ae (hY.zero_ae_eq.mono fun ω hω ↦ ?_), integral_zero]
      · exact h0
      · simpa only [bot_eq_zero, min_eq_left (zero_le (a := T))] using hω)
  simpa only [min_assoc, min_self] using h1

end Law

end MathFinLib
