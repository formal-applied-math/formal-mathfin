/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.StochasticIntegral.Quasimartingale.Basic
public import MathFinLib.Probability.Martingales.Semimartingale.Integral
import MathFinLib.Probability.Martingales.LocalBracket
import MathFinLib.Probability.Martingales.Semimartingale.LocalSemimartingale
import MathFinLib.Probability.Martingales.Semimartingale.MeanVariation
import BrownianMotion.StochasticIntegral.Komlos
import BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification

/-!
# Bounded quasimartingales are semimartingales

Let `P` be a finite measure and let the filtration be right-continuous and complete for `P`. Let `Y`
be an adapted càdlàg process which is bounded on each `[0, T]`. If the sums
`∑ E|E[Y (t (k + 1)) - Y (t k) | 𝓕 (t k)]|` over the partitions of `[0, T]` have a common bound,
then `Y` is a semimartingale.

This is the step of the theorem of Bichteler and Dellacherie in which the decomposition is found.
Without the assumption that `Y` is bounded the statement is a consequence of that theorem
(`isSemimartingale_of_isRealQuasimartingale` in `BichtelerDellacherie`).

The decomposition is a limit of Doob's decompositions in discrete time along the dyadic partitions
of `[0, T]`. Their martingale parts are bounded in `L²`. By a lemma of Komlós type, convex
combinations of their values at `T` converge in the mean to some `x`. The martingale part of `Y` is
a càdlàg version of `E[x | 𝓕 t] - E[x | 𝓕 0]`. That the rest has a bounded mean variation along each
dyadic partition is a closed convex condition on `x`, and Fatou's lemma gives the bounded variation
of the paths.

## Main results

* `isSemimartingale_of_sum_integral_abs_condExp_le`: bounded quasimartingales are semimartingales.
* `exists_continuousLinearMap_ae_eq_condExp`: the conditional expectation as a continuous linear map
  from `Lᵖ` to `L¹`.

## References

* [M. Beiglböck, W. Schachermayer and B. Veliyev, *A direct proof of the Bichteler–Dellacherie
  theorem and connections to arbitrage*][BeiglbockSchachermayerVeliyev2011], for limits of convex
  combinations of discrete decompositions
* [K. M. Rao, *Quasi-martingales*][Rao1969]

## Tags

quasimartingale, semimartingale, Doob decomposition, mean variation, Komlós lemma, finite variation,
MSC 60G48, MSC 60G07
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {Y : ℝ≥0 → Ω → ℝ}

/-! ### Dyadic grids -/

/-- The points `T k 2⁻ᵐ`, `k ≤ 2ᵐ`, of a dyadic grid, constant afterwards. -/
private noncomputable def dyad (T : ℝ≥0) (m k : ℕ) : ℝ≥0 := T * (min k (2 ^ m) : ℕ) / 2 ^ m

private lemma monotone_dyad (T : ℝ≥0) (m : ℕ) : Monotone (dyad T m) := fun a b h ↦ by
  unfold dyad
  gcongr

private lemma dyad_mul (T : ℝ≥0) {m n k : ℕ} (h : m ≤ n) :
    dyad T n (k * 2 ^ (n - m)) = dyad T m k := by
  have e : (2 : ℕ) ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have e' : (2 : ℝ≥0) ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have h0 : (2 : ℝ≥0) ^ (n - m) ≠ 0 := by positivity
  rw [dyad, dyad, e, e', Nat.mul_min_mul_right, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, mul_div_mul_right _ _ h0]

/-- The variation of a right-continuous path is seen on the dyadic grids. -/
private lemma eVariationOn_le_liminf {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) (T : ℝ≥0) :
    eVariationOn f (Icc 0 T) ≤ liminf (fun m ↦ ∑ k ∈ Finset.range (2 ^ m),
      ‖f (dyad T m (k + 1)) - f (dyad T m k)‖ₑ) atTop := by
  rcases eq_or_ne T 0 with rfl | hT
  · rw [eVariationOn.subsingleton f (by simp)]
    exact zero_le
  have hT0 : 0 < T := pos_iff_ne_zero.2 hT
  set κ : ℕ → ℝ≥0 → ℕ := fun m u ↦ ⌈u * 2 ^ m / T⌉₊ with hκ
  have hκm (m : ℕ) : Monotone (κ m) := fun a b h ↦ Nat.ceil_mono (by gcongr)
  have hκle (m : ℕ) {u : ℝ≥0} (hu : u ≤ T) : κ m u ≤ 2 ^ m := by
    refine Nat.ceil_le.2 (div_le_of_le_mul₀ zero_le zero_le ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    gcongr
  have hlim {u : ℝ≥0} (hu : u ≤ T) :
      Tendsto (fun m ↦ f (dyad T m (κ m u))) atTop (𝓝 (f u)) := by
    have hd (m : ℕ) : dyad T m (κ m u) = T * κ m u / 2 ^ m := by
      rw [dyad, min_eq_left (hκle m hu)]
    have h1 (m : ℕ) : u ≤ dyad T m (κ m u) := by
      rw [hd, le_div_iff₀ (by positivity), ← div_le_iff₀' hT0]
      exact Nat.le_ceil _
    have h2 (m : ℕ) : dyad T m (κ m u) ≤ u + T * (2 ^ m)⁻¹ := by
      rw [hd, div_le_iff₀ (by positivity), add_mul, inv_mul_cancel_right₀ (by positivity)]
      calc T * (κ m u : ℝ≥0) ≤ T * (u * 2 ^ m / T + 1) := by
            gcongr
            exact (Nat.ceil_lt_add_one zero_le).le
        _ = u * 2 ^ m + T := by rw [mul_add, mul_div_cancel₀ _ hT, mul_one]
    have h3 : Tendsto (fun m : ℕ ↦ u + T * ((2 : ℝ≥0) ^ m)⁻¹) atTop (𝓝 u) := by
      have h4 : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0) ^ m)⁻¹) atTop (𝓝 0) :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
      simpa using (h4.const_mul T).const_add u
    refine Tendsto.comp (continuousWithinAt_Ioi_iff_Ici.1 (hf u))
      (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall h1⟩)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 h1 h2
  refine le_of_forall_lt fun v hv ↦ ?_
  obtain ⟨w, hvw, hw⟩ := exists_between hv
  refine hvw.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eVariationOn.lowerSemicontinuous_aux (s := Icc 0 T)
    (fun u hu ↦ hlim (mem_Icc.1 hu).2) hw] with m hm
  refine hm.le.trans ((eVariationOn.comp_le_of_monotoneOn f (s := dyad T m '' Iic (2 ^ m))
    (t := Icc 0 T) (fun u ↦ dyad T m (κ m u)) (fun a _ b _ h ↦ monotone_dyad T m (hκm m h))
    fun u hu ↦ mem_image_of_mem _ (hκle m hu.2)).trans_eq ?_)
  rw [eVariationOn.image_range_of_monotone f (monotone_dyad T m)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [edist_comm, eDist_eq_eNorm_sub]

/-! ### The limit of the martingale parts -/

/-- **The conditional expectation as a continuous linear map** from `Lᵖ`, `p ≥ 1`, to `L¹`, for a
finite measure. -/
theorem exists_continuousLinearMap_ae_eq_condExp [IsFiniteMeasure P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    ∃ L : Lp E p P →L[ℝ] Lp E 1 P, ∀ z, L z =ᵐ[P] P[z | m] := by
  let I : Lp E p P →ₗ[ℝ] Lp E 1 P :=
    { toFun f := ⟨f.val, Lp.antitone hp.out f.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hc : P univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 ?_) (measure_ne_top P univ)
    rcases eq_or_ne p ∞ with rfl | h
    · simp
    · exact one_div_le_one_div_of_le (by simp) (ENNReal.toReal_mono h hp.out)
  have hI (f : Lp E p P) :
      ‖I f‖ ≤ (P univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal * ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hc)
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.out (Lp.aestronglyMeasurable f))
  refine ⟨(condExpL1CLM E hm P).comp (I.mkContinuous _ hI), fun z ↦ ?_⟩
  have hz : Integrable z P := (Lp.memLp z).integrable hp.out
  have e : hz.toL1 z = I z := Lp.ext (hz.coeFn_toL1.trans (.of_eq rfl))
  refine EventuallyEq.symm ((condExp_ae_eq_condExpL1CLM hm hz).trans (.of_eq ?_))
  rw [e]
  rfl

/-- A terminal value of the martingale part which is good for all dyadic grids. -/
private lemma exists_forall_dyad [IsFiniteMeasure P] (ha : StronglyAdapted 𝓕 Y) {c C : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ t ω, |Y t ω| ≤ c) {T : ℝ≥0}
    (hC : ∀ m, ∑ k ∈ Finset.range (2 ^ m), ∫ ω, |P[Y (dyad T m (k + 1)) - Y (dyad T m k) |
      𝓕 (dyad T m k)] ω| ∂P ≤ C) :
    ∃ x : Lp ℝ 2 P, ∀ m, ∑ k ∈ Finset.range (2 ^ m), ∫ ω, |Y (dyad T m (k + 1)) ω
      - Y (dyad T m k) ω - (P[x | 𝓕 (dyad T m (k + 1))] ω - P[x | 𝓕 (dyad T m k)] ω)| ∂P ≤ C := by
  let 𝓖 (m : ℕ) : Filtration ℕ mΩ := 𝓕.indexComap (monotone_dyad T m)
  let f (m k : ℕ) : Ω → ℝ := Y (dyad T m k)
  have hf (m : ℕ) : StronglyAdapted (𝓖 m) (f m) := fun k ↦ ha _
  have hfc (m k : ℕ) (ω : Ω) : |f m k ω| ≤ c := hc _ ω
  have hf2 (m k : ℕ) : MemLp (f m k) 2 P :=
    .of_bound ((hf m k).mono ((𝓖 m).le k)).aestronglyMeasurable c (.of_forall (hfc m k))
  have hfi (m k : ℕ) : Integrable (f m k) P := (hf2 m k).integrable one_le_two
  let y (m : ℕ) : Ω → ℝ := martingalePart (f m) (𝓖 m) P (2 ^ m)
  have hy (m : ℕ) : MemLp (y m) 2 P := memLp_martingalePart one_le_two (hf2 m) _
  let u (m : ℕ) : Lp ℝ 2 P := (hy m).toLp
  have hu (m : ℕ) : ‖u m‖ ≤ Real.sqrt (c ^ 2 * P.real univ + 2 * c * C) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ ω, inner ℝ (u m ω) (u m ω) ∂P = ∫ ω, y m ω ^ 2 ∂P :=
          integral_congr_ae ((hy m).coeFn_toLp.mono fun ω h ↦ by
            simp only [u, h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      _ ≤ ∫ ω, f m (2 ^ m) ω ^ 2 ∂P + 2 * c * C :=
          (integral_sq_martingalePart_le (hf m) (fun k ↦ .of_forall (hfc m k)) _).trans
            (add_le_add_right (mul_le_mul_of_nonneg_left (hC m) (by positivity)) _)
      _ ≤ c ^ 2 * P.real univ + 2 * c * C := by
          refine add_le_add_left ?_ _
          calc ∫ ω, f m (2 ^ m) ω ^ 2 ∂P ≤ ∫ _, c ^ 2 ∂P :=
                integral_mono_of_nonneg (.of_forall fun ω ↦ sq_nonneg _) (integrable_const _)
                  (.of_forall fun ω ↦ sq_le_sq' (abs_le.1 (hfc m _ ω)).1 (abs_le.1 (hfc m _ ω)).2)
            _ = c ^ 2 * P.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  obtain ⟨g, hg, x, hx⟩ := komlos_norm ⟨_, hu⟩
  refine ⟨x, fun j ↦ ?_⟩
  -- the condition for the grid `j` is closed and convex
  choose L hL using fun k ↦
    exists_continuousLinearMap_ae_eq_condExp (P := P) (E := ℝ) (p := 2) ((𝓖 j).le k)
  let w (k : ℕ) : Lp ℝ 1 P := (hfi j (k + 1)).toL1 _ - (hfi j k).toL1 _
  let φ : Lp ℝ 2 P → ℝ := ∑ k ∈ Finset.range (2 ^ j), fun z ↦ dist ((L (k + 1) - L k) z) (w k)
  have hφ (z : Lp ℝ 2 P) : φ z = ∑ k ∈ Finset.range (2 ^ j), ∫ ω, |f j (k + 1) ω - f j k ω
      - (P[z | 𝓖 j (k + 1)] ω - P[z | 𝓖 j k] ω)| ∂P := by
    refine (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [dist_comm, dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hL k z, hL (k + 1) z, Lp.coeFn_sub (w k) ((L (k + 1) - L k) z),
      Lp.coeFn_sub (L (k + 1) z) (L k z), Lp.coeFn_sub ((hfi j (k + 1)).toL1 _) ((hfi j k).toL1 _),
      (hfi j (k + 1)).coeFn_toL1, (hfi j k).coeFn_toL1] with ω h1 h2 h3 h4 h5 h6 h7
    rw [h3, Pi.sub_apply, _root_.sub_apply, h4, Pi.sub_apply, h5, Pi.sub_apply, h1, h2,
      h6, h7, Real.norm_eq_abs]
  have hφc : ConvexOn ℝ univ φ :=
    Finset.sum_induction _ (ConvexOn ℝ univ) (fun _ _ ↦ ConvexOn.add)
      (convexOn_const 0 convex_univ)
      fun k _ ↦ (convexOn_univ_dist (w k)).comp_linearMap (L (k + 1) - L k).toLinearMap
  have hφo : Continuous φ :=
    Finset.sum_induction _ Continuous (fun _ _ ↦ Continuous.add) continuous_const
      fun k _ ↦ by fun_prop
  refine (hφ x).symm.trans_le ((isClosed_le hφo continuous_const).mem_of_tendsto hx
    (eventually_atTop.2 ⟨j, fun n hn ↦ ?_⟩))
  refine (convexHull_min (range_subset_iff.2 fun i ↦ ?_) (hφc.convex_le C) (hg n)).2
  refine ⟨mem_univ _, (hφ _).trans_le ?_⟩
  set m := n + i
  have hjm : j ≤ m := hn.trans (Nat.le_add_right _ _)
  set q := 2 ^ (m - j)
  have hq : 2 ^ j * q = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hjm]
  have hd (k : ℕ) : dyad T m (k * q) = dyad T j k := dyad_mul T hjm
  have hM := martingale_martingalePart (μ := P) (hf m) (hfi m)
  have h1 (k : ℕ) (hk : k ≤ 2 ^ j) :
      P[u m | 𝓖 j k] =ᵐ[P] martingalePart (f m) (𝓖 m) P (k * q) := by
    have h2 : (𝓖 j) k = (𝓖 m) (k * q) := by
      change 𝓕 _ = 𝓕 _
      rw [hd]
    rw [h2]
    refine (condExp_congr_ae (hy m).coeFn_toLp).trans (hM.condExp_ae_eq ?_)
    rw [← hq]
    exact Nat.mul_le_mul_right q hk
  have h2 := sum_integral_norm_predictablePart_sub_le (P := P) (f := f m) (𝓖 := 𝓖 m)
    (t := fun k ↦ k * q) (fun _ _ h ↦ Nat.mul_le_mul_right q h) (2 ^ j)
  rw [zero_mul, hq, Nat.Ico_zero_eq_range] at h2
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (h2.trans (hC m))
  refine (integral_congr_ae ?_).le
  have hk' := Finset.mem_range.1 hk
  filter_upwards [h1 k hk'.le, h1 (k + 1) hk'] with ω h3 h4
  rw [h3, h4, Real.norm_eq_abs]
  simp only [martingalePart, Pi.sub_apply, f, hd]
  congr 1
  ring

private lemma dyad_le (T : ℝ≥0) (m k : ℕ) : dyad T m k ≤ T := by
  rw [dyad, div_le_iff₀ (by positivity)]
  gcongr
  exact_mod_cast min_le_right _ _

private theorem isSemimartingale_of_sum_dyad_le [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (ha : StronglyAdapted 𝓕 Y) (hY : ∀ ω, IsCadlag (Y · ω)) {c C : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ t ω, |Y t ω| ≤ c) {T : ℝ≥0} (hT : ∀ t ω, T ≤ t → Y t ω = Y T ω)
    (hC : ∀ m, ∑ k ∈ Finset.range (2 ^ m), ∫ ω, |P[Y (dyad T m (k + 1)) - Y (dyad T m k) |
      𝓕 (dyad T m k)] ω| ∂P ≤ C) : IsSemimartingale 𝓕 P Y := by
  obtain ⟨x, hx⟩ := exists_forall_dyad ha hc0 hc hC
  have hN₀ : Martingale (fun t ↦ P[x | 𝓕 t]) 𝓕 P := martingale_condExp _ _ _
  set N := cadlagModifReal fun t ↦ P[x | 𝓕 t] with hN
  have hNe (t : ℝ≥0) : N t =ᵐ[P] P[x | 𝓕 t] := hN₀.cadlagModifReal_ae_eq t
  have hNc (ω : Ω) : IsCadlag (N · ω) := isCadlag_cadlagModifReal ω
  have hNa : StronglyAdapted 𝓕 N := stronglyAdapted_cadlagModifReal hN₀.isRealQuasimartingale
  have hNm : Martingale N 𝓕 P := ⟨hNa, fun s t hst ↦
    (condExp_congr_ae (hNe t)).trans ((hN₀.2 s t hst).trans (hNe s).symm)⟩
  -- the martingale part, stopped at `T`
  set M : ℝ≥0 → Ω → ℝ := fun t ω ↦ N (min T t) ω - N 0 ω with hM
  have hMm : Martingale M 𝓕 P := by
    have h := martingale_mul_increment hNm (zero_le (a := T)) (Y := fun _ ↦ (1 : ℝ))
      stronglyMeasurable_const (C := 1) (by simp)
    simpa only [one_mul, min_eq_left (zero_le (α := ℝ≥0))] using h
  have hMc (ω : Ω) : IsCadlag (M · ω) := by
    refine IsCadlag.sub ?_ (IsCadlag.const)
    exact (hNc ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_left T h)
      (continuous_const.min continuous_id)
  set A : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω - Y 0 ω - M t ω with hA
  have hAa : StronglyAdapted 𝓕 A := fun t ↦
    ((ha t).sub ((ha 0).mono (𝓕.mono zero_le))).sub (hMm.stronglyAdapted t)
  have hAc (ω : Ω) : IsCadlag (A · ω) := ((hY ω).sub (IsCadlag.const)).sub (hMc ω)
  have hA0 (ω : Ω) : A 0 ω = 0 := by simp [hA, hM]
  have hAT (ω : Ω) (t : ℝ≥0) (ht : T ≤ t) : A t ω = A T ω := by
    simp only [hA, hM, hT t ω ht, min_eq_left ht, min_self]
  -- the mean variation of `A` along the dyadic grids is at most `C`
  have hAm (t : ℝ≥0) : Measurable (A t) := ((hAa t).mono (𝓕.le t)).measurable
  set V : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
    ‖A (dyad T m (k + 1)) ω - A (dyad T m k) ω‖ₑ with hV
  have hVm (m : ℕ) : Measurable (V m) := by fun_prop
  have hVC (m : ℕ) : ∫⁻ ω, V m ω ∂P ≤ ENNReal.ofReal C := by
    rw [lintegral_finsetSum _ fun k _ ↦ by fun_prop]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
      ((ENNReal.ofReal_sum_of_nonneg fun k _ ↦ integral_nonneg fun ω ↦ abs_nonneg _).symm.trans_le
        (ENNReal.ofReal_le_ofReal (hx m)))
    have hi (t : ℝ≥0) : Integrable (Y t) P :=
      .of_bound ((ha t).mono (𝓕.le t)).aestronglyMeasurable c (.of_forall (hc t))
    have h0 : Integrable (fun ω ↦ |Y (dyad T m (k + 1)) ω - Y (dyad T m k) ω
        - (P[x | 𝓕 (dyad T m (k + 1))] ω - P[x | 𝓕 (dyad T m k)] ω)|) P :=
      (((hi _).sub (hi _)).sub (integrable_condExp.sub integrable_condExp)).abs
    rw [ofReal_integral_eq_lintegral_ofReal h0 (.of_forall fun ω ↦ abs_nonneg _)]
    refine (lintegral_congr_ae ?_).le
    filter_upwards [hNe (dyad T m (k + 1)), hNe (dyad T m k)] with ω h1 h2
    rw [Real.eNorm_eq_ofReal_abs, ← h1, ← h2]
    simp only [hA, hM, min_eq_right (dyad_le T m _)]
    congr 2
    ring
  have hAv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (A · ω) univ := by
    have h1 : ∫⁻ ω, liminf (fun m ↦ V m ω) atTop ∂P ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ((lintegral_liminf_le hVm).trans
        (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_))
      obtain ⟨m, hm⟩ := hb.exists
      exact hm.trans (hVC m)
    filter_upwards [ae_lt_top (Measurable.liminf hVm) h1] with ω hω a b _ _
    -- the path is constant from `T` on
    have e : (A · ω) = (A · ω) ∘ fun t ↦ min t T := funext fun t ↦ by
      rcases le_total t T with h | h
      · rw [Function.comp_apply, min_eq_left h]
      · rw [Function.comp_apply, min_eq_right h, hAT ω t h]
    rw [e]
    exact ((eVariationOn.comp_le_of_monotoneOn (A · ω) (s := Icc 0 T) _
      (fun x _ y _ hxy ↦ min_le_min_right T hxy) fun t _ ↦ ⟨zero_le, min_le_right t T⟩).trans_lt
      ((eVariationOn_le_liminf (hAc ω).isRightContinuous T).trans_lt hω)).ne
  -- change the paths on a null set
  obtain ⟨B, hBa, hB, hAB⟩ := exists_stronglyAdapted_forall_of_ae (P := P) hAa
    (p := fun g ↦ IsCadlag g ∧ g 0 = 0 ∧ LocallyBoundedVariationOn g univ) (c := fun _ ↦ 0)
    ⟨IsCadlag.const, rfl, (monotone_const.monotoneOn univ).locallyBoundedVariationOn⟩
    (hAv.mono fun ω h ↦ ⟨hAc ω, hA0 ω, h⟩)
  have hLa : StronglyAdapted 𝓕 fun t ω ↦ Y t ω - Y 0 ω - B t ω := fun t ↦
    ((ha t).sub ((ha 0).mono (𝓕.mono zero_le))).sub (hBa t)
  have hLc (ω : Ω) : IsCadlag fun t ↦ Y t ω - Y 0 ω - B t ω :=
    ((hY ω).sub (IsCadlag.const)).sub (hB ω).1
  have hLe (t : ℝ≥0) : (fun ω ↦ Y t ω - Y 0 ω - B t ω) =ᵐ[P] M t := by
    filter_upwards [hAB] with ω h
    rw [← h t]
    simp only [hA]
    ring
  have hLm : Martingale (fun t ω ↦ Y t ω - Y 0 ω - B t ω) 𝓕 P := ⟨hLa, fun s t hst ↦
    (condExp_congr_ae (hLe t)).trans ((hMm.2 s t hst).trans (hLe s).symm)⟩
  exact ⟨ha 0, _, B, Martingale.IsLocalMartingale hLm hLc, hLa, hLc,
    fun ω ↦ by rw [show B 0 ω = 0 from (hB ω).2.1, sub_self, sub_zero],
    ⟨hBa, fun ω ↦ (hB ω).1, fun ω ↦ (hB ω).2.1, fun ω ↦ (hB ω).2.2⟩, fun t ω ↦ by ring⟩

/-- **Bounded quasimartingales are semimartingales.** Let `P` be a finite measure and let the
filtration be right-continuous and complete for `P`. Let `Y` be an adapted càdlàg process which is
bounded on each `[0, T]`. If the mean variations `∑ E|E[Y (t (k + 1)) - Y (t k) | 𝓕 (t k)]|` along
the partitions of `[0, T]` have a common bound for each `T`, then `Y` is a semimartingale. -/
theorem isSemimartingale_of_sum_integral_abs_condExp_le [IsFiniteMeasure P] [𝓕.IsComplete P]
    [𝓕.IsRightContinuous] (ha : StronglyAdapted 𝓕 Y) (hY : ∀ ω, IsCadlag (Y · ω))
    (hc : ∀ T, ∃ c, ∀ t ≤ T, ∀ ω, |Y t ω| ≤ c)
    (hC : ∀ T, ∃ C, ∀ t : ℕ → ℝ≥0, Monotone t → (∀ k, t k ≤ T) → ∀ n,
      ∑ k ∈ Finset.range n, ∫ ω, |P[Y (t (k + 1)) - Y (t k) | 𝓕 (t k)] ω| ∂P ≤ C) :
    IsSemimartingale 𝓕 P Y := by
  refine isSemimartingale_of_forall_lt ha hY
    (isLocalizingSequence_natCast 𝓕 P).toIsPreLocalizingSequence
    (Z := fun n t ω ↦ Y (min t n) ω) (fun n ↦ ?_)
    fun n ↦ .of_forall fun ω t ht ↦ by rw [min_eq_left (WithTop.coe_lt_coe.1 ht).le]
  obtain ⟨c, hc⟩ := hc n
  obtain ⟨C, hC⟩ := hC n
  refine isSemimartingale_of_sum_dyad_le (T := n) (c := max c 0) (C := C)
    (fun t ↦ (ha _).mono (𝓕.mono (min_le_left t n))) (fun ω ↦ ?_) (le_max_right _ _)
    (fun t ω ↦ (hc _ (min_le_right t n) ω).trans (le_max_left _ _))
    (fun t ω ht ↦ by rw [min_eq_right ht, min_self]) fun m ↦ ?_
  · exact (hY ω).comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right _ h)
      (continuous_id.min continuous_const)
  · simp only [min_eq_left (dyad_le (n : ℝ≥0) m _)]
    exact hC _ (monotone_dyad _ m) (dyad_le _ m) _

end MathFinLib
