/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.JumpSuperhedging
public import MathFinLib.Pricing.FTAP.Continuous.SigmaMartingaleLaw
public import MathFinLib.Probability.Analysis.RightContinuousModification
public import MathFinLib.Probability.Analysis.SubalgebraWeight
public import MathFinLib.Probability.Martingales.Semimartingale.MaximalSupermartingale
public import MathFinLib.Probability.Martingales.Semimartingale.RightContinuousFiltration

/-!
# The optional decomposition for prices with jumps

Let the prices be finitely many integrators, which may jump, and let `𝒬` be the laws which allow no
gain in the mean, supposed to exist. An adapted right-continuous process `V`, bounded below, is a
supermartingale up to `T` under every law of `𝒬` if and only if it is financed by trading and pays
out: `V = V 0 + ∫ H dS - C`, with one predictable `H` and one adapted increasing process `C`, the
same for all laws, where `V 0` has a mean under every law. There are three choices of `𝒬`:

* the **separating laws**: equivalent laws under which every admissible gain has a mean of at most
  `0`. This is the general case, and the others follow from it;
* the **local martingale laws**, if the prices less their initial values are locally bounded;
* the **σ-martingale laws**, for any prices.

The plan of the proof is that of [Kramkov1996], §5. It has three steps.

* Under a separating law admissible gains are supermartingales
  (`IsAdmissibleIntegral.supermartingale`), although the law bounds only their means at `T`. Two
  separating laws can be pasted at a time `s`: the first one up to `s`, then the conditional law of
  the second one. So by superhedging duality trading after `s` covers the increment of `V` over
  `[s, t]`, and strategies joined along a finite set of times give a wealth which increases at least
  as much as `V` between any two of these times.
* Above `V` there is a maximal common supermartingale `U = V + C`
  (`IsCommonSupermartingale.exists_isMaximalSupermartingale`).
* The wealth processes which cover `U` on finite sets of times converge to `U` in the semimartingale
  topology (`IsMaximalSupermartingale.tendstoEmery`), and limits of integrals in this topology are
  integrals.

For the σ-martingale laws the theorem uses that they are dense in the separating laws.

If `V ≥ b` on `[0, T]`, then `∫ H dS ≥ b - V 0` there. So the gain is admissible if `V 0` is bounded
above, for instance constant.

Differences from [Kramkov1996], Theorem 2.1: there the prices are locally bounded, the laws are the
equivalent local martingale laws, `𝓕 0` is trivial, `V ≥ 0`, the time set is `[0, ∞)` and the
filtration is right-continuous. Here `V 0` is random and has to have a mean under every law, `V` is
bounded below by a constant, the horizon is finite, and the filtration is only complete. The
separating laws and the σ-martingale laws are those of [DelbaenSchachermayer1998].

The filtration is complete for the probability `P`. It need not be right-continuous: the steps above
are done for the right-continuous filtration `𝓕₊`, which has the same admissible gains
(`admissibleGains_rightCont`) and the same σ-martingale laws (`sigmaMartingaleLaws_rightCont`), and
`C = V 0 + ∫ H dS - V` is known in the smaller filtration.

For a market this is
`Market.forall_supermartingale_localPricingLaws_iff_exists_optionalDecomposition`. If the prices are
continuous, it is `Market.forall_supermartingale_iff_exists_optionalDecomposition`, and then the
decomposition is unique. For prices with jumps it is not: if
`S t = N t - r t` for a Poisson process `N` with the rate `r`, then `V t = -2 r t` is
the gain `0` less `2 r t`, and it is also the gain `S t` less `N t + r t` (not proved here).

## Main definitions

* `MathFinLib.pricesAfter`: the gains of the prices after a fixed time.

## Main results

* `MathFinLib.IsAdmissibleIntegral.supermartingale`: admissible gains are supermartingales under
  every separating law.
* `MathFinLib.IsVectorIntegral.supermartingale_of_neg_le`: so is an integral with a lower bound
  which is known at the time `0` and has a mean.
* `MathFinLib.exists_isVectorIntegral_ae_eq_of_tendstoEmery`: limits of integrals in the
  semimartingale topology are integrals.
* `MathFinLib.supermartingale_of_optionalDecomposition`: a process with a decomposition is a
  supermartingale.
* `MathFinLib.forall_supermartingale_separatingLaws_iff_exists_optionalDecomposition`: the theorem
  for the separating laws.
* `MathFinLib.forall_supermartingale_localMartingaleLaws_iff_exists_optionalDecomposition`: for the
  local martingale laws of locally bounded prices.
* `MathFinLib.forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition`: for the
  σ-martingale laws.
* `MathFinLib.condExp_le_of_isVectorIntegral`: a wealth which covers a claim at a later date is at
  least the conditional mean of the claim.
* `MathFinLib.forall_condExp_le_iff_exists_hedge`: superhedging a claim from a later date.
* `MathFinLib.Market.forall_supermartingale_localPricingLaws_iff_exists_optionalDecomposition`: the
  theorem for a market.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996], Theorem 2.1 and §5, for locally bounded prices
* [H. Föllmer and Yu. M. Kabanov, *Optional decomposition and Lagrange
  multipliers*][FollmerKabanov1998], for prices which need not be locally bounded
* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], for separating laws and σ-martingale laws

## Tags

optional decomposition, supermartingale, superhedging, jumps, σ-martingale law, local martingale
law, incomplete market, JEL G11, JEL G13, MSC 60G44, MSC 60G48, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ} {s t T : ℝ≥0}
  {V X Y : ℝ≥0 → Ω → ℝ} {ξ η : Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {Q R : Measure Ω}

/-! ### Gains after a fixed time -/

/-- The gains of the prices after the time `s`: they are `0` up to `s`. -/
def pricesAfter (S : ι → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  S i t ω - S i (min s t) ω

private lemma exists_isVectorIntegral_pricesAfter (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (s : ℝ≥0)
    (j : ι) : ∃ H, IsVectorIntegral 𝓕 P S H (pricesAfter S s j) := by
  classical
  have h1 := isVectorIntegral_single hS j
  have h2 := h1.stoppedProcess (isStoppingTime_const 𝓕 s)
  rw [stoppedProcess_coe_const] at h2
  have e : pricesAfter S s j = (fun t ω ↦ S j t ω - S j 0 ω) +
      (-1 : ℝ) • fun t ω ↦ S j (min t s) ω - S j 0 ω := by
    funext t ω
    simp only [pricesAfter, min_comm s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact e ▸ ⟨_, h1.add_smul h2 (-1)⟩

omit [Fintype ι] in
private lemma isIntegrator_pricesAfter [Finite ι] (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (s : ℝ≥0)
    (j : ι) : IsIntegrator 𝓕 P (pricesAfter S s j) :=
  have := Fintype.ofFinite ι
  (exists_isVectorIntegral_pricesAfter hS s j).choose_spec.isIntegrator

/-- An integral against the prices after `s` is one against the prices, and it is `0` up to `s`. -/
private lemma isVectorIntegral_of_pricesAfter (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hY : IsVectorIntegral 𝓕 P (pricesAfter S s) H Y) :
    (∃ G, IsVectorIntegral 𝓕 P S G Y) ∧ ∀ᵐ ω ∂P, ∀ t ≤ s, Y t ω = 0 := by
  choose G hG using exists_isVectorIntegral_pricesAfter hS s
  refine ⟨⟨_, (isVectorIntegral_iff_sum_mul hS hG hY.predictable).1 hY⟩, ?_⟩
  have h1 := (isVectorIntegral_stoppedProcess_iff (isIntegrator_pricesAfter hS s)
    hY.predictable (isStoppingTime_const 𝓕 s)).2 (hY.stoppedProcess (isStoppingTime_const 𝓕 s))
  have h2 : (fun i ↦ stoppedProcess (pricesAfter S s i) fun _ ↦ (s : WithTop ℝ≥0)) = 0 := by
    funext i t ω
    rw [stoppedProcess_coe_const]
    simp [pricesAfter]
  rw [h2, stoppedProcess_coe_const] at h1
  have h3 := h1.const_smul_integrator 0
  rw [zero_smul, zero_smul] at h3
  filter_upwards [h1.ae_eq h3] with ω hω t ht
  have := hω t
  rwa [min_eq_left ht] at this

/-- The part of an integral after `s` is an integral against the prices after `s`. -/
private lemma isVectorIntegral_pricesAfter (hY : IsVectorIntegral 𝓕 P S H Y) (s : ℝ≥0) :
    IsVectorIntegral 𝓕 P (pricesAfter S s) H fun t ω ↦ Y t ω - Y (min s t) ω := by
  have h1 := (isVectorIntegral_stoppedProcess_iff hY.integrator hY.predictable
    (isStoppingTime_const 𝓕 s)).2 (hY.stoppedProcess (isStoppingTime_const 𝓕 s))
  rw [stoppedProcess_coe_const] at h1
  convert hY.add_integrator (h1.const_smul_integrator (-1)) using 1
  · funext i t ω
    simp only [pricesAfter, stoppedProcess_coe_const, min_comm s, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · funext t ω
    simp only [min_comm s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma admissibleGains_pricesAfter_subset (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (s T : ℝ≥0) :
    admissibleGains 𝓕 P (pricesAfter S s) T ⊆ admissibleGains 𝓕 P S T := by
  rintro _ ⟨a, Y, ⟨⟨H, hH⟩, hb⟩, rfl⟩
  exact ⟨a, Y, ⟨(isVectorIntegral_of_pricesAfter hS hH).1, hb⟩, rfl⟩

/-! ### Gains as supermartingales -/

private lemma integrable_and_setIntegral_sub_nonpos
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (pricesAfter S s) T)) {a : ℝ}
    (hY : IsAdmissibleIntegral 𝓕 P S T a Y) (hst : s ≤ t) (htT : t ≤ T) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) {k : ℝ} (hk : ∀ ω ∈ A, Y s ω ≤ k) :
    Integrable (A.indicator fun ω ↦ Y t ω - Y s ω) Q ∧ ∫ ω in A, (Y t ω - Y s ω) ∂Q ≤ 0 := by
  obtain ⟨H, hH⟩ := hY.exists_integrand
  obtain ⟨G, Z, hG, hZ⟩ := (isVectorIntegral_pricesAfter hH s).exists_between hst hA
  have h1 : IsAdmissibleIntegral 𝓕 P (pricesAfter S s) T (max (a + k) 0) Z := by
    refine ⟨⟨G, hG⟩, ?_⟩
    filter_upwards [hZ, hY.le] with ω h1 h2 u hu
    rw [h1, neg_le]
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      rcases le_total u s with hus | hus
      · rw [min_eq_left hus, min_eq_left (hus.trans hst), sub_self, neg_zero]
        exact le_max_right _ _
      · rw [min_eq_right hus, min_self, min_eq_left (le_min hus hst)]
        exact le_max_of_le_left (by linarith [h2 _ ((min_le_left u t).trans hu), hk ω hω])
    · rw [indicator_of_notMem hω, neg_zero]
      exact le_max_right _ _
  have h2 := hQ.2 _ h1.mem_admissibleGains
  have h3 : Z T =ᵐ[Q] A.indicator fun ω ↦ Y t ω - Y s ω := hQ.1.ac.ae_le (by
    filter_upwards [hZ] with ω h
    rw [h, min_eq_right htT, min_eq_right (hst.trans htT)]
    refine congrArg (fun f ↦ A.indicator f ω) (funext fun ω ↦ ?_)
    rw [min_eq_left hst, min_self]
    ring)
  rw [integrable_congr h3, integral_congr_ae h3, integral_indicator (𝓕.le s A hA)] at h2
  exact h2

/-- **Admissible gains are supermartingales** up to `T` under every separating law. The law bounds
only the means of the gains at `T`. -/
theorem IsAdmissibleIntegral.supermartingale {a : ℝ} (hY : IsAdmissibleIntegral 𝓕 P S T a Y)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) :
    Supermartingale (fun t ↦ Y (min t T)) 𝓕 Q := by
  have := hQ.1.isProb
  have hS := hY.exists_integrand.choose_spec.integrator
  have hQ' (s : ℝ≥0) : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (pricesAfter S s) T) :=
    ⟨hQ.1, fun g hg ↦ hQ.2 g (admissibleGains_pricesAfter_subset hS s T hg)⟩
  have hY0 : ∀ᵐ ω ∂Q, Y 0 ω = 0 := hQ.1.ac.ae_le hY.exists_integrand.choose_spec.zero_ae_eq
  have hi (t : ℝ≥0) (ht : t ≤ T) : Integrable (Y t) Q := by
    -- the start is `0` only almost surely
    let N : Set Ω := {ω | Y 0 ω ≤ 0}
    have hN : MeasurableSet[𝓕 0] N := measurableSet_le (hY.stronglyMeasurable 0).measurable
      measurable_const
    refine (integrable_and_setIntegral_sub_nonpos (hQ' 0) hY zero_le ht hN fun _ h ↦ h).1.congr ?_
    filter_upwards [hY0] with ω h
    rw [indicator_of_mem (show Y 0 ω ≤ 0 from h.le), h, sub_zero]
  refine supermartingale_of_setIntegral_le (fun t ↦ (hY.stronglyMeasurable _).mono
    (𝓕.mono (min_le_left _ _))) (fun t ↦ hi _ (min_le_right _ _)) fun s t hst A hA ↦ ?_
  rcases le_total T s with hTs | hsT
  · rw [min_eq_right hTs, min_eq_right (hTs.trans hst)]
  rw [min_eq_left hsT]
  have hsu : s ≤ min t T := le_min hst hsT
  have hD : Integrable (fun ω ↦ Y (min t T) ω - Y s ω) Q :=
    (hi _ (min_le_right _ _)).sub (hi s hsT)
  let B (k : ℕ) : Set Ω := A ∩ {ω | Y s ω ≤ k}
  have hB (k : ℕ) : MeasurableSet[𝓕 s] (B k) :=
    hA.inter (measurableSet_le (hY.stronglyMeasurable s).measurable measurable_const)
  have hBm : Monotone B := fun k l hkl ω h ↦
    ⟨h.1, (show Y s ω ≤ k from h.2).trans (Nat.cast_le.2 hkl)⟩
  have hBU : ⋃ k, B k = A := by
    rw [← inter_iUnion, inter_eq_left]
    intro ω _
    obtain ⟨k, hk⟩ := exists_nat_ge (Y s ω)
    exact mem_iUnion.2 ⟨k, hk⟩
  have h1 := tendsto_setIntegral_of_monotone (fun k ↦ 𝓕.le s _ (hB k)) hBm hD.integrableOn
  rw [hBU] at h1
  have h2 := le_of_tendsto' h1 fun k ↦ (integrable_and_setIntegral_sub_nonpos (hQ' s) hY hsu
    (min_le_right _ _) (hB k) fun _ h ↦ h.2).2
  rwa [integral_sub (hi _ (min_le_right _ _)).integrableOn (hi s hsT).integrableOn,
    sub_nonpos] at h2

/-- An integral which on `[0, T]` stays above `-ξ`, where `ξ` is known at the time `0` and has a
mean under the separating law `Q`, is a supermartingale up to `T` under `Q`. -/
theorem IsVectorIntegral.supermartingale_of_neg_le (hY : IsVectorIntegral 𝓕 P S H Y)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T))
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 0] ξ) (hξi : Integrable ξ Q)
    (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, -ξ ω ≤ Y t ω) : Supermartingale (fun t ↦ Y (min t T)) 𝓕 Q := by
  have := hQ.1.isProb
  let B (k : ℕ) : Set Ω := {ω | ξ ω ≤ k}
  have hB (k : ℕ) : MeasurableSet[𝓕 0] (B k) := measurableSet_le hξ.measurable measurable_const
  choose G Z hG hZ using fun k : ℕ ↦ hY.exists_mul_after (s := 0) (η := (B k).indicator 1)
    (stronglyMeasurable_one.indicator (hB k))
  have hZ' (k : ℕ) : ∀ᵐ ω ∂P, ∀ t, Z k t ω = (B k).indicator (Y t) ω := by
    filter_upwards [hZ k, hY.zero_ae_eq] with ω h1 h2 t
    rw [h1, min_eq_left zero_le, h2, sub_zero]
    by_cases hω : ω ∈ B k <;> simp [hω]
  have hZa (k : ℕ) : IsAdmissibleIntegral 𝓕 P S T k (Z k) := by
    refine ⟨⟨_, hG k⟩, ?_⟩
    filter_upwards [hZ' k, hb] with ω h1 h2 t ht
    rw [h1]
    by_cases hω : ω ∈ B k
    · rw [indicator_of_mem hω]
      exact (neg_le_neg (show ξ ω ≤ k from hω)).trans (h2 t ht)
    · rw [indicator_of_notMem hω]
      exact neg_nonpos.2 k.cast_nonneg
  refine supermartingale_of_lower_bounded_limits (c := 0) (Y := fun k t ↦ Z k (min t T))
    (fun t ↦ (hY.adapted _).mono (𝓕.mono (min_le_left _ _)))
    (fun k ↦ (hZa k).supermartingale hQ) (fun k ↦ ?_)
    (fun t ↦ ⟨fun ω ↦ -|ξ ω|, hξi.abs.neg, fun k ↦ ?_⟩) fun t ↦ ?_
  · refine (integral_eq_zero_of_ae ?_).le
    filter_upwards [hQ.1.ac.ae_le (hG k).zero_ae_eq] with ω h
    rw [bot_eq_zero, min_eq_left zero_le, h, Pi.zero_apply]
  · filter_upwards [hQ.1.ac.ae_le (hZ' k), hQ.1.ac.ae_le hb] with ω h1 h2
    rw [h1]
    by_cases hω : ω ∈ B k
    · rw [indicator_of_mem hω]
      exact (neg_le_neg (le_abs_self _)).trans (h2 _ (min_le_right _ _))
    · rw [indicator_of_notMem hω]
      exact neg_nonpos.2 (abs_nonneg _)
  · filter_upwards [ae_all_iff.2 fun k ↦ hQ.1.ac.ae_le (hZ' k)] with ω h
    obtain ⟨k, hk⟩ := exists_nat_ge (ξ ω)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun l hl ↦ ?_⟩)
    change _ = Z l _ ω
    rw [h l, indicator_of_mem (show ξ ω ≤ l from hk.trans (Nat.cast_le.2 hl))]

/-! ### Pasting of laws -/

/-- After `s` an admissible gain decreases in the mean under a law which separates only the gains
after `s`, against every nonnegative weight known at `s`. -/
private lemma lintegral_mul_ofReal_add_le (hR : R ∈ Payoff.separatingLaws P
      (admissibleGains 𝓕 P (pricesAfter S s) T)) {a : ℝ} (hY : IsAdmissibleIntegral 𝓕 P S T a Y)
    (hsT : s ≤ T) {g : Ω → ℝ≥0∞} (hg : Measurable[𝓕 s] g) :
    ∫⁻ ω, g ω * ENNReal.ofReal (Y T ω + a) ∂R ≤ ∫⁻ ω, g ω * ENNReal.ofReal (Y s ω + a) ∂R := by
  have := hR.1.isProb
  have hs := 𝓕.le s
  have hYm (u : ℝ≥0) : Measurable (Y u) := ((hY.stronglyMeasurable u).mono (𝓕.le u)).measurable
  have hYa (u : ℝ≥0) (hu : u ≤ T) : ∀ᵐ ω ∂R, 0 ≤ Y u ω + a := by
    filter_upwards [hR.1.ac.ae_le hY.le] with ω h
    linarith [h u hu]
  have hm (u : ℝ≥0) : Measurable fun ω ↦ ENNReal.ofReal (Y u ω + a) :=
    ((hYm u).add_const a).ennreal_ofReal
  refine lintegral_mul_le_of_forall_setLIntegral_le hs (hm T).aemeasurable (hm s).aemeasurable hg
    fun A hA ↦ ?_
  let B (k : ℕ) : Set Ω := A ∩ {ω | Y s ω ≤ k}
  have hB (k : ℕ) : MeasurableSet[𝓕 s] (B k) :=
    hA.inter (measurableSet_le (hY.stronglyMeasurable s).measurable measurable_const)
  have hBm : Monotone B := fun k l hkl ω h ↦
    ⟨h.1, (show Y s ω ≤ k from h.2).trans (Nat.cast_le.2 hkl)⟩
  have hBU : ⋃ k, B k = A := by
    rw [← inter_iUnion, inter_eq_left]
    intro ω _
    obtain ⟨k, hk⟩ := exists_nat_ge (Y s ω)
    exact mem_iUnion.2 ⟨k, hk⟩
  rw [← hBU, setLIntegral_iUnion_of_directed _ hBm.directed_le,
    setLIntegral_iUnion_of_directed _ hBm.directed_le]
  refine iSup_mono fun k ↦ ?_
  have h1 := integrable_and_setIntegral_sub_nonpos hR hY hsT le_rfl (hB k) fun _ h ↦ h.2
  have h2 : IntegrableOn (fun ω ↦ Y s ω + a) (B k) R := by
    refine .of_bound (measure_lt_top _ _) ((hYm s).add_const a).aestronglyMeasurable
      (max (k + a) 0) ?_
    filter_upwards [ae_restrict_mem (hs _ (hB k)), ae_restrict_of_ae (hYa s hsT)] with ω h3 h4
    rw [Real.norm_of_nonneg h4]
    exact le_max_of_le_left (by linarith [show Y s ω ≤ k from h3.2])
  have h3 : IntegrableOn (fun ω ↦ Y T ω - Y s ω) (B k) R :=
    (integrable_indicator_iff (hs _ (hB k))).1 h1.1
  have h4 : IntegrableOn (fun ω ↦ Y T ω + a) (B k) R :=
    (h3.add h2).congr (.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (ae_restrict_of_ae (hYa T le_rfl)),
    ← ofReal_integral_eq_lintegral_ofReal h2 (ae_restrict_of_ae (hYa s hsT))]
  refine ENNReal.ofReal_le_ofReal (sub_nonpos.1 ?_)
  rw [← integral_sub h4 h2]
  simpa only [add_sub_add_right_eq_sub] using h1.2

/-- **Pasting of two laws at the time `s`.** Let `Q` separate the gains, and let `R` separate those
after `s`. Then some density `Z` known at `s` turns `R` into a law which separates all gains. (It
is the law `Q` up to `s`, followed by the conditional law of `R`.) -/
private lemma exists_pastedLaw (hsT : s ≤ T)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T))
    (hR : R ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (pricesAfter S s) T)) :
    ∃ Z : Ω → ℝ≥0∞, Measurable[𝓕 s] Z ∧ (∀ᵐ ω ∂R, Z ω ≠ 0 ∧ Z ω ≠ ∞) ∧
      (∀ A, MeasurableSet[𝓕 s] A → R.withDensity Z A = Q A) ∧
      R.withDensity Z ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T) := by
  have := hQ.1.isProb
  have := hR.1.isProb
  have hs := 𝓕.le s
  set μ := Q.trim hs with hμ
  set ν := R.trim hs with hν
  have hμν : μ ≪ ν := (hQ.1.ac.trans hR.1.ac').trim hs
  have hνμ : ν ≪ μ := (hR.1.ac.trans hQ.1.ac').trim hs
  set Z := @Measure.rnDeriv Ω (𝓕 s) μ ν with hZdef
  have hZ : Measurable[𝓕 s] Z := Measure.measurable_rnDeriv μ ν
  have hZm : Measurable Z := hZ.mono hs le_rfl
  have hwd : ν.withDensity Z = μ := Measure.withDensity_rnDeriv_eq μ ν hμν
  have hZ0 : ∀ᵐ ω ∂R, Z ω ≠ 0 ∧ Z ω ≠ ∞ := by
    refine ae_of_ae_trim hs ?_
    filter_upwards [hνμ.ae_le (Measure.rnDeriv_pos hμν), Measure.rnDeriv_lt_top μ ν] with ω h1 h2
    exact ⟨h1.ne', h2.ne⟩
  -- on events known at `s` the new law is `Q`
  have hRQ (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) : R.withDensity Z A = Q A := by
    rw [withDensity_apply _ (hs A hA), ← lintegral_indicator (hs A hA),
      ← lintegral_trim hs (hZ.indicator hA), lintegral_indicator hA, ← withDensity_apply _ hA,
      hwd, trim_measurableSet_eq hs hA]
  have hprob : IsProbabilityMeasure (R.withDensity Z) :=
    ⟨by rw [hRQ univ MeasurableSet.univ, measure_univ]⟩
  have hSR : R.withDensity Z ≪ R := withDensity_absolutelyContinuous R Z
  have hRS : R ≪ R.withDensity Z :=
    withDensity_absolutelyContinuous' hZm.aemeasurable (hZ0.mono fun _ h ↦ h.1)
  refine ⟨Z, hZ, hZ0, hRQ, ⟨hprob, hSR.trans hR.1.ac, hR.1.ac'.trans hRS⟩, ?_⟩
  rintro _ ⟨a, Y, hY, rfl⟩
  have hYm (u : ℝ≥0) : Measurable (Y u) := ((hY.stronglyMeasurable u).mono (𝓕.le u)).measurable
  have hm (u : ℝ≥0) : Measurable fun ω ↦ ENNReal.ofReal (Y u ω + a) :=
    ((hYm u).add_const a).ennreal_ofReal
  have hwm (u : ℝ≥0) : ∫⁻ ω, ENNReal.ofReal (Y u ω + a) ∂(R.withDensity Z) =
      ∫⁻ ω, Z ω * ENNReal.ofReal (Y u ω + a) ∂R :=
    lintegral_withDensity_eq_lintegral_mul R hZm (hm u)
  have hYQ := hY.supermartingale hQ
  have hYs : Integrable (Y s) Q := by simpa only [min_eq_left hsT] using hYQ.integrable s
  have h0 : 0 ≤ a := by
    obtain ⟨ω, h1, h2⟩ := (hY.le.and hY.exists_integrand.choose_spec.zero_ae_eq).exists
    simpa [h2] using h1 0 zero_le
  -- the gain up to `s`
  have h1 : ∫⁻ ω, ENNReal.ofReal (Y s ω + a) ∂(R.withDensity Z) ≤ ENNReal.ofReal a := by
    have h2 : ∫⁻ ω, ENNReal.ofReal (Y s ω + a) ∂(R.withDensity Z) =
        ∫⁻ ω, ENNReal.ofReal (Y s ω + a) ∂Q := by
      have hsm : Measurable[𝓕 s] fun ω ↦ ENNReal.ofReal (Y s ω + a) :=
        ((hY.stronglyMeasurable s).measurable.add_const a).ennreal_ofReal
      rw [← lintegral_trim hs hsm, ← lintegral_trim hs hsm]
      exact congrArg (fun μ ↦ @lintegral Ω (𝓕 s) μ _) (@Measure.ext _ (𝓕 s) _ _ fun A hA ↦ by
        rw [trim_measurableSet_eq hs hA, trim_measurableSet_eq hs hA, hRQ A hA])
    rw [h2, lintegral_ofReal_le_iff ((hYm s).add_const a).aemeasurable _ h0]
    · refine ⟨hYs.add (integrable_const a), ?_⟩
      have h3 := hYQ.setIntegral_le (zero_le (a := s)) MeasurableSet.univ
      simp only [setIntegral_univ, min_eq_left hsT, min_eq_left (zero_le (a := T))] at h3
      rw [integral_add hYs (integrable_const a), integral_const, probReal_univ, one_smul]
      have h4 : ∫ ω, Y 0 ω ∂Q = 0 := integral_eq_zero_of_ae
        (hQ.1.ac.ae_le hY.exists_integrand.choose_spec.zero_ae_eq)
      linarith
    · filter_upwards [hQ.1.ac.ae_le hY.le] with ω h
      change 0 ≤ _
      linarith [h s hsT]
  -- the gain after `s`
  have h2 := (lintegral_mul_ofReal_add_le hR hY hsT hZ).trans_eq (hwm s).symm
  rw [← hwm] at h2
  have h3 := (lintegral_ofReal_le_iff ((hYm T).add_const a).aemeasurable (by
    filter_upwards [(hSR.trans hR.1.ac).ae_le hY.le] with ω h
    change 0 ≤ _
    linarith [h T le_rfl]) h0).1 (h2.trans h1)
  have h4 : Integrable (Y T) (R.withDensity Z) :=
    (h3.1.sub (integrable_const a)).congr (.of_forall fun ω ↦ add_sub_cancel_right _ _)
  refine ⟨h4, ?_⟩
  have h5 := h3.2
  rw [integral_add h4 (integrable_const a), integral_const, probReal_univ, one_smul] at h5
  linarith

/-! ### The hedge over one period -/

/-- Let `ξ ≥ 0` be known at `s`, and let `η ≥ 0` have at most the mean of `ξ` on every event known
at `s`, under every separating law. Then `(η - ξ) / (1 + ξ)` has a mean, and it is not positive,
under every law which separates only the gains after `s`. -/
private lemma integral_div_nonpos (hsT : s ≤ T)
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hξ : StronglyMeasurable[𝓕 s] ξ) (hη : Measurable η) (hξ0 : 0 ≤ᵐ[P] ξ) (hη0 : 0 ≤ᵐ[P] η)
    (h : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), ∀ A, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ENNReal.ofReal (η ω) ∂Q ≤ ∫⁻ ω in A, ENNReal.ofReal (ξ ω) ∂Q)
    (hR : R ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (pricesAfter S s) T)) :
    Integrable (fun ω ↦ (η ω - ξ ω) / (1 + ξ ω)) R ∧ ∫ ω, (η ω - ξ ω) / (1 + ξ ω) ∂R ≤ 0 := by
  obtain ⟨Q, hQ⟩ := hne
  have := hR.1.isProb
  obtain ⟨Z, hZ, hZ0, -, hZQ⟩ := exists_pastedLaw hsT hQ hR
  have hξm : Measurable ξ := (hξ.mono (𝓕.le s)).measurable
  have hZm : Measurable Z := hZ.mono (𝓕.le s) le_rfl
  have hξR := hR.1.ac.ae_le hξ0
  set g : Ω → ℝ≥0∞ := fun ω ↦ (Z ω * ENNReal.ofReal (1 + ξ ω))⁻¹ with hgdef
  have hgm : Measurable[𝓕 s] g := (hZ.mul (hξ.measurable.const_add 1).ennreal_ofReal).inv
  have h1 := lintegral_mul_le_of_forall_setLIntegral_le (𝓕.le s) hη.ennreal_ofReal.aemeasurable
    hξm.ennreal_ofReal.aemeasurable hgm (h _ hZQ)
  have h2 {u : Ω → ℝ} (hu : Measurable u) :
      ∫⁻ ω, g ω * ENNReal.ofReal (u ω) ∂(R.withDensity Z) =
        ∫⁻ ω, ENNReal.ofReal (u ω / (1 + ξ ω)) ∂R := by
    refine (lintegral_withDensity_eq_lintegral_mul R hZm
      ((hgm.mono (𝓕.le s) le_rfl).mul hu.ennreal_ofReal)).trans (lintegral_congr_ae ?_)
    filter_upwards [hZ0, hξR] with ω h3 h4
    have h4' : 0 < 1 + ξ ω := by linarith [show 0 ≤ ξ ω from h4]
    simp only [hgdef, Pi.mul_apply]
    rw [ENNReal.mul_inv (.inl h3.1) (.inl h3.2), ENNReal.ofReal_div_of_pos h4',
      ENNReal.div_eq_inv_mul, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel h3.1 h3.2, one_mul]
  rw [h2 hη, h2 hξm] at h1
  have h3 {u : Ω → ℝ} (hu : 0 ≤ᵐ[P] u) : 0 ≤ᵐ[R] fun ω ↦ u ω / (1 + ξ ω) := by
    filter_upwards [hξR, hR.1.ac.ae_le hu] with ω h4 h5
    exact div_nonneg h5 (add_nonneg zero_le_one h4)
  have h4 : ∫⁻ ω, ENNReal.ofReal (ξ ω / (1 + ξ ω)) ∂R ≤ 1 := by
    refine (lintegral_mono_ae (g := fun _ ↦ 1) ?_).trans (by simp)
    filter_upwards [hξR] with ω h4
    exact ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ (by linarith)
      (add_nonneg zero_le_one h4))
  have hm {u : Ω → ℝ} (hu : Measurable u) : AEStronglyMeasurable (fun ω ↦ u ω / (1 + ξ ω)) R :=
    (hu.div (hξm.const_add 1)).aestronglyMeasurable
  have h5 {u : Ω → ℝ} (hu : Measurable u) (hu0 : 0 ≤ᵐ[P] u)
      (h : ∫⁻ ω, ENNReal.ofReal (u ω / (1 + ξ ω)) ∂R ≤ 1) :
      Integrable (fun ω ↦ u ω / (1 + ξ ω)) R :=
    ⟨hm hu, (hasFiniteIntegral_iff_ofReal (h3 hu0)).2 (h.trans_lt ENNReal.one_lt_top)⟩
  have h6 := h5 hξm hξ0 h4
  have h7 := h5 hη hη0 (h1.trans h4)
  simp only [sub_div]
  refine ⟨h7.sub h6, ?_⟩
  rw [integral_sub h7 h6, sub_nonpos, integral_eq_lintegral_of_nonneg_ae (h3 hη0) (hm hη),
    integral_eq_lintegral_of_nonneg_ae (h3 hξ0) (hm hξm)]
  exact ENNReal.toReal_mono (h4.trans_lt ENNReal.one_lt_top).ne h1

/-- **The hedge over one period, with a random initial capital.** Let `ξ ≥ 0` be known at `s` and
`η ≥ 0` at `t`, and let the mean of `η` on every event known at `s` be at most that of `ξ`, under
every separating law. Then some integral is `0` up to `s`, covers `η - ξ` at `t`, and together with
`ξ` never becomes negative on `[0, T]`. -/
private lemma exists_hedge (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (hst : s ≤ t) (htT : t ≤ T)
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hξ : StronglyMeasurable[𝓕 s] ξ) (hη : StronglyMeasurable[𝓕 t] η) (hξ0 : 0 ≤ᵐ[P] ξ)
    (hη0 : 0 ≤ᵐ[P] η)
    (h : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), ∀ A, MeasurableSet[𝓕 s] A →
      ∫⁻ ω in A, ENNReal.ofReal (η ω) ∂Q ≤ ∫⁻ ω in A, ENNReal.ofReal (ξ ω) ∂Q) :
    ∃ H N, IsVectorIntegral 𝓕 P S H N ∧ (∀ᵐ ω ∂P, ∀ u ≤ s, N u ω = 0) ∧
      (∀ᵐ ω ∂P, η ω - ξ ω ≤ N t ω) ∧ ∀ᵐ ω ∂P, ∀ u ≤ T, 0 ≤ ξ ω + N u ω := by
  have hsT := hst.trans htT
  obtain ⟨Q, hQ⟩ := hne
  have hS' := isIntegrator_pricesAfter hS s
  have hQ' : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P (pricesAfter S s) T) :=
    ⟨hQ.1, fun g hg ↦ hQ.2 g (admissibleGains_pricesAfter_subset hS s T hg)⟩
  have hηm : Measurable η := (hη.mono (𝓕.le t)).measurable
  let W : Ω → ℝ := fun ω ↦ (η ω - ξ ω) / (1 + ξ ω)
  have hW : StronglyMeasurable[𝓕 t] W :=
    ((hη.measurable.sub (hξ.measurable.mono (𝓕.mono hst) le_rfl)).div
      ((hξ.measurable.mono (𝓕.mono hst) le_rfl).const_add 1)).stronglyMeasurable
  have hWb : ∀ᵐ ω ∂P, -ξ ω / (1 + ξ ω) ≤ W ω := by
    filter_upwards [hξ0, hη0] with ω (h1 : 0 ≤ ξ ω) (h2 : 0 ≤ η ω)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hWb' : ∀ᵐ ω ∂P, -1 ≤ W ω := by
    filter_upwards [hWb, hξ0] with ω h1 (h2 : 0 ≤ ξ ω)
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨g, ⟨a, Y, hY, rfl⟩, hWY⟩ := (exists_le_add_admissibleGain_iff_separatingLaws hS' ⟨Q, hQ'⟩
    (hW.mono (𝓕.le t)).aestronglyMeasurable hWb' 0).2 fun R hR ↦
      integral_div_nonpos hsT ⟨Q, hQ⟩ hξ hηm hξ0 hη0 h hR
  simp only [zero_add] at hWY
  have := hQ.1.isProb
  obtain ⟨H, hH⟩ := hY.exists_integrand
  obtain ⟨⟨G, hG⟩, hY0⟩ := isVectorIntegral_of_pricesAfter hS hH
  have hYQ := hY.supermartingale hQ'
  have hWi := (integral_div_nonpos hsT ⟨Q, hQ⟩ hξ hηm hξ0 hη0 h hQ').1
  have hYT : ∀ᵐ ω ∂Q, W ω ≤ Y (min T T) ω := by
    rw [min_self]
    exact hQ.1.ac.ae_le hWY
  have h1 : ∀ᵐ ω ∂P, W ω ≤ Y t ω := by
    have := hYQ.ae_le_of_ae_le htT hW hWi hYT
    rw [min_eq_left htT] at this
    exact hQ.1.ac'.ae_le this
  -- the losses are at most `ξ / (1 + ξ)`
  have hUm : StronglyMeasurable[𝓕 s] fun ω ↦ -ξ ω / (1 + ξ ω) :=
    (hξ.measurable.neg.div (hξ.measurable.const_add 1)).stronglyMeasurable
  have hUi : Integrable (fun ω ↦ -ξ ω / (1 + ξ ω)) Q := by
    refine .of_bound (hUm.mono (𝓕.le s)).aestronglyMeasurable 1 ?_
    filter_upwards [hQ.1.ac.ae_le hξ0] with ω (h3 : 0 ≤ ξ ω)
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg h3, abs_of_nonneg (by linarith)]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have h2 (u : ℝ≥0) (hsu : s ≤ u) (huT : u ≤ T) :
      ∀ᵐ ω ∂P, -ξ ω / (1 + ξ ω) ≤ Y u ω := by
    have h3 : ∀ᵐ ω ∂Q, -ξ ω / (1 + ξ ω) ≤ W ω := hQ.1.ac.ae_le hWb
    have := hYQ.ae_le_of_ae_le huT (hUm.mono (𝓕.mono hsu)) hUi
      (EventuallyLE.trans h3 hYT)
    rw [min_eq_left huT] at this
    exact hQ.1.ac'.ae_le this
  have h4 : ∀ᵐ ω ∂P, ∀ u ∈ Icc s T, -ξ ω / (1 + ξ ω) ≤ Y u ω :=
    ae_forall_mem_le_of_isRightContinuousOn
      (X := fun _ ω ↦ -ξ ω / (1 + ξ ω)) (.of_forall fun _ _ _ ↦ continuousWithinAt_const)
      (.of_forall fun ω ↦ (hH.cadlag ω).isRightContinuous.isRightContinuousOn)
      fun u hu ↦ h2 u hu.1 hu.2
  obtain ⟨K, N, hN, hNY⟩ := hG.exists_mul_after (s := s) (η := fun ω ↦ 1 + ξ ω)
    (stronglyMeasurable_const.add hξ)
  have hNY' : ∀ᵐ ω ∂P, ∀ u, N u ω = (1 + ξ ω) * Y u ω := by
    filter_upwards [hNY, hY0] with ω h5 h6 u
    rw [h5, h6 _ (min_le_left _ _), sub_zero]
  refine ⟨K, N, hN, ?_, ?_, ?_⟩
  · filter_upwards [hNY', hY0] with ω h5 h6 u hu
    rw [h5, h6 u hu, mul_zero]
  · filter_upwards [hNY', h1, hξ0] with ω h5 h6 (h7 : 0 ≤ ξ ω)
    have h8 := (div_le_iff₀ (by linarith)).1 h6
    rw [h5]
    linarith
  · filter_upwards [hNY', hY0, h4, hξ0] with ω h5 h6 h7 (h8 : 0 ≤ ξ ω) u hu
    rw [h5]
    rcases le_total u s with hus | hsu
    · rw [h6 u hus, mul_zero, add_zero]
      exact h8
    · have h9 := (div_le_iff₀ (by linarith)).1 (h7 u ⟨hsu, hu⟩)
      linarith

/-! ### Hedges on finite sets of times -/

/-- **The hedge on a finite set of times.** Some integral `X` rises between any two times of `E` at
least as much as `V`, and `V 0 + X` is nonnegative on `[0, T]`. -/
private lemma exists_hedge_finset (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hV : IsCommonSupermartingale 𝓕 (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) T V)
    (h0 : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ V t ω) (E : Finset ℝ≥0) (hE : ∀ t ∈ E, t ≤ T) :
    ∃ H X, IsVectorIntegral 𝓕 P S H X ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ V 0 ω + X t ω) ∧
      ∀ᵐ ω ∂P, ∀ a ∈ insert 0 E, ∀ b ∈ insert 0 E, a ≤ b → V b ω - V a ω ≤ X b ω - X a ω := by
  induction E using Finset.induction_on_max with
  | empty =>
    obtain ⟨H, hH⟩ := (isAdmissibleIntegral_zero hS T).exists_integrand
    refine ⟨H, 0, hH, ?_, .of_forall fun ω a ha b hb _ ↦ ?_⟩
    · filter_upwards [h0] with ω h t _
      simpa using h 0 zero_le
    · simp only [insert_empty_eq, Finset.mem_singleton] at ha hb
      simp [ha, hb]
  | insert c E hc ih =>
    obtain ⟨H, X, hX, hX0, hXE⟩ := ih fun t ht ↦ hE t (Finset.mem_insert_of_mem ht)
    set s := (insert 0 E).max' (Finset.insert_nonempty _ _) with hs
    have hsE : s ∈ insert 0 E := Finset.max'_mem _ _
    have hsm (a : ℝ≥0) (ha : a ∈ insert 0 E) : a ≤ s := Finset.le_max' _ _ ha
    have hcT := hE c (Finset.mem_insert_self _ _)
    have hsc : s ≤ c := by
      rcases Finset.mem_insert.1 hsE with h | h
      · rw [h]; exact zero_le
      · exact (hc s h).le
    have hsT := hsc.trans hcT
    have hVs (u : ℝ≥0) (hu : u ≤ T) : StronglyMeasurable[𝓕 u] (V u) := by
      simpa only [min_eq_left hu] using (hV _ hne.some_mem).stronglyMeasurable u
    obtain ⟨G, N, hN, hN0, hNc, hNV⟩ := exists_hedge hS hsc hcT hne (hVs s hsT) (hVs c hcT)
      (h0.mono fun _ h ↦ h s hsT) (h0.mono fun _ h ↦ h c hcT) fun Q hQ A hA ↦ by
        have := hQ.1.isProb
        have hVi (u : ℝ≥0) (hu : u ≤ T) : Integrable (V u) Q := by
          simpa only [min_eq_left hu] using (hV _ hQ).integrable u
        have hV0 (u : ℝ≥0) (hu : u ≤ T) : 0 ≤ᵐ[Q] V u :=
          hQ.1.ac.ae_le (h0.mono fun _ h ↦ h u hu)
        rw [← ofReal_integral_eq_lintegral_ofReal (hVi c hcT).integrableOn
          (ae_restrict_of_ae (hV0 c hcT)), ← ofReal_integral_eq_lintegral_ofReal
          (hVi s hsT).integrableOn (ae_restrict_of_ae (hV0 s hsT))]
        have h2 := (hV _ hQ).setIntegral_le hsc hA
        simp only [min_eq_left hcT, min_eq_left hsT] at h2
        exact ENNReal.ofReal_le_ofReal h2
    have hXs := hX.stoppedProcess (isStoppingTime_const 𝓕 s)
    rw [stoppedProcess_coe_const] at hXs
    refine ⟨_, _, hXs.add_smul hN 1, ?_, ?_⟩
    · filter_upwards [hX0, hN0, hNV, hXE, hX.zero_ae_eq] with ω h1 h2 h3 h4 h5 t ht
      simp only [Pi.add_apply, one_smul]
      rcases le_total t s with hts | hst
      · rw [min_eq_left hts, h2 t hts, add_zero]
        exact h1 t ht
      · have h6 := h4 0 (Finset.mem_insert_self _ _) s hsE zero_le
        rw [min_eq_right hst]
        linarith [h3 t ht]
    · filter_upwards [hN0, hNc, hXE] with ω h2 h3 h4 a ha b hb hab
      simp only [Pi.add_apply, one_smul]
      rcases hab.eq_or_lt with rfl | hab
      · simp
      have hbc : b ≤ c := by
        rcases Finset.mem_insert.1 (Finset.insert_comm 0 c E ▸ hb) with h | h
        · exact h.le
        · exact (hsm b h).trans hsc
      have ha' : a ∈ insert 0 E := by
        rcases Finset.mem_insert.1 (Finset.insert_comm 0 c E ▸ ha) with h | h
        · exact absurd (h ▸ hab) hbc.not_gt
        · exact h
      have has := hsm a ha'
      rw [min_eq_left has, h2 a has, add_zero]
      rcases Finset.mem_insert.1 (Finset.insert_comm 0 c E ▸ hb) with rfl | h
      · rw [min_eq_right hsc]
        linarith [h4 a ha' s hsE has]
      · rw [min_eq_left (hsm b h), h2 b (hsm b h), add_zero]
        exact h4 a ha' b h hab.le

/-! ### The decomposition -/

/-- The limit of integrals in the Émery topology is indistinguishable from an integral. The paths of
the limit need not be càdlàg, and it need not be adapted. -/
theorem exists_isVectorIntegral_ae_eq_of_tendstoEmery {Yn : ℕ → ℝ≥0 → Ω → ℝ}
    (hYn : ∀ n, ∃ H, IsVectorIntegral 𝓕 P S H (Yn n)) (h : TendstoEmery 𝓕 P Yn atTop X) :
    ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨H, Y, hY, h1⟩ := exists_isVectorIntegral_tendstoEmery_of_cauchy hYn fun T ε hε ↦ by
    have h2 := (h T (ε / 2) (ENNReal.half_pos hε.ne')).1
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (h2.eventually (ge_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have e : Yn k - Yn l = (Yn k - X) + (X - Yn l) := (sub_add_sub_cancel _ _ _).symm
    rw [e]
    refine (emerySup_add_le T ε _ _).trans ?_
    rw [emerySup_sub_comm T (ε / 2) X]
    exact (add_le_add (hN k hk) (hN l hl)).trans_eq (ENNReal.add_halves ε)
  exact ⟨H, Y, hY, h.ae_eq h1⟩

/-- The decomposition of a nonnegative process, for a right-continuous filtration. -/
private lemma exists_decomposition_of_isRightContinuous [𝓕.IsRightContinuous]
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (ha : StronglyAdapted 𝓕 V) (hr : ∀ ω, IsRightContinuous (V · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ V t ω)
    (hV : IsCommonSupermartingale 𝓕 (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) T V) :
    ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
      IsCadlagIncreasing 𝓕 C ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω := by
  set 𝒬 := Payoff.separatingLaws P (admissibleGains 𝓕 P S T) with h𝒬
  have h𝒬P : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q := fun Q hQ ↦ hQ.1
  obtain ⟨C, hC, hmax⟩ := hV.exists_isMaximalSupermartingale h𝒬P hne ha hr h0
  set U := V + C with hU
  have hUa : StronglyAdapted 𝓕 U := fun t ↦ (ha t).add (hC.adapted t)
  have hUr (ω : Ω) : IsRightContinuous (U · ω) := fun t ↦
    (hr ω t).add (hC.rightContinuous ω t)
  have hU0 : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ U t ω := by
    filter_upwards [h0] with ω h t ht
    exact add_nonneg (h t ht) ((hC.zero ω).symm.trans_le (hC.mono ω zero_le))
  obtain ⟨E, hE⟩ := exists_isTimeExhaustion T
  choose H X hX hX0 hXE using fun n ↦ exists_hedge_finset hS hne hmax.1 hU0 (E n) (hE.le n)
  have h1 := hmax.tendstoEmery h𝒬P hne hUa hUr hU0 hE (U := fun n t ω ↦ U 0 ω + X n t ω)
    (fun n Q hQ ↦ ?_) (fun n t ↦ ((hUa 0).mono (𝓕.mono zero_le)).add ((hX n).adapted t))
    (fun n ω t ↦ continuousWithinAt_const.add (((hX n).cadlag ω).isRightContinuous t))
    (fun n ↦ ?_) hX0 fun n ↦ ?_
  · -- the hedges start in `0`, and their limit is `U - U 0`
    obtain ⟨G, Y, hY, hUY⟩ := exists_isVectorIntegral_ae_eq_of_tendstoEmery (S := S)
      (X := fun t ω ↦ U (min t T) ω - U 0 ω)
      (Yn := fun n ↦ stoppedProcess (X n) fun _ ↦ (T : WithTop ℝ≥0))
      (fun n ↦ ⟨_, (hX n).stoppedProcess (isStoppingTime_const 𝓕 T)⟩) (by
        refine h1.sub_initial.congr (fun n ↦ ?_) (.of_forall fun ω t ↦ by
          rw [min_eq_left zero_le])
        filter_upwards [(hX n).zero_ae_eq] with ω h2 t
        rw [stoppedProcess_coe_const, min_eq_left zero_le, h2, add_zero]
        exact add_sub_cancel_left _ _)
    refine ⟨G, Y, C, hY, hC, ?_⟩
    filter_upwards [hUY] with ω h2 t ht
    have h3 := h2 t
    rw [min_eq_left ht] at h3
    have h4 : V t ω + C t ω - (V 0 ω + C 0 ω) = Y t ω := h3
    rw [hC.zero ω] at h4
    linarith
  · -- the hedges are supermartingales under all separating laws
    have := hQ.1.isProb
    have hUi : Integrable (U 0) Q := by
      simpa only [min_eq_left zero_le] using (hmax.1 Q hQ).integrable 0
    exact (martingale_const_fun 𝓕 Q (hUa 0) hUi).supermartingale.add
      ((hX n).supermartingale_of_neg_le hQ (hUa 0) hUi (by
        filter_upwards [hX0 n] with ω h t ht
        linarith [h t ht]))
  · filter_upwards [(hX n).zero_ae_eq] with ω h
    rw [h, add_zero]
  · filter_upwards [hXE n] with ω h a ha b hb hab
    rw [add_sub_add_left_eq_sub]
    exact h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab

/-- The decomposition of a nonnegative process. -/
private lemma exists_decomposition_of_nonneg
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (ha : StronglyAdapted 𝓕 V) (hr : ∀ ω, IsRightContinuous (V · ω))
    (h0 : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ V t ω)
    (hV : IsCommonSupermartingale 𝓕 (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) T V) :
    ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
      IsCadlagIncreasing 𝓕 C ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω := by
  have : 𝓕₊.IsComplete P := isComplete_rightCont
  have hSa (i : ι) := (hS i).adapted
  have hmin {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) : IsRightContinuous fun t ↦ f (min t T) :=
    hf.comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
      (continuous_id.min continuous_const)
  rw [← admissibleGains_rightCont hSa] at hne hV
  obtain ⟨H, Y, C, hY, hC, h1⟩ := exists_decomposition_of_isRightContinuous (𝓕 := 𝓕₊)
    (fun i ↦ (hS i).rightCont) hne
    (fun t ↦ (ha t).mono (𝓕.le_rightCont t)) hr h0 fun Q hQ ↦ by
      have := hQ.1.isProb
      exact (hV Q hQ).rightCont (fun ω ↦ hmin (hr ω)) (b := 0) fun t ↦
        hQ.1.ac.ae_le (h0.mono fun ω h ↦ h _ (min_le_right _ _))
  have hY' := hY.of_rightCont hSa
  -- the withdrawals are `V 0 + Y - V`, so they are known in `𝓕`
  refine ⟨_, Y, fun t ω ↦ C (min t T) ω, hY', ⟨fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun ω s t hst ↦
    hC.mono ω (min_le_min_right T hst)⟩, ?_⟩
  · refine stronglyMeasurable_congr_of_isComplete (P := P) (f := fun ω ↦
      V 0 ω + Y (min t T) ω - V (min t T) ω)
      ((((ha 0).mono (𝓕.mono zero_le)).add ((hY'.adapted _).mono (𝓕.mono (min_le_left t T)))).sub
        ((ha _).mono (𝓕.mono (min_le_left t T)))) ?_
    filter_upwards [h1] with ω h
    linarith [h _ (min_le_right t T)]
  · exact hmin (hC.rightContinuous ω)
  · rw [min_eq_left zero_le, hC.zero]
  · filter_upwards [h1] with ω h t ht
    rw [min_eq_left ht, h t ht]

/-- **A process with a decomposition is a supermartingale.** Let `V` be adapted, and on `[0, T]`
bounded below and equal to `V 0 + Y - C`, where `Y` is an integral against the prices and `C` is an
increasing process. Then `V` is a supermartingale up to `T` under every separating law under which
`V 0` has a mean. -/
theorem supermartingale_of_optionalDecomposition {C : ℝ≥0 → Ω → ℝ}
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) (ha : StronglyAdapted 𝓕 V)
    {b : ℝ} (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, b ≤ V t ω) (hi : Integrable (V 0) Q)
    (hY : IsVectorIntegral 𝓕 P S H Y) (hC : IsCadlagIncreasing 𝓕 C)
    (h1 : ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω) :
    Supermartingale (fun t ↦ V (min t T)) 𝓕 Q := by
  have := hQ.1.isProb
  have h2 := hY.supermartingale_of_neg_le hQ ((ha 0).sub stronglyMeasurable_const)
    (hi.sub (integrable_const b)) (by
      filter_upwards [h1, hb] with ω h2 h3 t ht
      have h4 : C 0 ω ≤ C t ω := hC.mono ω zero_le
      rw [hC.zero ω] at h4
      simp only [Pi.sub_apply]
      linarith [h2 t ht, h3 t ht])
  have hle {s t : ℝ≥0} (hst : s ≤ t) :
      ∀ᵐ ω ∂Q, V (min t T) ω ≤ V (min s T) ω + (Y (min t T) ω - Y (min s T) ω) := by
    filter_upwards [hQ.1.ac.ae_le h1] with ω h3
    have h4 : C (min s T) ω ≤ C (min t T) ω := hC.mono ω (min_le_min_right T hst)
    linarith [h3 _ (min_le_right s T), h3 _ (min_le_right t T)]
  have hVi (t : ℝ≥0) : Integrable (V (min t T)) Q := by
    refine integrable_of_le_of_le ((ha _).mono (𝓕.le _)).aestronglyMeasurable (g₁ := fun _ ↦ b)
      (g₂ := fun ω ↦ V (min 0 T) ω + (Y (min t T) ω - Y (min 0 T) ω)) ?_ (hle zero_le)
      (integrable_const b) ?_
    · filter_upwards [hQ.1.ac.ae_le hb] with ω h using h _ (min_le_right _ _)
    · refine Integrable.add ?_ ((h2.integrable t).sub (h2.integrable 0))
      simpa only [min_eq_left zero_le] using hi
  refine supermartingale_of_setIntegral_le (fun t ↦ (ha _).mono (𝓕.mono (min_le_left _ _)))
    hVi fun s t hst A hA ↦ ?_
  have h3 := h2.setIntegral_le hst hA
  have hYi (t : ℝ≥0) : IntegrableOn (Y (min t T)) A Q := (h2.integrable t).integrableOn
  calc ∫ ω in A, V (min t T) ω ∂Q
      ≤ ∫ ω in A, (V (min s T) ω + (Y (min t T) ω - Y (min s T) ω)) ∂Q :=
        setIntegral_mono_ae (hVi t).integrableOn
          ((hVi s).integrableOn.add ((hYi t).sub (hYi s))) (hle hst)
    _ = ∫ ω in A, V (min s T) ω ∂Q +
          (∫ ω in A, Y (min t T) ω ∂Q - ∫ ω in A, Y (min s T) ω ∂Q) := by
        rw [← integral_sub (hYi t) (hYi s)]
        exact integral_add (hVi s).integrableOn ((hYi t).sub (hYi s))
    _ ≤ ∫ ω in A, V (min s T) ω ∂Q := by linarith

/-- **The optional decomposition for prices with jumps.** Let the filtration be complete, let the
finitely many prices be integrators, and suppose that there is a separating law. Let `V` be adapted,
right-continuous, and almost surely bounded below at each time of `[0, T]`. Then `V` is a
supermartingale up to `T` under every separating law if and only if `V 0` has a mean under every one
of them and `V = V 0 + Y - C` on `[0, T]`, where `Y` is an integral against the prices and `C` is an
increasing process. The gain satisfies `Y t ≥ b - V 0` on `[0, T]`. It is admissible if `V 0` is
bounded above, for instance constant. -/
theorem forall_supermartingale_separatingLaws_iff_exists_optionalDecomposition
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (ha : StronglyAdapted 𝓕 V) (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ}
    (hb : ∀ t ≤ T, ∀ᵐ ω ∂P, b ≤ V t ω) :
    (∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
      Supermartingale (fun t ↦ V (min t T)) 𝓕 Q) ↔
      (∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Integrable (V 0) Q) ∧
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        IsCadlagIncreasing 𝓕 C ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω := by
  replace hb : ∀ᵐ ω ∂P, ∀ t ≤ T, b ≤ V t ω :=
    ae_forall_mem_of_isRightContinuousOn (s := Iic T) isClosed_Ici
      (.of_forall fun ω ↦ (hr ω).isRightContinuousOn) hb
  refine ⟨fun h ↦ ⟨fun Q hQ ↦ ?_, ?_⟩, ?_⟩
  · simpa only [min_eq_left zero_le] using (h Q hQ).integrable 0
  · obtain ⟨H, Y, C, hY, hC, h1⟩ := exists_decomposition_of_nonneg (V := fun t ω ↦ V t ω - b)
      hS hne (fun t ↦ (ha t).sub stronglyMeasurable_const)
      (fun ω t ↦ (hr ω t).sub continuousWithinAt_const)
      (by filter_upwards [hb] with ω h t ht using sub_nonneg.2 (h t ht)) fun Q hQ ↦ by
        have := hQ.1.isProb
        exact (h Q hQ).sub_martingale (martingale_const 𝓕 Q b)
    refine ⟨H, Y, C, hY, hC, ?_⟩
    filter_upwards [h1] with ω h2 t ht
    linarith [h2 t ht]
  · exact fun ⟨hi, H, Y, C, hY, hC, h1⟩ Q hQ ↦
      supermartingale_of_optionalDecomposition hQ ha hb (hi Q hQ) hY hC h1

/-- **The optional decomposition for locally bounded prices.** Let the filtration be complete, and
let the finitely many prices be integrators whose gains since the time `0` are locally bounded.
Suppose that some equivalent law makes these gains, stopped at `T`, local martingales. Let `V` be
adapted, right-continuous, and almost surely bounded below at each time of `[0, T]`. Then `V` is a
supermartingale up to `T` under every such law if and only if `V 0` has a mean under every one of
them and `V = V 0 + Y - C` on `[0, T]`, where `Y` is an integral against the prices and `C` is an
increasing process. -/
theorem forall_supermartingale_localMartingaleLaws_iff_exists_optionalDecomposition
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hSb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty)
    (ha : StronglyAdapted 𝓕 V) (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ}
    (hb : ∀ t ≤ T, ∀ᵐ ω ∂P, b ≤ V t ω) :
    (∀ Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω,
      Supermartingale (fun t ↦ V (min t T)) 𝓕 Q) ↔
      (∀ Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω,
        Integrable (V 0) Q) ∧
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        IsCadlagIncreasing 𝓕 C ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω := by
  rw [← separatingLaws_admissibleGains hS hSb] at hne ⊢
  exact forall_supermartingale_separatingLaws_iff_exists_optionalDecomposition hS hne ha hr hb

/-! ### The decomposition for σ-martingale laws -/

/-- **The optional decomposition for the σ-martingale laws.** Let the filtration be complete, let
the finitely many prices be integrators, and suppose that some equivalent law makes the prices
stopped at `T` σ-martingales. Let `V` be adapted, right-continuous, and almost
surely bounded below at each time of `[0, T]`. Then `V` is a supermartingale up to `T` under every
such law if and only if `V 0` has a mean under every one of them and `V = V 0 + Y - C` on `[0, T]`,
where `Y` is an integral against the prices and `C` is an increasing process. The prices need not be
locally bounded, and the laws need not make them local martingales. -/
theorem forall_supermartingale_sigmaMartingaleLaws_iff_exists_optionalDecomposition
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)).Nonempty)
    (ha : StronglyAdapted 𝓕 V) (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ}
    (hb : ∀ t ≤ T, ∀ᵐ ω ∂P, b ≤ V t ω) :
    (∀ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T),
      Supermartingale (fun t ↦ V (min t T)) 𝓕 Q) ↔
      (∀ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T), Integrable (V 0) Q) ∧
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        IsCadlagIncreasing 𝓕 C ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω := by
  replace hb : ∀ᵐ ω ∂P, ∀ t ≤ T, b ≤ V t ω :=
    ae_forall_mem_of_isRightContinuousOn (s := Iic T) isClosed_Ici
      (.of_forall fun ω ↦ (hr ω).isRightContinuousOn) hb
  have hsub := sigmaMartingaleLaws_subset_separatingLaws (T := T) hS
  refine ⟨fun h ↦ ⟨fun Q hQ ↦ ?_, ?_⟩, fun ⟨hi, H, Y, C, hY, hC, h1⟩ Q hQ ↦
    supermartingale_of_optionalDecomposition (hsub hQ) ha hb (hi Q hQ) hY hC h1⟩
  · simpa only [min_eq_left zero_le] using (h Q hQ).integrable 0
  -- in units of a number known at `0` the start is bounded
  let g : Ω → ℝ := fun ω ↦ 1 + |V 0 ω - b|
  have hg0 (ω : Ω) : 0 < g ω := by positivity
  have hg : StronglyMeasurable[𝓕 0] g :=
    stronglyMeasurable_const.add ((ha 0).sub stronglyMeasurable_const).norm
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (g ω)⁻¹ * (V t ω - b)
  have hWa : StronglyAdapted 𝓕 W := fun t ↦ (hg.inv₀.mono (𝓕.mono zero_le)).mul
    ((ha t).sub stronglyMeasurable_const)
  have hWr (ω : Ω) : IsRightContinuous (W · ω) := fun t ↦
    continuousWithinAt_const.mul ((hr ω t).sub continuousWithinAt_const)
  have hW0 : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ W t ω := by
    filter_upwards [hb] with ω h t ht
    exact mul_nonneg (inv_nonneg.2 (hg0 ω).le) (sub_nonneg.2 (h t ht))
  have hW1 (ω : Ω) : |W 0 ω| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 (hg0 ω)), inv_mul_le_iff₀ (hg0 ω), mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have hWσ (Q) (hQ : Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)) :
      Supermartingale (fun t ↦ W (min t T)) 𝓕 Q := by
    have := hQ.1.isProb
    have h1 := (h Q hQ).sub_martingale (martingale_const 𝓕 Q b)
    have hgi {u : Ω → ℝ} (hu : Integrable u Q) : Integrable (fun ω ↦ (g ω)⁻¹ * u ω) Q :=
      hu.bdd_mul (hg.inv₀.mono (𝓕.le 0)).aestronglyMeasurable (c := 1) (.of_forall fun ω ↦ by
        rw [norm_inv, Real.norm_of_nonneg (hg0 ω).le]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _)))
    refine ⟨fun t ↦ (hWa _).mono (𝓕.mono (min_le_left _ _)), fun s t hst ↦ ?_,
      fun t ↦ hgi (h1.integrable t)⟩
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := 𝓕 s)
      (hg.inv₀.mono (𝓕.mono zero_le)) (hgi (h1.integrable t)) (h1.integrable t),
      h1.condExp_ae_le hst] with ω h2 h3
    refine h2.trans_le ?_
    exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (hg0 ω).le)
  have hdec := (forall_supermartingale_separatingLaws_iff_exists_optionalDecomposition hS
    (hne.mono hsub) hWa hWr (b := 0) fun t ht ↦ hW0.mono fun _ h ↦ h t ht).1 fun Q hQ ↦ by
      have := hQ.1.isProb
      refine supermartingale_of_forall_exists_withDensity
        (fun t ↦ (hWa _).mono (𝓕.mono (min_le_left _ _)))
        (fun t ↦ hQ.1.ac.ae_le (hW0.mono fun _ h ↦ h _ (min_le_right _ _)))
        (.of_bound ((hWa _).mono (𝓕.le _)).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
          rw [min_eq_left zero_le]
          exact hW1 ω)) fun ε hε ↦ ?_
      obtain ⟨ζ, hζ, hζ0, hζ1, hζQ⟩ := exists_mem_sigmaMartingaleLaws_near_rightCont hS hQ hε
      have hζm := (hζ.mono (𝓕₊.le T)).measurable
      have := hζQ.1.isProb
      refine ⟨ζ, hζm, hζ0, ⟨hζm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (.of_forall fun ω ↦ (hζ0 ω).le)).2 ?_⟩, hζ1, hWσ _ hζQ⟩
      have h1 := measure_univ (μ := Q.withDensity fun ω ↦ ENNReal.ofReal (ζ ω))
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
      exact h1.trans_lt ENNReal.one_lt_top
  obtain ⟨-, H, Y, C, hY, hC, h1⟩ := hdec
  obtain ⟨G, Z, hG, hZ⟩ := hY.exists_mul_after (s := 0) hg
  refine ⟨G, Z, fun t ω ↦ g ω * C t ω, hG, ⟨fun t ↦ (hg.mono (𝓕.mono zero_le)).mul (hC.adapted t),
    fun ω t ↦ continuousWithinAt_const.mul (hC.rightContinuous ω t), fun ω ↦ by
      rw [hC.zero, mul_zero], fun ω ↦ (hC.mono ω).const_mul (hg0 ω).le⟩, ?_⟩
  filter_upwards [h1, hZ, hY.zero_ae_eq] with ω h2 h3 h4 t ht
  have h5 := congrArg (g ω * ·) (h2 t ht)
  simp only [W, mul_add, mul_sub, mul_inv_cancel_left₀ (hg0 ω).ne'] at h5
  rw [h3, min_eq_left zero_le, h4, sub_zero]
  linarith

/-! ### Hedging from a later date -/

/-- What an integral covers at `r`, together with a capital `ξ` known at `s`, it covers in the
conditional mean at each `u ∈ [s, r]`, if the wealth is bounded below. -/
theorem condExp_le_of_isVectorIntegral
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) (hY : IsVectorIntegral 𝓕 P S H Y)
    (hY0 : ∀ᵐ ω ∂P, ∀ u ≤ s, Y u ω = 0) (hξ : StronglyMeasurable[𝓕 s] ξ) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ u ≤ T, c ≤ ξ ω + Y u ω) {f : Ω → ℝ} (hf : Integrable f Q) {u r : ℝ≥0}
    (hsu : s ≤ u) (hur : u ≤ r) (hr : r ≤ T) (hle : ∀ᵐ ω ∂P, f ω ≤ ξ ω + Y r ω) :
    ∀ᵐ ω ∂P, (Q[f | 𝓕 u]) ω ≤ ξ ω + Y u ω := by
  have := hQ.1.isProb
  have hξc : ∀ᵐ ω ∂P, c ≤ ξ ω := by
    filter_upwards [hc, hY0] with ω h1 h2
    simpa only [h2 0 zero_le, add_zero] using h1 0 zero_le
  have key (k : ℕ) : ∀ᵐ ω ∂P, ξ ω ≤ k → (Q[f | 𝓕 u]) ω ≤ ξ ω + Y u ω := by
    let B : Set Ω := {ω | ξ ω ≤ k}
    have hB : MeasurableSet[𝓕 s] B := measurableSet_le hξ.measurable measurable_const
    have hBu := 𝓕.mono hsu B hB
    obtain ⟨G, Z, hG, hZ⟩ := hY.exists_mul_after (s := s) (η := B.indicator 1)
      (stronglyMeasurable_one.indicator hB)
    have hZ' : ∀ᵐ ω ∂P, ∀ t, Z t ω = B.indicator (Y t) ω := by
      filter_upwards [hZ, hY0] with ω h1 h2 t
      rw [h1, h2 _ (min_le_left _ _), sub_zero]
      by_cases hω : ω ∈ B <;> simp [hω]
    have hZa : IsAdmissibleIntegral 𝓕 P S T (max (k - c) 0) Z := by
      refine ⟨⟨_, hG⟩, ?_⟩
      filter_upwards [hZ', hc] with ω h1 h2 t ht
      rw [h1, neg_le]
      by_cases hω : ω ∈ B
      · rw [indicator_of_mem hω]
        exact le_max_of_le_left (by linarith [h2 t ht, show ξ ω ≤ k from hω])
      · rw [indicator_of_notMem hω, neg_zero]
        exact le_max_right _ _
    have hZs := hZa.supermartingale hQ
    have hξi : Integrable (B.indicator ξ) Q := by
      refine .of_bound ((hξ.mono (𝓕.le s)).indicator (𝓕.le s B hB)).aestronglyMeasurable
        (max |c| k) ?_
      filter_upwards [hQ.1.ac.ae_le hξc] with ω h1
      by_cases hω : ω ∈ B
      · rw [indicator_of_mem hω, Real.norm_eq_abs]
        have h2 : ξ ω ≤ k := hω
        exact abs_le.2 ⟨by linarith [neg_abs_le c, le_max_left |c| (k : ℝ)],
          h2.trans (le_max_right _ _)⟩
      · rw [indicator_of_notMem hω, norm_zero]
        exact le_max_of_le_left (abs_nonneg c)
    have hfi : Integrable (B.indicator f) Q := hf.indicator (𝓕.le s B hB)
    have h1 : B.indicator f - B.indicator ξ ≤ᵐ[Q] Z r := by
      filter_upwards [hQ.1.ac.ae_le hle, hQ.1.ac.ae_le hZ'] with ω h1 h2
      rw [h2, Pi.sub_apply]
      by_cases hω : ω ∈ B
      · simp only [indicator_of_mem hω]
        linarith
      · simp only [indicator_of_notMem hω, sub_self, le_refl]
    have hZi : Integrable (Z r) Q := by simpa only [min_eq_left hr] using hZs.integrable r
    have h2 := condExp_mono (m := 𝓕 u) (hfi.sub hξi) hZi h1
    have h3 := hZs.condExp_ae_le hur
    simp only [min_eq_left hr, min_eq_left (hur.trans hr)] at h3
    refine hQ.1.ac'.ae_le ?_
    filter_upwards [h2, h3, condExp_sub hfi hξi (𝓕 u), condExp_indicator hf hBu,
      hQ.1.ac.ae_le hZ'] with ω h4 h5 h6 h7 h8 hω
    have hω' : ω ∈ B := hω
    rw [h6, Pi.sub_apply, h7, condExp_of_stronglyMeasurable (𝓕.le u)
      ((hξ.mono (𝓕.mono hsu)).indicator hBu) hξi, indicator_of_mem hω',
      indicator_of_mem hω'] at h4
    rw [h8, indicator_of_mem hω'] at h5
    linarith
  filter_upwards [ae_all_iff.2 key] with ω h
  obtain ⟨k, hk⟩ := exists_nat_ge (ξ ω)
  exact h k hk

/-- **Superhedging from the date `t`.** Let the claim `B`, due at `T`, be bounded below and have a
mean under every separating law. A capital `Z` known at `t ≤ T` is at least the conditional mean of
`B` under every separating law if and only if trading after `t` turns it into at least `B` at `T`,
with a wealth that is bounded below on `[0, T]`. -/
theorem forall_condExp_le_iff_exists_hedge (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) (ht : t ≤ T)
    {B : Ω → ℝ} (hB : StronglyMeasurable[𝓕 T] B) {b : ℝ} (hBb : ∀ᵐ ω ∂P, b ≤ B ω)
    (hBi : ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Integrable B Q)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 t] Z) :
    (∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Q[B | 𝓕 t] ≤ᵐ[P] Z) ↔
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        (∀ᵐ ω ∂P, ∀ u ≤ t, Y u ω = 0) ∧ (∃ c, ∀ᵐ ω ∂P, ∀ u ≤ T, c ≤ Z ω + Y u ω) ∧
          ∀ᵐ ω ∂P, B ω ≤ Z ω + Y T ω := by
  refine ⟨fun h ↦ ?_, fun ⟨H, Y, hY, hY0, ⟨c, hc⟩, hle⟩ Q hQ ↦ ?_⟩
  swap
  · filter_upwards [hY0, condExp_le_of_isVectorIntegral hQ hY hY0 hZ hc (hBi Q hQ) le_rfl ht le_rfl
      hle] with ω h2 h1
    simpa only [h2 t le_rfl, add_zero] using h1
  have hbZ {Q : Measure Ω} (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) :
      ∀ᵐ ω ∂Q, b ≤ (Q[B | 𝓕 t]) ω := by
    have := hQ.1.isProb
    have h1 := condExp_mono (m := 𝓕 t) (integrable_const b) (hBi Q hQ) (hQ.1.ac.ae_le hBb)
    rwa [condExp_const (𝓕.le t)] at h1
  obtain ⟨Q₀, hQ₀⟩ := hne
  have hZb : ∀ᵐ ω ∂P, b ≤ Z ω := by
    filter_upwards [h Q₀ hQ₀, hQ₀.1.ac'.ae_le (hbZ hQ₀)] with ω h1 h2 using h2.trans h1
  obtain ⟨H, Y, hY, hY0, h1, h2⟩ := exists_hedge hS ht le_rfl ⟨Q₀, hQ₀⟩ (ξ := fun ω ↦ Z ω - b)
    (η := fun ω ↦ B ω - b) (hZ.sub stronglyMeasurable_const) (hB.sub stronglyMeasurable_const)
    (hZb.mono fun _ h ↦ sub_nonneg.2 h) (hBb.mono fun _ h ↦ sub_nonneg.2 h) fun Q hQ A hA ↦ by
      have := hQ.1.isProb
      have h3 : Integrable (fun ω ↦ B ω - b) Q := (hBi Q hQ).sub (integrable_const b)
      have h4 : Integrable (fun ω ↦ (Q[B | 𝓕 t]) ω - b) Q :=
        integrable_condExp.sub (integrable_const b)
      calc ∫⁻ ω in A, ENNReal.ofReal (B ω - b) ∂Q
          = ENNReal.ofReal (∫ ω in A, (B ω - b) ∂Q) :=
            (ofReal_integral_eq_lintegral_ofReal h3.integrableOn (ae_restrict_of_ae
              (hQ.1.ac.ae_le (hBb.mono fun _ h ↦ sub_nonneg.2 h)))).symm
        _ = ENNReal.ofReal (∫ ω in A, ((Q[B | 𝓕 t]) ω - b) ∂Q) := by
            rw [integral_sub (hBi Q hQ).integrableOn (integrable_const b),
              integral_sub integrable_condExp.integrableOn (integrable_const b),
              setIntegral_condExp (𝓕.le t) (hBi Q hQ) hA]
        _ = ∫⁻ ω in A, ENNReal.ofReal ((Q[B | 𝓕 t]) ω - b) ∂Q :=
            ofReal_integral_eq_lintegral_ofReal h4.integrableOn (ae_restrict_of_ae
              ((hbZ hQ).mono fun _ h ↦ sub_nonneg.2 h))
        _ ≤ ∫⁻ ω in A, ENNReal.ofReal (Z ω - b) ∂Q :=
            lintegral_mono_ae (ae_restrict_of_ae (hQ.1.ac.ae_le ((h Q hQ).mono fun _ h ↦
              ENNReal.ofReal_le_ofReal (sub_le_sub_right h b))))
  refine ⟨H, Y, hY, hY0, ⟨b, ?_⟩, ?_⟩
  · filter_upwards [h2] with ω h u hu
    linarith [h u hu]
  · filter_upwards [h1] with ω h
    linarith

/-! ### Markets -/

namespace Market

variable {M : Market ι Ω} [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]

/-- **The optional decomposition for a market with jumps.** Let the discounted prices be càdlàg on
`[0, T]`, and let their gains since the time `0`, stopped at `T`, be locally bounded.
Suppose that the market has a local pricing law. Let `V` be adapted, right-continuous, and almost
surely bounded below at each time of `[0, T]`. Then `V` is a supermartingale up to `T` under every
local pricing law if and only if `V 0` has a mean under every one of them and `V = V 0 + Y - C` on
`[0, T]`, where `Y` is an integral against the discounted prices and `C` is an increasing process.
The filtration is complete. -/
theorem forall_supermartingale_localPricingLaws_iff_exists_optionalDecomposition
    (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
    (hSb : ∀ i, IsLocallyBounded M.𝓕 M.P (Function.uncurry (M.priceGain T i)))
    (hne : (M.localPricingLaws T).Nonempty) (ha : StronglyAdapted M.𝓕 V)
    (hr : ∀ ω, IsRightContinuous (V · ω)) {b : ℝ} (hb : ∀ t ≤ T, ∀ᵐ ω ∂M.P, b ≤ V t ω) :
    (∀ Q ∈ M.localPricingLaws T, Supermartingale (fun t ↦ V (min t T)) M.𝓕 Q) ↔
      (∀ Q ∈ M.localPricingLaws T, Integrable (V 0) Q) ∧
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y C : ℝ≥0 → Ω → ℝ),
        IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧ IsCadlagIncreasing M.𝓕 C ∧
        ∀ᵐ ω ∂M.P, ∀ t ≤ T, V t ω = V 0 ω + Y t ω - C t ω := by
  have hS (i : ι) := isIntegrator_priceGain hne.some_mem i (hc i)
  rw [← separatingLaws_admissibleGains hc hS hSb] at hne ⊢
  exact forall_supermartingale_separatingLaws_iff_exists_optionalDecomposition hS hne ha hr hb

end Market

end MathFinLib
