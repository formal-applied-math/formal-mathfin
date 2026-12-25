/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.OptionalDecompositionJumps
public import MathFinLib.Probability.Analysis.MomentPerturbation
public import MathFinLib.Probability.Martingales.Semimartingale.MartingaleGains

/-!
# The second fundamental theorem for prices with jumps

A market is complete when every bounded claim is a constant plus the final gain `∫ H dS` of a
strategy. For finitely many prices which are integrators, possibly with jumps, this module proves
that a market without a free lunch with vanishing risk is complete exactly when it has one pricing
law on the events that a claim may use, and that this is a property of a single law: it is an
extreme point of the set of pricing laws, and under it all integrable claims are replicated and all
local martingales are integrals against the prices.

The information of the claims is any σ-algebra `m'`, for instance the events known at `T`. If `m'`
has an event which is not known at `T`, or a non-trivial event known at `0`, both sides of each
equivalence fail. Laws are compared by their restrictions `Q.trim hm` to `m'`.

* **One claim.** A bounded claim has the same mean `a` under all separating laws if and only if it
  is `a` plus the final gain of a strategy whose gains are bounded. By superhedging duality an
  admissible gain covers the claim from the capital `a`, and the excess has no positive mean. So the
  theorem for all claims needs no local boundedness of the prices and no right-continuity of the
  filtration.
* **One law.** Let `Q` be an equivalent σ-martingale law. If an integrable claim is not in the
  closure in `L¹(Q)` of the constants plus the gains which are `Q`-martingales, then `Q` is the
  midpoint of two equivalent laws with different prices for the claim, which leave all those gains
  with the mean zero. These laws are again σ-martingale laws, so `Q` is not extreme. The closure
  adds nothing, by the theorem of Yor.
* **Local martingales.** The martingales stopped along a localising sequence are represented one by
  one, and the integrals converge in the Émery topology.

For locally bounded prices the σ-martingale laws are the local martingale laws, and all statements
hold with these. `Market.existsUnique_trim_localPricingLaws_iff_of_isLocallyBounded` is the theorem
for a market. For prices continuous on `[0, T]` it is
`Market.existsUnique_trim_localPricingLaws_iff_admissibleGains`.

## Main results

* `forall_integral_eq_iff_exists_isVectorIntegral`: a bounded claim has one price exactly if it can
  be replicated.
* `existsUnique_trim_separatingLaws_iff_exists_isVectorIntegral`,
  `existsUnique_trim_sigmaMartingaleLaws_iff_exists_isVectorIntegral`,
  `existsUnique_trim_localMartingaleLaws_iff_exists_isVectorIntegral`: the second fundamental
  theorem, for three classes of laws.
* `mem_sigmaMartingaleLaws_of_forall_integral_eq_zero`: a law which gives the mean zero to the
  martingale gains of a σ-martingale law is a σ-martingale law.
* `tfae_sigmaMartingaleLaws`, `tfae_localMartingaleLaws`: for one law, uniqueness, extremality and
  the replication of integrable and of bounded claims are equivalent.
* `existsUnique_trim_sigmaMartingaleLaws_iff_extremePoints_nonempty`: there is an extreme law only
  if there is one law.
* `exists_isVectorIntegral_of_isLocalMartingale`, `forall_trim_eq_iff_forall_isLocalMartingale`:
  uniqueness on the events known at `T` is the representation of all local martingales.
* `Market.existsUnique_trim_localPricingLaws_iff_of_isLocallyBounded`,
  `Market.tfae_localPricingLaws`: the theorems for a market.
* `Market.existsUnique_trim_localPricingLaws_iff_admissibleGains`: the case of continuous prices.

## References

* [J. M. Harrison and S. R. Pliska, *Martingales and stochastic integrals in the theory of
  continuous trading*][HarrisonPliska1981]
* [J. M. Harrison and S. R. Pliska, *A stochastic calculus model of continuous trading: Complete
  markets*][HarrisonPliska1983]
* [J. Jacod and M. Yor, *Étude des solutions extrémales et représentation intégrale des
  solutions pour certains problèmes de martingales*][JacodYor1977]
* [M. Yor, *Sous-espaces denses dans L¹ ou H¹ et représentation des martingales*][Yor1978]
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Theorem 5.7, for claims with one price

## Tags

second fundamental theorem of asset pricing, market completeness, attainable claim, extreme point,
martingale representation, σ-martingale, jumps, JEL G13, MSC 60G44, MSC 60H05, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology MeasureTheory.Filtration

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {m' m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ} {t T : ℝ≥0}
  {N Y : ℝ≥0 → Ω → ℝ} {f : Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {Q R : Measure Ω} {a c : ℝ}

/-! ### Bounded gains -/

/-- A gain which is bounded on `[0, T]`, from above and from below, has the mean zero under every
separating law. -/
theorem IsVectorIntegral.integral_eq_zero_of_abs_le (hY : IsVectorIntegral 𝓕 P S H Y)
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T))
    (hc : ∀ᵐ ω ∂P, ∀ t ≤ T, |Y t ω| ≤ c) : Integrable (Y T) Q ∧ ∫ ω, Y T ω ∂Q = 0 := by
  have h1 : IsAdmissibleIntegral 𝓕 P S T c Y :=
    ⟨⟨H, hY⟩, hc.mono fun ω h t ht ↦ (abs_le.1 (h t ht)).1⟩
  obtain ⟨G, hG⟩ := hY.exists_smul (-1)
  have h2 : IsAdmissibleIntegral 𝓕 P S T c ((-1 : ℝ) • Y) := ⟨⟨G, hG⟩, hc.mono fun ω h t ht ↦ by
    have := (abs_le.1 (h t ht)).2
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith⟩
  have h3 := hQ.2 _ h1.mem_admissibleGains
  have h4 := (hQ.2 _ h2.mem_admissibleGains).2
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at h4
  exact ⟨h3.1, le_antisymm h3.2 (by linarith)⟩

/-- A gain which is a martingale on `[0, T]` under an equivalent law and is bounded at `T` agrees at
`T` with a gain which is bounded uniformly in time. -/
private lemma exists_isVectorIntegral_abs_le (hQ : IsEquivProbMeasure P Q)
    (hY : IsVectorIntegral 𝓕 P S H Y) (hM : Martingale (fun t ↦ Y (min t T)) 𝓕 Q)
    (hc : ∀ᵐ ω ∂P, |Y T ω| ≤ c) : ∃ G Z, IsVectorIntegral 𝓕 P S G Z ∧
      (∀ᵐ ω ∂P, ∀ t, |Z t ω| ≤ c) ∧ Z T = Y T := by
  have := hQ.isProb
  have hcQ : ∀ᵐ ω ∂Q, |Y T ω| ≤ c := hQ.ac.ae_le hc
  have hYT : Integrable (Y T) Q := by simpa only [min_self] using hM.integrable T
  have key (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P, |Y t ω| ≤ c := by
    have h1 := hM.condExp_ae_eq ht
    simp only [min_self, min_eq_left ht] at h1
    refine hQ.ac'.ae_le ?_
    have h2 := condExp_mono (m := 𝓕 t) (integrable_const (-c)) hYT
      (hcQ.mono fun ω h ↦ (abs_le.1 h).1)
    have h3 := condExp_mono (m := 𝓕 t) hYT (integrable_const c)
      (hcQ.mono fun ω h ↦ (abs_le.1 h).2)
    rw [condExp_const (𝓕.le t)] at h2 h3
    filter_upwards [h1, h2, h3] with ω h4 h5 h6
    exact abs_le.2 ⟨h5.trans_eq h4, h4.symm.trans_le h6⟩
  have h1 : ∀ᵐ ω ∂P, ∀ t ∈ Iic T, |Y t ω| ≤ c :=
    ae_forall_mem_of_isRightContinuousOn (C := {y | |y| ≤ c})
      (isClosed_le continuous_abs continuous_const)
      (.of_forall fun ω ↦ (hY.cadlag ω).isRightContinuous.isRightContinuousOn) key
  have e : stoppedProcess Y (fun _ ↦ (T : WithTop ℝ≥0)) = fun t ↦ Y (min t T) :=
    funext₂ fun t ω ↦ stoppedProcess_coe Y (fun _ ↦ T) t ω
  refine ⟨_, _, e ▸ hY.stoppedProcess (isStoppingTime_const 𝓕 T), ?_, ?_⟩
  · exact h1.mono fun ω h t ↦ h _ (min_le_right t T)
  · simp only [min_self]

/-! ### Claims with one price -/

/-- **A bounded claim has one price exactly if it can be replicated.** Let the prices be finitely
many integrators with a separating law. The bounded claim `f` has the mean `a` under every
separating law if and only if `f` is `a` plus the gain at `T` of a strategy whose gains are bounded
uniformly in time. -/
theorem forall_integral_eq_iff_exists_isVectorIntegral (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty) (hf : MemLp f ∞ P) :
    (∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), ∫ ω, f ω ∂Q = a) ↔
      ∃ (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        (∃ c, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[P] fun ω ↦ a + Y T ω := by
  refine ⟨fun h ↦ ?_, fun ⟨H, Y, hY, ⟨c, hc⟩, hfY⟩ Q hQ ↦ ?_⟩
  swap
  · have := hQ.1.isProb
    have h1 := hY.integral_eq_zero_of_abs_le hQ (hc.mono fun ω h t _ ↦ h t)
    rw [integral_congr_ae (hQ.1.ac.ae_le hfY), integral_add (integrable_const a) h1.1, h1.2,
      integral_const, probReal_univ, one_smul, add_zero]
  have hC := ae_le_lpNorm_exponent_top hf
  obtain ⟨Q, hQ⟩ := id hne
  have := hQ.1.isProb
  have hfi (R) (hR : R ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) : Integrable f R :=
    have := hR.1.isProb
    hf.integrable_of_ac_top hR.1.ac
  obtain ⟨_, ⟨b, Y, hY, rfl⟩, hfY⟩ := (exists_le_add_admissibleGain_iff_separatingLaws hS hne
    hf.aestronglyMeasurable (hC.mono fun ω h ↦ (abs_le.1 h).1) a).2 fun R hR ↦
      ⟨hfi R hR, (h R hR).le⟩
  obtain ⟨H, hH⟩ := hY.exists_integrand
  have hYT := hQ.2 _ hY.mem_admissibleGains
  have h1 : Integrable (fun ω ↦ a + Y T ω - f ω) Q :=
    ((integrable_const a).add hYT.1).sub (hfi Q hQ)
  have h2 : 0 ≤ᵐ[Q] fun ω ↦ a + Y T ω - f ω := hQ.1.ac.ae_le (hfY.mono fun ω h ↦ sub_nonneg.2 h)
  have h3 : ∫ ω, (a + Y T ω - f ω) ∂Q = ∫ ω, Y T ω ∂Q := by
    have h4 := integral_sub ((integrable_const a).add hYT.1) (hfi Q hQ)
    have h5 := integral_add (integrable_const (μ := Q) a) hYT.1
    rw [h Q hQ] at h4
    rw [integral_const, probReal_univ, one_smul] at h5
    simp only [Pi.add_apply] at h4
    rw [h4, h5]
    ring
  have h4 : ∫ ω, Y T ω ∂Q = 0 := le_antisymm hYT.2 (h3 ▸ integral_nonneg_of_ae h2)
  have h5 : f =ᵐ[P] fun ω ↦ a + Y T ω := by
    refine hQ.1.ac'.ae_le ?_
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h2 h1).1 (h3.trans h4)] with ω h6
    exact (sub_eq_zero.1 h6).symm
  have hM := (hY.supermartingale hQ).martingale_min_of_integral_le (T := T) (by
    rw [bot_eq_zero, min_eq_left zero_le, min_self, h4]
    exact (integral_eq_zero_of_ae (hQ.1.ac.ae_le hH.zero_ae_eq)).le)
  simp only [min_assoc, min_self] at hM
  obtain ⟨G, Z, hZ, hZc, hZT⟩ := exists_isVectorIntegral_abs_le (c := lpNorm f ∞ P + |a|)
    hQ.1 hH hM (by
    filter_upwards [h5, hC] with ω h6 h7
    rw [show Y T ω = f ω - a by rw [h6]; ring]
    exact (abs_sub _ _).trans (add_le_add h7 le_rfl))
  exact ⟨G, Z, hZ, ⟨_, hZc⟩, by rwa [hZT]⟩

/-- If every bounded claim known in `m'` can be replicated, all separating laws agree on `m'`. -/
private lemma trim_eq_of_forall_exists (hm : m' ≤ m)
    (h : ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
      (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        (∃ c, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[P] fun ω ↦ a + Y T ω)
    (hR : R ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T))
    (hQ : Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) : R.trim hm = Q.trim hm := by
  have := hR.1.isProb
  have := hQ.1.isProb
  refine @Measure.ext _ m' _ _ fun A hA ↦ ?_
  obtain ⟨a, H, Y, hY, ⟨c, hc⟩, hAY⟩ := h (A.indicator 1)
    (stronglyMeasurable_one.indicator hA).measurable
    (memLp_top_of_bound ((measurable_one.indicator (hm A hA)).aestronglyMeasurable) 1
      (.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]))
  have h1 (R) (hR : R ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)) : R.real A = a := by
    have := hR.1.isProb
    have h1 := hY.integral_eq_zero_of_abs_le hR (hc.mono fun ω h t _ ↦ h t)
    rw [← integral_indicator_one (hm A hA), integral_congr_ae (hR.1.ac.ae_le hAY),
      integral_add (integrable_const a) h1.1, h1.2, integral_const, probReal_univ, one_smul,
      add_zero]
  rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, ← ofReal_measureReal (μ := R),
    ← ofReal_measureReal (μ := Q), h1 R hR, h1 Q hQ]

omit [Fintype ι] [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- Let `p` say, for each law of a set `𝒬`, that all other laws of the set agree with it on `m'`.
Then the laws of `𝒬` have exactly one restriction to `m'` if and only if `𝒬` is not empty and `p`
holds. -/
theorem existsUnique_trim_iff_nonempty_and (hm : m' ≤ m) {𝒬 : Set (Measure Ω)} {p : Prop}
    (h : ∀ Q ∈ 𝒬, (∀ R ∈ 𝒬, R.trim hm = Q.trim hm) ↔ p) :
    (∃! ν, ∃ Q ∈ 𝒬, Q.trim hm = ν) ↔ 𝒬.Nonempty ∧ p :=
  ⟨fun ⟨_, ⟨Q, hQ, hν⟩, hu⟩ ↦ ⟨⟨Q, hQ⟩, (h Q hQ).1 fun R hR ↦ hν ▸ hu _ ⟨R, hR, rfl⟩⟩,
    fun ⟨⟨Q, hQ⟩, hp⟩ ↦ ⟨_, ⟨Q, hQ, rfl⟩, by
      rintro _ ⟨R, hR, rfl⟩
      exact (h Q hQ).2 hp R hR⟩⟩

/-- **The second fundamental theorem with separating laws.** Let finitely many prices be integrators
for a probability `P` and a complete filtration, and let `m'` be an information set. All equivalent
laws under which each admissible gain on `[0, T]` has a mean, and the mean is not positive, agree on
`m'`, and there is one, if and only if there is no free lunch with vanishing risk and every bounded
claim known in `m'` is a constant plus `∫ H dS` at `T`, for an integral bounded uniformly in time.
The prices need not be locally bounded, and the filtration need not be right-continuous. -/
theorem existsUnique_trim_separatingLaws_iff_exists_isVectorIntegral (hm : m' ≤ m)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    (∃! ν, ∃ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T), Q.trim hm = ν) ↔
      Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T) ∧
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
          (∃ c, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[P] fun ω ↦ a + Y T ω := by
  rw [← separatingLaws_nonempty_iff_noFreeLunchVanishingRisk hS]
  refine existsUnique_trim_iff_nonempty_and hm fun Q hQ ↦ ⟨fun h f hf hfb ↦ ?_,
    fun h R hR ↦ trim_eq_of_forall_exists hm h hR hQ⟩
  exact ⟨_, (forall_integral_eq_iff_exists_isVectorIntegral hS ⟨Q, hQ⟩ hfb).1 fun R hR ↦
    hf.stronglyMeasurable.integral_eq_of_trim_eq (h R hR)⟩

/-- **The second fundamental theorem for locally bounded prices.** Let finitely many prices with
locally bounded increments be integrators for a probability `P` and a complete filtration. All
equivalent laws which make the increments of the prices from the time `0`, stopped at `T`, local
martingales agree on the information set `m'`, and there is one, if and only if there is no free
lunch with vanishing risk and every bounded claim known in `m'` is a constant plus `∫ H dS` at `T`,
for an integral bounded uniformly in time. -/
theorem existsUnique_trim_localMartingaleLaws_iff_exists_isVectorIntegral (hm : m' ≤ m)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hSb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω)) :
    (∃! ν, ∃ Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω,
      Q.trim hm = ν) ↔
      Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T) ∧
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
          (∃ c, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[P] fun ω ↦ a + Y T ω := by
  rw [← separatingLaws_admissibleGains hS hSb]
  exact existsUnique_trim_separatingLaws_iff_exists_isVectorIntegral hm hS

/-! ### Perturbation of a σ-martingale law -/

/-- Let a gain be a martingale on `[0, T]` under `Q`, and let every such gain have the mean zero
under `R`. Then it is a martingale on `[0, T]` under `R` too. -/
private lemma martingale_min_of_forall_integral_eq_zero (hQ : IsEquivProbMeasure P Q)
    (hR : IsEquivProbMeasure P R)
    (h : ∀ H Y, IsVectorIntegral 𝓕 P S H Y → Martingale (fun t ↦ Y (min t T)) 𝓕 Q →
      Integrable (Y T) R ∧ ∫ ω, Y T ω ∂R = 0)
    (hY : IsVectorIntegral 𝓕 P S H Y) (hM : Martingale (fun t ↦ Y (min t T)) 𝓕 Q) :
    Martingale (fun t ↦ Y (min t T)) 𝓕 R := by
  have := hQ.isProb
  have := hR.isProb
  have hYm (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (Y (min t T)) := hM.stronglyAdapted t
  -- the gain between two dates
  have key {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
      Integrable (A.indicator fun ω ↦ Y (min t T) ω - Y (min s T) ω) R ∧
        ∫ ω in A, (Y (min t T) ω - Y (min s T) ω) ∂R = 0 := by
    rcases le_total T s with hTs | hsT
    · simp [min_eq_right hTs, min_eq_right (hTs.trans hst)]
    obtain ⟨G, Z, hG, hZ⟩ := hY.exists_between (le_min hst hsT) hA
    have hZM : Martingale (fun u ↦ Z (min u T)) 𝓕 Q := by
      refine (martingale_mul_increment hM hst (stronglyMeasurable_one.indicator hA) (C := 1)
        fun ω ↦ ?_).congr (fun u ↦ (hG.adapted _).mono (𝓕.mono (min_le_left _ _))) fun u ↦ ?_
      · by_cases hω : ω ∈ A <;> simp [hω]
      · filter_upwards [hQ.ac.ae_le hZ] with ω h1
        rw [h1]
        have e1 : min (min t u) T = min (min u T) (min t T) := by
          rw [min_comm t u, inf_inf_distrib_right]
        have e2 : min (min s u) T = min (min u T) s := by
          rw [min_comm s u, min_right_comm]
        by_cases hω : ω ∈ A <;> simp [hω, e1, e2]
    obtain ⟨h1, h2⟩ := h G Z hG hZM
    have h3 : Z T =ᵐ[R] A.indicator fun ω ↦ Y (min t T) ω - Y (min s T) ω := by
      filter_upwards [hR.ac.ae_le hZ] with ω h4
      rw [h4, min_eq_right (min_le_right t T), min_eq_right hsT, min_eq_left hsT]
    rw [integrable_congr h3] at h1
    rw [integral_congr_ae h3, integral_indicator (𝓕.le s A hA)] at h2
    exact ⟨h1, h2⟩
  have h0 : Y (min 0 T) =ᵐ[R] 0 := by
    rw [min_eq_left zero_le]
    exact hR.ac.ae_le hY.zero_ae_eq
  have hi (t : ℝ≥0) : Integrable (Y (min t T)) R := by
    refine (key (zero_le (a := t)) MeasurableSet.univ).1.congr ?_
    filter_upwards [h0] with ω h1
    rw [indicator_univ, h1, Pi.zero_apply, sub_zero]
  refine martingale_iff_setIntegral_eq.2 ⟨hYm, hi, fun s t hst A hA ↦ ?_⟩
  have h1 := (key hst hA).2
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at h1
  exact (sub_eq_zero.1 h1).symm

/-- **σ-martingale laws are determined by the martingale gains.** Let `Q` be an equivalent
σ-martingale law. An equivalent law `R` under which every gain that is a martingale on `[0, T]`
under `Q` has the mean zero is a σ-martingale law too. -/
theorem mem_sigmaMartingaleLaws_of_forall_integral_eq_zero (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hQ : Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)) (hR : IsEquivProbMeasure P R)
    (h : ∀ H Y, IsVectorIntegral 𝓕 P S H Y → Martingale (fun t ↦ Y (min t T)) 𝓕 Q →
      Integrable (Y T) R ∧ ∫ ω, Y T ω ∂R = 0) :
    R ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T) := by
  classical
  obtain ⟨hQ, hσ⟩ := hQ
  have := hQ.isProb
  have := hR.isProb
  have hcQ : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  have hcR : 𝓕.IsComplete R := .of_absolutelyContinuous hR.ac'
  refine ⟨hR, fun i ↦ ?_⟩
  have hT := isStoppingTime_const 𝓕 T
  have e (X : ℝ≥0 → Ω → ℝ) :
      stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) = fun t ↦ X (min t T) :=
    funext₂ fun t ω ↦ stoppedProcess_coe X (fun _ ↦ T) t ω
  -- the gain of one unit of the asset `i`, held up to `T`
  set X : ℝ≥0 → Ω → ℝ := fun t ω ↦ S i (min t T) ω - S i 0 ω with hX
  have hXS : ∃ H, IsVectorIntegral 𝓕 P S H X := by
    have h1 := (isVectorIntegral_single hS i).stoppedProcess hT
    rw [e] at h1
    exact ⟨_, h1⟩
  obtain ⟨G, hG⟩ := hXS
  have hXI := hG.isIntegrator
  have hXQ : IsSigmaMartingale 𝓕 Q X := (hσ i).congr_ae hXI.adapted hXI.cadlag
    (.of_forall fun ω t ↦ by simp [hX])
  obtain ⟨-, φ, hφ, hφ0, ⟨c, hφc⟩, hM, -⟩ := isSigmaMartingale_iff_exists_martingale.1 hXQ
  have hφb : IsLocallyBounded 𝓕 P φ := isLocallyBounded_of_bounded (c := c) fun z ↦ by
    rw [abs_of_pos (hφ0 z)]; exact hφc z
  have hφb' {R : Measure Ω} : IsLocallyBounded 𝓕 R φ := isLocallyBounded_of_bounded (c := c)
    fun z ↦ by rw [abs_of_pos (hφ0 z)]; exact hφc z
  have hI := hXI.isIntegralOperator_stochInt
  have hIQ := hXQ.isIntegrator.isIntegralOperator_stochInt
  have hXR := hXI.of_absolutelyContinuous hR.ac
  have hIR := hXR.isIntegralOperator_stochInt
  have hYa := hG.mul_left hφ hφb
  have hYM : Martingale (stochInt 𝓕 P X φ) 𝓕 Q := hM.congr hYa.adapted fun t ↦
    (hI.ae_eq_of_le_of_absolutelyContinuous hIQ le_rfl hQ.ac hφ hφb hφb').mono fun ω h ↦ h t
  -- it is constant after `T`
  have hMT : ∀ᵐ ω ∂P, ∀ t, stochInt 𝓕 P X φ (min t T) ω = stochInt 𝓕 P X φ t ω := by
    have h1 := isVectorIntegral_stochInt hXI hφ hφb
    have h2 := (isVectorIntegral_stoppedProcess_iff h1.integrator h1.predictable hT).2
      (h1.stoppedProcess hT)
    simp only [e] at h2
    have h3 : (fun (_ : Unit) t ↦ X (min t T)) = fun _ ↦ X := by
      funext _ t ω
      simp [hX]
    rw [h3] at h2
    exact h2.ae_eq h1
  have hYM' : Martingale (fun t ↦ stochInt 𝓕 P X φ (min t T)) 𝓕 R :=
    martingale_min_of_forall_integral_eq_zero hQ hR h hYa (martingale_min_of_martingale hYM T)
  have hRM : Martingale (stochInt 𝓕 R X φ) 𝓕 R := hYM'.congr (hIR.adapted _ hφ hφb') fun t ↦ by
    filter_upwards [hR.ac.ae_le hMT,
      hI.ae_eq_of_le_of_absolutelyContinuous hIR le_rfl hR.ac hφ hφb hφb'] with ω h1 h2
    rw [h1, h2]
  have hσR : IsSigmaMartingale 𝓕 R X :=
    ⟨hXR, _, φ, hIR, hφ, hφ0, ⟨c, hφc⟩,
      Martingale.IsLocalMartingale hRM (hIR.cadlag _ hφ hφb')⟩
  exact hσR.congr_ae (hσ i).isIntegrator.adapted (hσ i).isIntegrator.cadlag
    (.of_forall fun ω t ↦ by simp [hX])

/-! ### Extreme laws -/

/-- The gains at `T` of the strategies whose gain process is a martingale on `[0, T]` under `Q`. -/
private def martingaleGains (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (Q : Measure Ω) : Set (Ω → ℝ) :=
  {g | ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧ Martingale (fun t ↦ Y (min t T)) 𝓕 Q ∧ g = Y T}

/-- A limit in `L¹(Q)` of constants plus gains which are martingales on `[0, T]` under `Q` is again
a constant plus such a gain. -/
private lemma exists_isVectorIntegral_of_mem_closure (hQ : IsEquivProbMeasure P Q)
    [IsProbabilityMeasure Q] (hf : Integrable f Q)
    (h : hf.toL1 f ∈ closure
      (momentSpan Q (fun j : martingaleGains 𝓕 P S T Q ↦ j.1) : Set (Lp ℝ 1 Q)))
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
      Martingale (fun t ↦ Y (min t T)) 𝓕 Q ∧ f =ᵐ[P] fun ω ↦ a + Y T ω := by
  have hcQ : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  have hspan (x : Lp ℝ 1 Q) (hx : x ∈ momentSpan Q (fun j : martingaleGains 𝓕 P S T Q ↦ j.1)) :
      ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
        Martingale (fun t ↦ Y (min t T)) 𝓕 Q ∧ x =ᵐ[Q] fun ω ↦ a + Y T ω := by
    have h0 : ∃ H, IsVectorIntegral 𝓕 P S H 0 := (isAdmissibleIntegral_zero hS T).exists_integrand
    obtain ⟨H₀, hH₀⟩ := h0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨⟨_, H, Y, hY, hM, rfl⟩, hx⟩
      · refine ⟨1, H₀, 0, hH₀, martingale_zero _ _ _, ?_⟩
        filter_upwards [Lp.coeFn_const 1 Q (1 : ℝ)] with ω h1
        rw [h1]
        simp
      · exact ⟨0, H, Y, hY, hM, hx.mono fun ω h1 ↦ by simpa using h1⟩
    | zero => exact ⟨0, H₀, 0, hH₀, martingale_zero _ _ _, by
      filter_upwards [Lp.coeFn_zero ℝ 1 Q] with ω h1
      simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, H, Y, hY, hM, h1⟩ := hx
      obtain ⟨b, G, Z, hZ, hN, h2⟩ := hy
      refine ⟨a + b, _, _, hY.add_smul hZ 1, ?_, ?_⟩
      · rw [one_smul]
        exact hM.add hN
      · filter_upwards [h1, h2, Lp.coeFn_add x y] with ω h3 h4 h5
        rw [h5, Pi.add_apply, h3, h4]
        simp only [Pi.add_apply, one_smul]
        ring
    | smul c x _ hx =>
      obtain ⟨a, H, Y, hY, hM, h1⟩ := hx
      obtain ⟨G, hG⟩ := hY.exists_smul c
      refine ⟨c * a, G, _, hG, hM.smul c, ?_⟩
      filter_upwards [h1, Lp.coeFn_smul c x] with ω h3 h5
      rw [h5, Pi.smul_apply, h3]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 h
  choose a H Y hY hM hxY using fun n ↦ hspan (x n) (hx n)
  have h0 (n : ℕ) := (hY n).integral_eq_zero_of_martingale_min hQ.ac (hM n)
  set b := ∫ ω, f ω ∂Q with hb
  have ha : Tendsto a atTop (𝓝 b) := by
    have h1 := (continuous_integral.tendsto (hf.toL1 f)).comp hlim
    rw [integral_congr_ae hf.coeFn_toL1] at h1
    refine h1.congr fun n ↦ ?_
    rw [Function.comp_apply, integral_congr_ae (hxY n), integral_add (integrable_const _) (h0 n).1,
      (h0 n).2, integral_const, probReal_univ, one_smul, add_zero]
  have hlim' : Tendsto (fun n ↦ x n - Lp.const 1 Q (a n)) atTop
      (𝓝 (hf.toL1 f - Lp.const 1 Q b)) :=
    hlim.sub (((Lp.constL 1 Q ℝ).continuous.tendsto b).comp ha)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hlim'
  obtain ⟨G, Z, hZ, hZM, hZT⟩ := exists_isVectorIntegral_martingale_min_of_tendsto
    (f := fun ω ↦ f ω - b) (fun n ↦ ⟨_, (isVectorIntegral_iff_of_absolutelyContinuous hQ.ac
      hQ.ac').2 (hY n)⟩) hM (hlim'.congr fun n ↦ eLpNorm_congr_ae (by
        filter_upwards [Lp.coeFn_sub (x n - Lp.const 1 Q (a n)) (hf.toL1 f - Lp.const 1 Q b),
          Lp.coeFn_sub (x n) (Lp.const 1 Q (a n)), Lp.coeFn_sub (hf.toL1 f) (Lp.const 1 Q b),
          Lp.coeFn_const 1 Q (a n), Lp.coeFn_const 1 Q b, hxY n, hf.coeFn_toL1]
          with ω h1 h2 h3 h4 h5 h6 h7
        simp only [Pi.sub_apply] at h1 h2 h3 ⊢
        rw [h2, h3, h4, h5, h6, h7]
        simp))
  refine ⟨b, G, Z, (isVectorIntegral_iff_of_absolutelyContinuous hQ.ac hQ.ac').1 hZ, hZM,
    hQ.ac'.ae_le ?_⟩
  filter_upwards [hZT] with ω h1
  rw [h1]
  ring

/-- **Completeness seen from one pricing law.** Let `Q` be a probability equivalent to `P` which
makes the prices stopped at `T` σ-martingales, and let `m'` be an information set. The following are
equivalent.

1. All equivalent σ-martingale laws agree with `Q` on `m'`.
2. The restriction of `Q` to `m'` is an extreme point of the restrictions of these laws.
3. Every `Q`-integrable claim known in `m'` is a constant plus `∫ H dS` at `T`, for an integral
   which is a martingale on `[0, T]` under `Q`.
4. Every bounded claim known in `m'` is a constant plus `∫ H dS` at `T`, for an integral bounded
   uniformly in time.

The prices are finitely many integrators for `P` and a complete filtration, which need not be
right-continuous. -/
theorem tfae_sigmaMartingaleLaws (hm : m' ≤ m)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hQ : Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)) :
    List.TFAE [
      ∀ R ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T), R.trim hm = Q.trim hm,
      Q.trim hm ∈ Set.extremePoints ℝ≥0∞ ((fun R : Measure Ω ↦ R.trim hm) ''
        sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)),
      ∀ f : Ω → ℝ, StronglyMeasurable[m'] f → Integrable f Q → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
          Martingale (fun t ↦ Y (min t T)) 𝓕 Q ∧ f =ᵐ[P] fun ω ↦ a + Y T ω,
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
          (∃ c, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[P] fun ω ↦ a + Y T ω] := by
  have := hQ.1.isProb
  have hsub := sigmaMartingaleLaws_subset_separatingLaws (T := T) hS
  tfae_have 1 → 2 := fun h ↦ ⟨⟨Q, hQ, rfl⟩, by rintro _ ⟨R, hR, rfl⟩ _ _ _; exact h R hR⟩
  tfae_have 2 → 3 := by
    intro h f hf hfi
    refine exists_isVectorIntegral_of_mem_closure hQ.1 hfi ?_ hS
    by_contra hn
    obtain ⟨R, R', hR, hR', he, -, hlt, hj⟩ := exists_tilt_of_notMem_closure_momentSpan
      (Y := fun j : martingaleGains 𝓕 P S T Q ↦ j.1) (by
        rintro ⟨_, H, Y, hY, hM, rfl⟩
        exact (hY.integral_eq_zero_of_martingale_min hQ.1.ac hM).1) hn
    have hmem {R : Measure Ω} (hR : IsEquivProbMeasure Q R)
        (h : ∀ j : martingaleGains 𝓕 P S T Q, Integrable j.1 R ∧ ∫ ω, j.1 ω ∂R = ∫ ω, j.1 ω ∂Q) :
        R ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T) := by
      refine mem_sigmaMartingaleLaws_of_forall_integral_eq_zero hS hQ (hR.comp hQ.1)
        fun H Y hY hM ↦ ?_
      have h1 := h ⟨_, H, Y, hY, hM, rfl⟩
      exact ⟨h1.1, h1.2.trans (hY.integral_eq_zero_of_martingale_min hQ.1.ac hM).2⟩
    have h1 : R.trim hm = Q.trim hm := by
      refine h.2 ⟨R, hmem hR fun j ↦ (hj j).1, rfl⟩ ⟨R', hmem hR' fun j ↦ (hj j).2, rfl⟩
        ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, ?_, ?_⟩
      · rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      · refine @Measure.ext _ m' _ _ fun A hA ↦ ?_
        have h2 := congrArg (fun μ : Measure Ω ↦ μ A) he
        simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul] at h2
        simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
          trim_measurableSet_eq hm hA]
        rw [← mul_add, h2, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [integral_congr_ae hfi.coeFn_toL1, integral_congr_ae (hR.ac.ae_le hfi.coeFn_toL1)] at hlt
    exact hlt.ne' (hf.integral_eq_of_trim_eq h1)
  tfae_have 3 → 4 := by
    intro h f hf hfb
    obtain ⟨a, H, Y, hY, hM, hfY⟩ := h f hf.stronglyMeasurable (hfb.integrable_of_ac_top hQ.1.ac)
    have hC := ae_le_lpNorm_exponent_top hfb
    obtain ⟨G, Z, hZ, hZc, hZT⟩ := exists_isVectorIntegral_abs_le (c := lpNorm f ∞ P + |a|)
      hQ.1 hY hM (by
      filter_upwards [hfY, hC] with ω h6 h7
      rw [show Y T ω = f ω - a by rw [h6]; ring]
      exact (abs_sub _ _).trans (add_le_add h7 le_rfl))
    exact ⟨a, G, Z, hZ, ⟨_, hZc⟩, by rwa [hZT]⟩
  tfae_have 4 → 1 := fun h R hR ↦ trim_eq_of_forall_exists hm h (hsub hR) (hsub hQ)
  tfae_finish

/-- **The second fundamental theorem with σ-martingale laws.** Let finitely many prices be
integrators for a probability `P` and a complete filtration. All equivalent laws
which make the prices stopped at `T` σ-martingales agree on the information set `m'`, and there is
one, if and only if there is no free lunch with vanishing risk and every bounded claim known in `m'`
is a constant plus `∫ H dS` at `T`, for an integral bounded uniformly in time. -/
theorem existsUnique_trim_sigmaMartingaleLaws_iff_exists_isVectorIntegral
    (hm : m' ≤ m) (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    (∃! ν, ∃ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T), Q.trim hm = ν) ↔
      Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T) ∧
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
          (∃ c, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[P] fun ω ↦ a + Y T ω := by
  rw [← sigmaMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk hS]
  exact existsUnique_trim_iff_nonempty_and hm fun Q hQ ↦ (tfae_sigmaMartingaleLaws hm hS hQ).out 1 4

omit [Fintype ι] in
/-- **One law or no extreme law.** The restrictions of the equivalent σ-martingale laws to an
information set `m'` have an extreme point if and only if there is exactly one such restriction. -/
theorem existsUnique_trim_sigmaMartingaleLaws_iff_extremePoints_nonempty [Finite ι] (hm : m' ≤ m)
    (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    (∃! ν, ∃ Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T), Q.trim hm = ν) ↔
      (Set.extremePoints ℝ≥0∞ ((fun R : Measure Ω ↦ R.trim hm) ''
        sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T))).Nonempty := by
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, hu⟩
    exact ⟨_, ((tfae_sigmaMartingaleLaws hm hS hQ).out 1 2).1 fun R hR ↦ hu _ ⟨R, hR, rfl⟩⟩
  · rintro ⟨_, h⟩
    obtain ⟨Q, hQ, rfl⟩ := h.1
    have h1 : ∀ R ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T), R.trim hm = Q.trim hm :=
      ((tfae_sigmaMartingaleLaws hm hS hQ).out 1 2).2 h
    refine ⟨_, ⟨Q, hQ, rfl⟩, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    exact h1 R hR

omit [Fintype ι] [IsProbabilityMeasure P] in
/-- For locally bounded prices the equivalent σ-martingale laws on `[0, T]` are the equivalent local
martingale laws. -/
theorem sigmaMartingaleLaws_eq_localMartingaleLaws [Finite ι] [IsFiniteMeasure P]
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hSb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω)) :
    (sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)) =
      localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω := by
  have := Fintype.ofFinite ι
  refine Subset.antisymm ((sigmaMartingaleLaws_subset_separatingLaws hS).trans_eq
    (separatingLaws_admissibleGains hS hSb)) fun Q ⟨hQ, hM⟩ ↦ ⟨hQ, fun i ↦ ?_⟩
  have := hQ.isProb
  have hcQ : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  have hc (ω : Ω) : IsCadlag fun t ↦ S i (min t T) ω :=
    ((hS i).cadlag ω).comp_of_monotone_of_continuous (ψ := (min · T))
      (fun _ _ h ↦ min_le_min_right T h) (by fun_prop)
  have ha (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (S i (min t T)) :=
    ((hS i).adapted _).mono (𝓕.mono (min_le_left _ _))
  exact (isSigmaMartingale_of_isLocalMartingale (hM i)
    (fun t ↦ (ha t).sub (((hS i).adapted 0).mono (𝓕.mono zero_le)))
    fun ω ↦ (hc ω).sub .const).congr_ae ha hc (.of_forall fun ω t ↦ by simp)

/-- **Completeness seen from one local martingale law**, for locally bounded prices: the
equivalences of `tfae_sigmaMartingaleLaws` hold for the equivalent laws which make the increments of
the prices from the time `0`, stopped at `T`, local martingales. -/
theorem tfae_localMartingaleLaws (hm : m' ≤ m) (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hSb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hQ : Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) :
    List.TFAE [
      ∀ R ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω,
        R.trim hm = Q.trim hm,
      Q.trim hm ∈ Set.extremePoints ℝ≥0∞ ((fun R : Measure Ω ↦ R.trim hm) ''
        localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      ∀ f : Ω → ℝ, StronglyMeasurable[m'] f → Integrable f Q → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
          Martingale (fun t ↦ Y (min t T)) 𝓕 Q ∧ f =ᵐ[P] fun ω ↦ a + Y T ω,
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
          (∃ c, ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[P] fun ω ↦ a + Y T ω] := by
  rw [← sigmaMartingaleLaws_eq_localMartingaleLaws hS hSb] at hQ ⊢
  exact tfae_sigmaMartingaleLaws hm hS hQ

/-! ### Representation of local martingales -/

/-- **Representation of local martingales.** Let all equivalent σ-martingale laws agree with `Q` on
the events known at `T`. Then every local martingale under `Q` is on `[0, T]` a constant plus an
integral against the prices. In particular its value at the time `0` is almost surely constant. -/
theorem exists_isVectorIntegral_of_isLocalMartingale (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hQ : Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T))
    (h : ∀ R ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T),
      R.trim (𝓕.le T) = Q.trim (𝓕.le T))
    (hN : IsLocalMartingale N 𝓕 Q) :
    ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, N t ω = a + Y t ω := by
  have := hQ.1.isProb
  have hcQ : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.1.ac'
  have hrep := ((tfae_sigmaMartingaleLaws (𝓕.le T) hS hQ).out 1 3).1 h
  obtain ⟨τ, hτ, hloc⟩ := hN
  set M : ℕ → ℝ≥0 → Ω → ℝ :=
    fun n ↦ stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (N i)) (τ n) with hM
  have hMT (n : ℕ) (t : ℝ≥0) := (hloc n).1.condExp_ae_eq (min_le_right t T)
  choose a H Y hY hYM hYT using fun n ↦ hrep (M n T) ((hloc n).1.stronglyAdapted T)
    ((hloc n).1.integrable T)
  -- the stopped martingales are constants plus integrals on `[0, T]`
  have h1 (n : ℕ) : ∀ᵐ ω ∂Q, ∀ t ≤ T, M n t ω = a n + Y n t ω := by
    refine ae_forall_mem_eq_of_isRightContinuousOn (s := Iic T) (Y := fun t ω ↦ a n + Y n t ω)
      (.of_forall fun ω ↦ ((hloc n).2 ω).isRightContinuous.isRightContinuousOn)
      (.of_forall fun ω t ht ↦ continuousWithinAt_const.add
        (((hY n).cadlag ω).isRightContinuous.isRightContinuousOn t ht))
      fun t (ht : t ≤ T) ↦ ?_
    have h2 := (hloc n).1.condExp_ae_eq ht
    have h3 := ((martingale_const 𝓕 Q (a n)).add (hYM n)).condExp_ae_eq ht
    have h4 := condExp_congr_ae (m := 𝓕 t) (hQ.1.ac.ae_le (hYT n))
    simp only [Pi.add_def, min_self, min_eq_left ht] at h3
    exact h2.symm.trans (h4.trans h3)
  have hY0 (n : ℕ) : ∀ᵐ ω ∂Q, Y n 0 ω = 0 := hQ.1.ac.ae_le (hY n).zero_ae_eq
  have hM0 (n : ℕ) (t : ℝ≥0) (ω : Ω) (ht : (t : WithTop ℝ≥0) ≤ τ n ω) :
      M n t ω = {ω | ⊥ < τ n ω}.indicator (N t) ω := stoppedProcess_eq_of_le ht
  -- the starting value is constant
  have ha0 (n : ℕ) : ∀ᵐ ω ∂Q, a n = {ω | ⊥ < τ n ω}.indicator (N 0) ω := by
    filter_upwards [h1 n, hY0 n] with ω h2 h3
    rw [← hM0 n 0 ω bot_le, h2 0 zero_le, h3, add_zero]
  have hlim : ∀ᵐ ω ∂Q, Tendsto a atTop (𝓝 (N 0 ω)) := by
    filter_upwards [ae_all_iff.2 ha0, hτ.tendsto_top] with ω h2 h3
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h3.eventually (eventually_gt_nhds bot_lt_top)] with n h4
    rw [h2, indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h4)]
  obtain ⟨ω₀, hω₀⟩ := hlim.exists
  have hE : TendstoEmery 𝓕 Q (fun n ↦ stoppedProcess (Y n) fun _ ↦ (T : WithTop ℝ≥0)) atTop
      fun t ω ↦ N (min t T) ω - N 0 ω := by
    refine (tendstoEmery_iff_stoppedProcess hτ.toIsPreLocalizingSequence).2 fun k ↦ ?_
    have h2 (n : ℕ) (hn : k ≤ n) : ∀ᵐ ω ∂Q, ∀ t,
        stoppedProcess (stoppedProcess (Y n) fun _ ↦ (T : WithTop ℝ≥0)) (τ k) t ω =
          stoppedProcess (fun t ω ↦ N (min t T) ω - N 0 ω) (τ k) t ω := by
      filter_upwards [h1 n, hY0 n, ha0 n, hτ.mono] with ω h3 h4 h5 h6 t
      obtain ⟨u, hu, hZ⟩ : ∃ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ τ k ω ∧
          ∀ Z : ℝ≥0 → Ω → ℝ, stoppedProcess Z (τ k) t ω = Z u ω :=
        ⟨(min (t : WithTop ℝ≥0) (τ k ω)).untopA, by
          rw [WithTop.coe_untopA (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))]
          exact min_le_right _ _, fun _ ↦ rfl⟩
      rw [hZ, hZ, stoppedProcess_coe]
      have hv : ((min u T : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω :=
        ((WithTop.coe_le_coe.2 (min_le_left u T)).trans hu).trans (h6 hn)
      have h7 := h3 _ (min_le_right u T)
      rw [hM0 n _ ω hv, h5] at h7
      by_cases h8 : ω ∈ {ω | ⊥ < τ n ω}
      · rw [indicator_of_mem h8, indicator_of_mem h8] at h7
        linarith
      · have h9 : min u T = 0 := by
          have h10 : τ n ω = ⊥ := not_bot_lt_iff.1 h8
          rw [h10] at hv
          exact WithTop.coe_eq_zero.1 (le_bot_iff.1 hv)
        rw [h9, h4, sub_self]
    intro U ε hε
    obtain ⟨h3, h4⟩ := tendstoEmery_const (𝓕 := 𝓕) (P := Q) (l := (atTop : Filter ℕ))
      (stoppedProcess (fun t ω ↦ N (min t T) ω - N 0 ω) (τ k)) U ε hε
    refine ⟨h3.congr' ?_, h4.congr' ?_⟩ <;> filter_upwards [eventually_ge_atTop k] with n hn
    · refine emerySup_congr_ae ?_ U ε
      filter_upwards [h2 n hn] with ω h5 t
      simp only [Pi.sub_apply, h5]
    · refine measure_congr ?_
      filter_upwards [h2 n hn] with ω h5
      refine iff_of_eq (congrArg (fun x : ℝ ↦ ε ≤ ‖x‖ₑ) ?_)
      simp only [Pi.sub_apply, h5]
  have hiff {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} :
      IsVectorIntegral 𝓕 Q S H Y ↔ IsVectorIntegral 𝓕 P S H Y :=
    isVectorIntegral_iff_of_absolutelyContinuous hQ.1.ac hQ.1.ac'
  obtain ⟨G, Z, hZ, hNZ⟩ := exists_isVectorIntegral_ae_eq_of_tendstoEmery (P := Q)
    (fun n ↦ ⟨_, hiff.2 ((hY n).stoppedProcess (isStoppingTime_const 𝓕 T))⟩) hE
  refine ⟨N 0 ω₀, G, Z, hiff.1 hZ, hQ.1.ac'.ae_le ?_⟩
  filter_upwards [hNZ, hlim] with ω h2 h3 t ht
  have h4 := h2 t
  rw [min_eq_left ht] at h4
  rw [← h4, tendsto_nhds_unique hω₀ h3]
  ring

/-- **Uniqueness of the pricing law is the representation property.** Let the filtration be complete
and right-continuous, and let `Q` be an equivalent σ-martingale law for finitely many integrators.
All equivalent σ-martingale laws agree with `Q` on the events known at `T` if and only if every
local martingale under `Q` is on `[0, T]` a constant plus an integral against the prices.
Right-continuity of the filtration cannot be dropped: if nothing is known up to the time `1` and
everything afterwards, and the price is constant, then for `T > 1` every local martingale is almost
surely constant on `[0, T]`, but all equivalent laws are σ-martingale laws (not proved here). -/
theorem forall_trim_eq_iff_forall_isLocalMartingale [𝓕.IsRightContinuous]
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hQ : Q ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T)) :
    (∀ R ∈ sigmaMartingaleLaws 𝓕 P fun i t ↦ S i (min t T),
      R.trim (𝓕.le T) = Q.trim (𝓕.le T)) ↔
      ∀ N : ℝ≥0 → Ω → ℝ, IsLocalMartingale N 𝓕 Q →
        ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral 𝓕 P S H Y ∧
          ∀ᵐ ω ∂P, ∀ t ≤ T, N t ω = a + Y t ω := by
  refine ⟨fun h N hN ↦ exists_isVectorIntegral_of_isLocalMartingale hS hQ h hN,
    fun h ↦ ((tfae_sigmaMartingaleLaws (𝓕.le T) hS hQ).out 1 4).2 fun f hf hfb ↦ ?_⟩
  have := hQ.1.isProb
  have hcQ : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.1.ac'
  have hfi : Integrable f Q := hfb.integrable_of_ac_top hQ.1.ac
  have hM := martingale_condExp f 𝓕 Q
  have hNa := stronglyAdapted_cadlagModifReal hM.isRealQuasimartingale
  have hNM : Martingale (cadlagModifReal fun t ↦ Q[f | 𝓕 t]) 𝓕 Q :=
    hM.congr hNa fun t ↦ (hM.cadlagModifReal_ae_eq t).symm
  obtain ⟨a, H, Y, hY, hNY⟩ := h _ (Martingale.IsLocalMartingale hNM isCadlag_cadlagModifReal)
  have hYM : Martingale (fun t ↦ Y (min t T)) 𝓕 Q := by
    refine ((martingale_min_of_martingale hNM T).sub (martingale_const 𝓕 Q a)).congr
      (fun t ↦ (hY.adapted _).mono (𝓕.mono (min_le_left _ _))) fun t ↦ ?_
    filter_upwards [hQ.1.ac.ae_le hNY] with ω h1
    simp only [Pi.sub_apply, h1 _ (min_le_right t T)]
    ring
  have hfY : f =ᵐ[P] fun ω ↦ a + Y T ω := by
    refine hQ.1.ac'.ae_le ?_
    filter_upwards [hQ.1.ac.ae_le hNY, hM.cadlagModifReal_ae_eq T] with ω h1 h2
    rw [← h1 T le_rfl, h2, condExp_of_stronglyMeasurable (𝓕.le T) hf.stronglyMeasurable hfi]
  obtain ⟨G, Z, hZ, hZc, hZT⟩ := exists_isVectorIntegral_abs_le (c := lpNorm f ∞ P + |a|) hQ.1 hY
    hYM (by
      filter_upwards [hfY, ae_le_lpNorm_exponent_top hfb] with ω h6 h7
      rw [show Y T ω = f ω - a by rw [h6]; ring]
      exact (abs_sub _ _).trans (add_le_add h7 le_rfl))
  exact ⟨a, G, Z, hZ, ⟨_, hZc⟩, by rwa [hZT]⟩

/-! ### Markets -/

namespace Market

variable {M : Market ι Ω} [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]
  (hc : ∀ i ω, IsCadlag fun t ↦ M.deflated i (min t T) ω)
  (hSb : ∀ i, IsLocallyBounded M.𝓕 M.P (Function.uncurry (M.priceGain T i)))

include hc hSb

/-- **The second fundamental theorem for a market whose prices may jump.** Let the filtration be
complete for the law of the market, a probability, and let the price of each of the finitely many
assets, in units of the numéraire, be càdlàg on `[0, T]` and its gain since the time `0` locally
bounded. All local pricing laws agree on the information set `m'`, and there is one, if and only if
there is no free lunch with vanishing risk and every bounded claim known in `m'` is a constant plus
`∫ H dS` at `T`, for an integral bounded uniformly in time. Each side implies that the prices are
integrators. -/
theorem existsUnique_trim_localPricingLaws_iff_of_isLocallyBounded (hm : m' ≤ m) :
    (∃! ν, ∃ Q ∈ M.localPricingLaws T, Q.trim hm = ν) ↔
      Payoff.NoFreeLunchVanishingRisk M.P (M.admissibleGains T) ∧
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ M.P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧
          (∃ c, ∀ᵐ ω ∂M.P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[M.P] fun ω ↦ a + Y T ω := by
  by_cases hS : ∀ i, IsIntegrator M.𝓕 M.P (M.priceGain T i)
  · rw [← separatingLaws_admissibleGains hc hS hSb]
    exact existsUnique_trim_separatingLaws_iff_exists_isVectorIntegral hm hS
  · refine iff_of_false (fun ⟨_, ⟨Q, hQ, _⟩, _⟩ ↦ hS fun i ↦ isIntegrator_priceGain hQ i (hc i))
      fun h ↦ hS ?_
    obtain ⟨_, _, _, hY, -⟩ := h.2 (fun _ ↦ 0) measurable_const (memLp_const 0)
    exact hY.integrator

omit [Fintype ι] in
/-- The local pricing laws are the equivalent σ-martingale laws of the prices, for the prices of
`existsUnique_trim_localPricingLaws_iff_of_isLocallyBounded`. -/
theorem sigmaMartingaleLaws_eq_localPricingLaws [Finite ι] :
    (sigmaMartingaleLaws M.𝓕 M.P fun i t ↦ M.priceGain T i (min t T)) = M.localPricingLaws T := by
  have := Fintype.ofFinite ι
  suffices h : ∀ (_ : ∀ i, IsIntegrator M.𝓕 M.P (M.priceGain T i)),
      (sigmaMartingaleLaws M.𝓕 M.P fun i t ↦ M.priceGain T i (min t T)) =
        M.localPricingLaws T from Set.ext fun Q ↦ by
    refine ⟨fun hQ ↦ h (fun i ↦ ?_) ▸ hQ, fun hQ ↦
      (h fun i ↦ isIntegrator_priceGain hQ i (hc i)).symm ▸ hQ⟩
    have h1 : (fun t ↦ M.priceGain T i (min t T)) = M.priceGain T i := by
      funext t ω
      simp [priceGain]
    exact h1 ▸ (hQ.2 i).isIntegrator.of_absolutelyContinuous hQ.1.ac'
  intro hS
  have e (i : ι) : (fun t ω ↦ M.priceGain T i t ω - M.priceGain T i 0 ω) = M.priceGain T i := by
    funext t ω
    simp [priceGain]
  have hSb' (i : ι) : IsLocallyBounded M.𝓕 M.P (Function.uncurry fun t ω ↦
      M.priceGain T i t ω - M.priceGain T i 0 ω) := (e i).symm ▸ hSb i
  rw [sigmaMartingaleLaws_eq_localMartingaleLaws hS hSb',
    ← MathFinLib.separatingLaws_admissibleGains hS hSb']
  exact separatingLaws_admissibleGains hc hS hSb

/-- **Completeness of a market seen from one local pricing law** `Q`, for prices as in
`existsUnique_trim_localPricingLaws_iff_of_isLocallyBounded`. The following are equivalent: all
local pricing laws agree with `Q` on the information set `m'`; the restriction of `Q` to `m'` is an
extreme point of their restrictions; every `Q`-integrable claim known in `m'` is a constant plus
`∫ H dS` at `T`, for an integral which is a martingale on `[0, T]` under `Q`; every bounded claim
known in `m'` is a constant plus `∫ H dS` at `T`, for an integral bounded uniformly in time. -/
theorem tfae_localPricingLaws (hm : m' ≤ m) (hQ : Q ∈ M.localPricingLaws T) :
    List.TFAE [
      ∀ R ∈ M.localPricingLaws T, R.trim hm = Q.trim hm,
      Q.trim hm ∈ Set.extremePoints ℝ≥0∞ ((fun R : Measure Ω ↦ R.trim hm) '' M.localPricingLaws T),
      ∀ f : Ω → ℝ, StronglyMeasurable[m'] f → Integrable f Q → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧
          Martingale (fun t ↦ Y (min t T)) M.𝓕 Q ∧ f =ᵐ[M.P] fun ω ↦ a + Y T ω,
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ M.P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧
          (∃ c, ∀ᵐ ω ∂M.P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[M.P] fun ω ↦ a + Y T ω] := by
  have hS (i : ι) := isIntegrator_priceGain hQ i (hc i)
  rw [← sigmaMartingaleLaws_eq_localPricingLaws hc hSb] at hQ ⊢
  exact tfae_sigmaMartingaleLaws hm hS hQ

end Market

namespace Market

/-- **The second fundamental theorem with the strategies of the first one**, for continuous prices.
Let the deflated prices be continuous on `[0, T]`. All local pricing laws have the same restriction
to the information set `m'`, and there is one, if and only if there is no free lunch with vanishing
risk for the admissible gains of general predictable strategies and every bounded claim known in
`m'` is a constant plus `∫ H dS` at `T`, for an integral bounded uniformly in time. Each side
implies that the prices are integrators. It is the case of continuous prices of
`existsUnique_trim_localPricingLaws_iff_of_isLocallyBounded`. -/
theorem existsUnique_trim_localPricingLaws_iff_admissibleGains {M : Market ι Ω}
    [IsProbabilityMeasure M.P] [M.𝓕.IsComplete M.P]
    (hc : ∀ i ω, ContinuousOn (fun t ↦ M.deflated i t ω) (Icc 0 T)) (hm : m' ≤ m) :
    (∃! ν, ∃ Q ∈ M.localPricingLaws T, Q.trim hm = ν) ↔
      Payoff.NoFreeLunchVanishingRisk M.P (M.admissibleGains T) ∧
      ∀ f : Ω → ℝ, Measurable[m'] f → MemLp f ∞ M.P → ∃ (a : ℝ) (H : ι → ℝ≥0 × Ω → ℝ)
        (Y : ℝ≥0 → Ω → ℝ), IsVectorIntegral M.𝓕 M.P (M.priceGain T) H Y ∧
          (∃ c, ∀ᵐ ω ∂M.P, ∀ t, |Y t ω| ≤ c) ∧ f =ᵐ[M.P] fun ω ↦ a + Y T ω :=
  existsUnique_trim_localPricingLaws_iff_of_isLocallyBounded
    (fun i ω ↦ (continuous_deflated_min hc i ω).isCadlag)
    (fun i ↦ isLocallyBounded_of_continuous (M.stronglyAdapted_priceGain T i)
      fun ω ↦ continuous_priceGain (continuous_deflated_min hc i ω)) hm

end Market

end MathFinLib
