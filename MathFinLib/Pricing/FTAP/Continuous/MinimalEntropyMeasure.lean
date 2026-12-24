/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.DelbaenSchachermayer
public import MathFinLib.Probability.Brownian.ExitTime
public import MathFinLib.Probability.Laws.Entropy.LogDensityClosure
public import MathFinLib.Probability.Martingales.Semimartingale.MartingaleGains

/-!
# The local martingale law of least entropy

Let finitely many prices `S i` be integrators for a probability `P` and a complete filtration, with
increments `S i t - S i 0` that are locally bounded. The paths may jump. Suppose that some local
martingale law on `[0, T]` is equivalent to `P` and has finite entropy with respect to `P`. The
module finds the law of least entropy among the local martingale laws, and the form of its density.

* It exists, is unique, and is equivalent to `P`.
* **The density is the exponential of a gain from trade**: `log (dQ/dP) = H(Q|P) + ∫₀ᵀ H dS`. The
  gain `∫ H dS` is a martingale on `[0, T]` under every local martingale law of finite entropy.
* Conversely, a local martingale law of finite entropy whose density is proportional to the
  exponential of such a gain has the least entropy.

Laws which are only absolutely continuous are included on both sides: the least entropy is taken
over them, and the gain is a martingale under them. The strategies are the same if only equivalent
laws are considered (`entropyMartingaleGains_eq_equiv`).

**The proof.** A law `Q ≪ P` is a local martingale law exactly if all bounded gains have the mean
zero, so the local martingale laws of finite entropy are given by moment constraints. For these the
log-density of the entropy projection `Q` is a constant plus a limit in `L¹(Q)` of bounded gains
(`IsMinEntropy.exists_tendsto_integral_abs_llr_sub`). Bounded gains are martingales under `Q`, and
the martingales among the stochastic integrals are closed in `L¹(Q)`, so the limit is the gain `Y T`
of one strategy. Since `exp (-Y T)` is a multiple of `dP/dQ`, it is integrable under `Q`. So the
maximum of `-Y` is integrable under each law `Q'` of finite entropy, and `Y` is a supermartingale
under `Q'`. By Csiszár's inequality the mean of `Y T` under `Q'` is not negative, so `Y` is a
martingale.

## Main definitions

* `finiteEntropyMartingaleLaws`: the local martingale laws on `[0, T]` of finite entropy, absolutely
  continuous but not necessarily equivalent.
* `boundedGains`: the final gains of strategies whose gain is bounded on `[0, T]`.
* `entropyMartingaleGains`: the final gains of strategies whose gain is a martingale on `[0, T]`
  under every local martingale law of finite entropy.

## Main results

* `isLocalMartingale_iff_boundedGains`: local martingale laws by the means of bounded gains.
* `existsUnique_isMinEntropy_finiteEntropyMartingaleLaws`,
  `IsMinEntropy.isEquivProbMeasure_of_finiteEntropyMartingaleLaws`: existence, uniqueness and
  equivalence.
* `IsMinEntropy.exists_isVectorIntegral_llr_eq`: the log-density is the least entropy plus a gain.
* `IsMinEntropy.isGLB_integral_exp_boundedGains`: the least entropy as an infimum of `E[exp g]`
  over the bounded gains.
* `isMinEntropy_finiteEntropyMartingaleLaws_iff`: the law of least entropy is the one whose density
  is proportional to the exponential of a gain in `entropyMartingaleGains`.
* `IsMinEntropy.klDiv_add_klDiv_of_finiteEntropyMartingaleLaws`: the entropy of a local martingale
  law is its entropy relative to the law of least entropy plus the least entropy.
* `entropyMartingaleGains_eq_equiv`: the equivalent laws define the same strategies.
* `exists_boundedGains_neg_le`: for continuous prices a bounded gain can be stopped at a given loss.

## References

* [Y. Kabanov and C. Stricker, *On the optimal portfolio for the exponential utility maximization:
  remarks to the six-author paper*][KabanovStricker2002]
* [F. Delbaen, P. Grandits, T. Rheinländer, D. Samperi, M. Schweizer and C. Stricker, *Exponential
  hedging and entropic penalties*][DelbaenGranditsRheinlanderSamperiSchweizerStricker2002]
* [I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*][Csiszar1975]

## Tags

minimal entropy martingale measure, entropy projection, local martingale measure, relative entropy,
stochastic integral, incomplete market, JEL G13, MSC 60G44, MSC 60H05, MSC 91G20, MSC 94A17
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology
open scoped NNReal ENNReal

namespace MathFinLib

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P Q Q₀ : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {S : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 × Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ}
  {g : Ω → ℝ} {T : ℝ≥0} {c : ℝ}

/-! ### Laws and gains -/

omit [Fintype ι] in
/-- **The local martingale laws of finite entropy**: the probabilities `Q` with a finite relative
entropy `klDiv Q P` under which the increments of the prices from the time `0`, stopped at `T`, are
local martingales. They are absolutely continuous with respect to `P`, and need not be
equivalent. -/
def finiteEntropyMartingaleLaws (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ klDiv Q P ≠ ∞ ∧
    ∀ i, IsLocalMartingale (fun t ω ↦ S i (min t T) ω - S i 0 ω) 𝓕 Q}

omit [Fintype ι] in
/-- An equivalent local martingale law of finite entropy is in `finiteEntropyMartingaleLaws`. -/
theorem mem_finiteEntropyMartingaleLaws_of_mem
    (hQ : Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω)
    (hfin : klDiv Q P ≠ ∞) : Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T :=
  ⟨hQ.1.isProb, hfin, hQ.2⟩

/-- The gains at the time `T` of the strategies whose gain process is bounded on `[0, T]`, from
above and from below. -/
def boundedGains (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    Set (Ω → ℝ) :=
  {g | ∃ H Y c, IsVectorIntegral 𝓕 P S H Y ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, |Y t ω| ≤ c) ∧ g = Y T}

/-- Bounded gains are admissible. -/
theorem boundedGains_subset_admissibleGains :
    boundedGains 𝓕 P S T ⊆ admissibleGains 𝓕 P S T := by
  rintro _ ⟨G, Y, c, hY, hc, rfl⟩
  exact ⟨c, Y, ⟨⟨G, hY⟩, hc.mono fun ω h t ht ↦ (abs_le.1 (h t ht)).1⟩, rfl⟩

/-- The gains at the time `T` of the strategies whose gain process is a martingale on `[0, T]` under
every local martingale law of finite entropy. -/
def entropyMartingaleGains (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (S : ι → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) : Set (Ω → ℝ) :=
  {g | ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧
    (∀ Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T, Martingale (fun t ↦ Y (min t T)) 𝓕 Q) ∧ g = Y T}

section Finite

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- A gain frozen at `T` is an integral against the prices stopped at `T`. -/
private lemma isVectorIntegral_min (hY : IsVectorIntegral 𝓕 P S H Y) (T : ℝ≥0) :
    IsVectorIntegral 𝓕 P (fun i ↦ stoppedProcess (S i) fun _ ↦ (T : WithTop ℝ≥0)) H
      fun t ↦ Y (min t T) := by
  have hT := isStoppingTime_const 𝓕 T
  have h := (isVectorIntegral_stoppedProcess_iff hY.integrator hY.predictable hT).2
    (hY.stoppedProcess hT)
  rwa [stoppedProcess_coe_const] at h

omit [Fintype ι] [IsFiniteMeasure P] in
/-- Under an equivalent local martingale law the prices stopped at `T` are σ-martingales. -/
private lemma isSigmaMartingale_stoppedProcess (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hQ : Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) (i : ι) :
    IsSigmaMartingale 𝓕 Q (stoppedProcess (S i) fun _ ↦ (T : WithTop ℝ≥0)) := by
  obtain ⟨hQ, hM⟩ := hQ
  have := hQ.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.ac'
  have hT := (hS i).stoppedProcess (isStoppingTime_const 𝓕 T)
  have e (t : ℝ≥0) (ω : Ω) :
      stoppedProcess (S i) (fun _ ↦ (T : WithTop ℝ≥0)) t ω = S i (min t T) ω :=
    stoppedProcess_coe (S i) (fun _ ↦ T) t ω
  refine (isSigmaMartingale_of_isLocalMartingale (hM i) (fun t ↦ ?_) fun ω ↦ ?_).congr_ae
    hT.adapted hT.cadlag (.of_forall fun ω t ↦ ?_)
  · exact (((hS i).adapted _).mono (𝓕.mono (min_le_left t T))).sub
      (((hS i).adapted 0).mono (𝓕.mono zero_le))
  · refine IsCadlag.sub ?_ .const
    simpa only [e] using hT.cadlag ω
  · change S i (min t T) ω - S i 0 ω - (S i (min 0 T) ω - S i 0 ω) = _
    rw [e, e, min_eq_left (zero_le (a := T)), sub_self, sub_zero]

/-- **Bounded gains are martingales** on `[0, T]` under every equivalent local martingale law. -/
theorem martingale_min_of_forall_abs_le
    (hQ : Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω)
    (hY : IsVectorIntegral 𝓕 P S H Y) (hc : ∀ᵐ ω ∂P, ∀ t ≤ T, |Y t ω| ≤ c) :
    Martingale (fun t ↦ Y (min t T)) 𝓕 Q := by
  have := hQ.1.isProb
  have : 𝓕.IsComplete Q := .of_absolutelyContinuous hQ.1.ac'
  have hs := isSigmaMartingale_stoppedProcess hY.integrator hQ
  have hZ := (isVectorIntegral_iff_of_absolutelyContinuous hQ.1.ac hQ.1.ac').2
    (isVectorIntegral_min hY T)
  have hb : ∀ᵐ ω ∂Q, ∀ t ≤ T, |Y t ω| ≤ c := hQ.1.ac.ae_le hc
  have h1 := hZ.supermartingale_of_le hs fun _ ↦ ⟨fun _ ↦ -c, integrable_const _,
    hb.mono fun ω hω t _ ↦ (abs_le.1 (hω _ (min_le_right t T))).1⟩
  obtain ⟨G, hG⟩ := hZ.exists_smul (-1)
  have h2 := hG.supermartingale_of_le hs fun _ ↦ ⟨fun _ ↦ -c,
    integrable_const _, hb.mono fun ω hω t _ ↦ by
      have h := (abs_le.1 (hω _ (min_le_right t T))).2
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith⟩
  refine martingale_iff.2 ⟨h1, ?_⟩
  simpa only [neg_smul, one_smul, neg_neg] using h2.neg

theorem boundedGains_add_mem {f g : Ω → ℝ} (hf : f ∈ boundedGains 𝓕 P S T)
    (hg : g ∈ boundedGains 𝓕 P S T) : f + g ∈ boundedGains 𝓕 P S T := by
  obtain ⟨H, Y, a, hY, hYa, rfl⟩ := hf
  obtain ⟨G, Z, b, hZ, hZb, rfl⟩ := hg
  refine ⟨_, _, a + b, hY.add_smul hZ 1, ?_, by rw [one_smul]; rfl⟩
  filter_upwards [hYa, hZb] with ω h1 h2 t ht
  rw [one_smul]
  exact (abs_add_le _ _).trans (add_le_add (h1 t ht) (h2 t ht))

theorem boundedGains_smul_mem (a : ℝ) (hg : g ∈ boundedGains 𝓕 P S T) :
    a • g ∈ boundedGains 𝓕 P S T := by
  obtain ⟨H, Y, c, hY, hYc, rfl⟩ := hg
  obtain ⟨G, hG⟩ := hY.exists_smul a
  refine ⟨G, _, |a| * c, hG, hYc.mono fun ω h1 t ht ↦ ?_, rfl⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h1 t ht) (abs_nonneg a)

/-- **The bounded gains form a linear space.** -/
def boundedGainsSubmodule (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) : Submodule ℝ (Ω → ℝ) where
  carrier := boundedGains 𝓕 P S T
  zero_mem' :=
    have ⟨H, hH⟩ := (isAdmissibleGain_zero hS T).exists_integrand
    ⟨H, 0, 0, hH, .of_forall fun ω t _ ↦ by simp, rfl⟩
  add_mem' := boundedGains_add_mem
  smul_mem' a _ := boundedGains_smul_mem a

/-! ### Local martingale laws by bounded gains -/

/-- A bounded gain satisfies the martingale identity if all bounded gains have the mean zero. -/
private lemma setIntegral_eq_of_boundedGains [IsProbabilityMeasure Q] (hac : Q ≪ P)
    (hQ : ∀ g ∈ boundedGains 𝓕 P S T, ∫ ω, g ω ∂Q = 0)
    (hY : IsVectorIntegral 𝓕 P S H Y) (hc : ∀ t ω, |Y t ω| ≤ c) {s u : ℝ≥0} (hsu : s ≤ u)
    (hu : u ≤ T) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, Y s ω ∂Q = ∫ ω in A, Y u ω ∂Q := by
  obtain ⟨G, Z, hG, hZ⟩ := hY.exists_between hsu hA
  have hZb : ∀ᵐ ω ∂P, ∀ t ≤ T, |Z t ω| ≤ 2 * c := by
    filter_upwards [hZ] with ω hω t _
    rw [hω t, two_mul]
    have h := norm_indicator_le_norm_self (s := A) (fun ω ↦ Y (min t u) ω - Y (min t s) ω) ω
    simp only [Real.norm_eq_abs] at h
    exact h.trans ((abs_sub _ _).trans (add_le_add (hc _ _) (hc _ _)))
  have h0 : ∫ ω, Z T ω ∂Q = 0 := hQ _ ⟨G, Z, 2 * c, hG, hZb, rfl⟩
  have hi (t : ℝ≥0) : Integrable (Y t) Q :=
    .of_bound ((hY.adapted t).mono (𝓕.le t)).aestronglyMeasurable c (.of_forall (hc t))
  have e : ∫ ω, Z T ω ∂Q = ∫ ω in A, (Y u ω - Y s ω) ∂Q := by
    rw [← integral_indicator (𝓕.le s _ hA)]
    refine integral_congr_ae (hac.ae_le ?_)
    filter_upwards [hZ] with ω hω
    rw [hω T, min_eq_right hu, min_eq_right (hsu.trans hu)]
  rw [e, integral_sub (hi u).integrableOn (hi s).integrableOn] at h0
  linarith

omit [Fintype ι] [𝓕.IsComplete P] [IsFiniteMeasure P] in
/-- Let the increments of a price be bounded up to localising times for `P`. Then the price stopped
at `T` and at these times is bounded, and under a law `Q ≪ P` the price stopped at `T` is a local
martingale exactly if it is a martingale up to each of these times. -/
private lemma isLocalMartingale_iff_stopped (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    [IsFiniteMeasure Q] (hac : Q ≪ P) (i : ι) {ρ : ℕ → Ω → WithTop ℝ≥0} {c : ℕ → ℝ}
    (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hc : ∀ n ω (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω → |S i t ω - S i 0 ω| ≤ c n) :
    (∀ n t ω, |stoppedProcess (fun t ω ↦ S i (min t T) ω - S i 0 ω) (ρ n) t ω| ≤ |c n|) ∧
      (IsLocalMartingale (fun t ω ↦ S i (min t T) ω - S i 0 ω) 𝓕 Q ↔
        ∀ n, Martingale (stoppedProcess (fun t ω ↦ S i (min t T) ω - S i 0 ω) (ρ n)) 𝓕 Q) := by
  have hb (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      |stoppedProcess (fun t ω ↦ S i (min t T) ω - S i 0 ω) (ρ n) t ω| ≤ |c n| := by
    set u := (min (t : WithTop ℝ≥0) (ρ n ω)).untopA
    change |S i (min u T) ω - S i 0 ω| ≤ _
    rcases eq_zero_or_pos (min u T) with h0 | h0
    · rw [h0, sub_self, abs_zero]
      exact abs_nonneg _
    · refine (hc n ω _ h0 ?_).trans (le_abs_self _)
      exact (WithTop.coe_le_coe.2 (min_le_left u T)).trans
        ((coe_untopA_min _ _).trans_le (min_le_right _ _))
  exact ⟨hb, isLocalMartingale_iff_forall_martingale_stoppedProcess (c := fun n ↦ |c n|)
    (fun t ↦ (((hS i).adapted _).mono (𝓕.mono (min_le_left t T))).sub
      (((hS i).adapted 0).mono (𝓕.mono zero_le)))
    (fun ω ↦ IsCadlag.sub (((hS i).cadlag ω).comp_of_monotone_of_continuous (ψ := (min · T))
      (fun _ _ h ↦ min_le_min_right T h) (by fun_prop)) .const)
    (fun ω ↦ by simp) ⟨⟨hρ.isStoppingTime, hac.ae_le hρ.tendsto_top⟩, hac.ae_le hρ.mono⟩ hb⟩

omit [Fintype ι] [𝓕.IsComplete P] [IsFiniteMeasure P] in
/-- **Mixtures of local martingale laws** are local martingale laws, for prices with locally bounded
increments and laws which are absolutely continuous with respect to one measure. -/
theorem isLocalMartingale_smul_add_measure (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (i : ι)
    (hb : IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    [IsFiniteMeasure Q] [IsFiniteMeasure Q₀] (hac : Q ≪ P) (hac₀ : Q₀ ≪ P) {a b : ℝ≥0∞}
    (ha : a ≠ ∞) (hb' : b ≠ ∞)
    (hQ : IsLocalMartingale (fun t ω ↦ S i (min t T) ω - S i 0 ω) 𝓕 Q)
    (hQ₀ : IsLocalMartingale (fun t ω ↦ S i (min t T) ω - S i 0 ω) 𝓕 Q₀) :
    IsLocalMartingale (fun t ω ↦ S i (min t T) ω - S i 0 ω) 𝓕 (a • Q + b • Q₀) := by
  obtain ⟨ρ, c, hρ, hc⟩ := hb
  have := Q.smul_finite ha
  have := Q₀.smul_finite hb'
  refine (isLocalMartingale_iff_stopped hS (.add_left (hac.smul_left a) (hac₀.smul_left b)) i hρ
    hc).2.2 fun n ↦ ?_
  exact ((isLocalMartingale_iff_stopped hS hac i hρ hc).2.1 hQ n).smul_add_measure ha hb'
    ((isLocalMartingale_iff_stopped hS hac₀ i hρ hc).2.1 hQ₀ n)

/-- **Bounded gains are martingales under absolutely continuous laws too.** Let the prices be
integrators with locally bounded increments, and let some local martingale law be equivalent to the
finite measure `P`. If `Q ≪ P` is a probability under which the increments of the prices, stopped at
`T`, are local martingales, then every gain that is bounded on `[0, T]` is a martingale on `[0, T]`
under `Q`. -/
theorem martingale_min_of_isLocalMartingale_of_forall_abs_le
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hQ₀ : Q₀ ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω)
    [IsProbabilityMeasure Q] (hac : Q ≪ P)
    (hQ : ∀ i, IsLocalMartingale (fun t ω ↦ S i (min t T) ω - S i 0 ω) 𝓕 Q)
    (hY : IsVectorIntegral 𝓕 P S H Y) (hc : ∀ᵐ ω ∂P, ∀ t ≤ T, |Y t ω| ≤ c) :
    Martingale (fun t ↦ Y (min t T)) 𝓕 Q := by
  have := hQ₀.1.isProb
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have h2' : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  -- the mixture with the equivalent law is equivalent
  have hP : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Q + (2⁻¹ : ℝ≥0∞) • Q₀) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hmix : (2⁻¹ : ℝ≥0∞) • Q + (2⁻¹ : ℝ≥0∞) • Q₀
      ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω :=
    ⟨⟨hP, .add_left (hac.smul_left _) (hQ₀.1.ac.smul_left _),
      (hQ₀.1.ac'.trans (Measure.absolutelyContinuous_smul h2)).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))⟩, fun i ↦
      isLocalMartingale_smul_add_measure hY.integrator i (hb i) hac hQ₀.1.ac h2' h2' (hQ i)
        (hQ₀.2 i)⟩
  exact (martingale_min_of_forall_abs_le hmix hY hc).of_smul_add_measure h2 h2' h2'
    (martingale_min_of_forall_abs_le hQ₀ hY hc)

/-- A gain which is a martingale on `[0, T]` under `Q ≪ P` has the mean zero. -/
private lemma integral_eq_zero_of_martingale_min
    [IsProbabilityMeasure Q] (hac : Q ≪ P) (hY : IsVectorIntegral 𝓕 P S H Y)
    (hM : Martingale (fun t ↦ Y (min t T)) 𝓕 Q) :
    Integrable (Y T) Q ∧ ∫ ω, Y T ω ∂Q = 0 := by
  refine ⟨by simpa only [min_self] using hM.integrable T, ?_⟩
  have e := hM.setIntegral_eq (zero_le (a := T)) .univ
  simp only [setIntegral_univ, min_self, min_eq_left (zero_le (a := T))] at e
  rw [← e]
  exact integral_eq_zero_of_ae (hac.ae_le hY.zero_ae_eq)

/-- **Local martingale laws are the laws under which bounded gains have the mean zero.** Let the
prices be integrators with locally bounded increments, and let some local martingale law be
equivalent to the finite measure `P`. Then a probability `Q ≪ P` makes the increments of all prices,
stopped at `T`, local martingales if and only if every bounded gain on `[0, T]` has the mean zero
under `Q`. -/
theorem isLocalMartingale_iff_boundedGains (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hQ₀ : Q₀ ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω)
    [IsProbabilityMeasure Q] (hac : Q ≪ P) :
    (∀ i, IsLocalMartingale (fun t ω ↦ S i (min t T) ω - S i 0 ω) 𝓕 Q) ↔
      ∀ g ∈ boundedGains 𝓕 P S T, ∫ ω, g ω ∂Q = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · rintro _ ⟨H, Y, c, hY, hc, rfl⟩
    exact (integral_eq_zero_of_martingale_min hac hY
      (martingale_min_of_isLocalMartingale_of_forall_abs_le hb hQ₀ hac h hY hc)).2
  · obtain ⟨ρ, c, hρ, hc⟩ := hb i
    obtain ⟨hWc, hiff⟩ := isLocalMartingale_iff_stopped (T := T) hS hac i hρ hc
    refine hiff.2 fun n ↦ ?_
    have hW := ((isVectorIntegral_single hS i).stoppedProcess
      (hρ.isStoppingTime n)).stoppedProcess (isStoppingTime_const 𝓕 T)
    have e : stoppedProcess (stoppedProcess (fun t ω ↦ S i t ω - S i 0 ω) (ρ n))
        (fun _ ↦ (T : WithTop ℝ≥0))
          = stoppedProcess (fun t ω ↦ S i (min t T) ω - S i 0 ω) (ρ n) := by
      funext t ω
      rw [stoppedProcess_coe]
      change S i (min ((min t T : ℝ≥0) : WithTop ℝ≥0) (ρ n ω)).untopA ω - S i 0 ω
        = S i (min (min (t : WithTop ℝ≥0) (ρ n ω)).untopA T) ω - S i 0 ω
      congr 2
      symm
      rw [← WithTop.coe_inj, WithTop.coe_min, coe_untopA_min, coe_untopA_min, WithTop.coe_min,
        min_right_comm]
    rw [e] at hW
    refine martingale_iff_setIntegral_eq.2 ⟨hW.adapted, fun t ↦ .of_bound
      ((hW.adapted t).mono (𝓕.le t)).aestronglyMeasurable |c n| (.of_forall (hWc n t)),
      fun s t hst A hA ↦ ?_⟩
    have hf (t : ℝ≥0) : stoppedProcess (fun t ω ↦ S i (min t T) ω - S i 0 ω) (ρ n) t
        = stoppedProcess (fun t ω ↦ S i (min t T) ω - S i 0 ω) (ρ n) (min t T) := by
      rw [← e]
      funext ω
      rw [stoppedProcess_coe, stoppedProcess_coe, min_assoc, min_self]
    rcases le_total s T with hs | hs
    · rw [hf t]
      exact setIntegral_eq_of_boundedGains hac h hW (hWc n) (le_min hst hs) (min_le_right _ _) hA
    · rw [hf t, hf s, min_eq_right hs, min_eq_right (hs.trans hst)]

end Finite

/-! ### The law of least entropy -/

/-- Bounded gains have all exponential moments. -/
theorem integrable_exp_mul_of_mem_boundedGains [IsFiniteMeasure P]
    (hg : g ∈ boundedGains 𝓕 P S T) (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * g ω)) P := by
  obtain ⟨H, Y, c, hY, hc, rfl⟩ := hg
  refine .of_bound (Real.continuous_exp.comp_stronglyMeasurable
    (((hY.adapted T).mono (𝓕.le T)).const_mul t)).aestronglyMeasurable (Real.exp (|t| * c)) ?_
  filter_upwards [hc] with ω hω
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hω T le_rfl) (abs_nonneg t)

section LeastEntropy

variable [IsProbabilityMeasure P] [𝓕.IsComplete P]

section

variable (hS : ∀ i, IsIntegrator 𝓕 P (S i))
  (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))

include hS hb

/-- The local martingale laws of finite entropy are the laws of finite entropy which satisfy the
moment constraints of the bounded gains. -/
theorem mem_finiteEntropyMartingaleLaws_iff
    (hQ₀ : Q₀ ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) :
    Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T ↔
      Q ∈ momentLaws id (boundedGains 𝓕 P S T) ∧ klDiv Q P ≠ ∞ := by
  have hi (h : IsProbabilityMeasure Q) (hac : Q ≪ P) (g : Ω → ℝ) (hg : g ∈ boundedGains 𝓕 P S T) :
      Integrable g Q := by
    obtain ⟨H, Y, c, hY, hc, rfl⟩ := hg
    exact .of_bound ((hY.adapted T).mono (𝓕.le T)).aestronglyMeasurable c
      (hac.ae_le (hc.mono fun ω hω ↦ hω T le_rfl))
  constructor
  · rintro ⟨h, hfin, hQ⟩
    have hac := (klDiv_ne_top_iff.1 hfin).1
    exact ⟨⟨h, fun g hg ↦
      ⟨hi h hac g hg, (isLocalMartingale_iff_boundedGains hS hb hQ₀ hac).1 hQ g hg⟩⟩, hfin⟩
  · rintro ⟨⟨h, hQ⟩, hfin⟩
    exact ⟨h, hfin, (isLocalMartingale_iff_boundedGains hS hb hQ₀ (klDiv_ne_top_iff.1 hfin).1).2
      fun g hg ↦ (hQ g hg).2⟩

/-- The local martingale laws of finite entropy and the moment laws of the bounded gains have the
same law of least entropy. -/
private lemma isMinEntropy_iff_momentLaws
    (hQ₀ : Q₀ ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) :
    IsMinEntropy (finiteEntropyMartingaleLaws 𝓕 P S T) P Q ↔
      IsMinEntropy (momentLaws id (boundedGains 𝓕 P S T)) P Q := by
  have h (Q : Measure Ω) := mem_finiteEntropyMartingaleLaws_iff (Q := Q) hS hb hQ₀
  refine ⟨fun hQ ↦ ⟨((h Q).1 hQ.mem).1, hQ.klDiv_ne_top, fun Q' hQ' ↦ ?_⟩,
    fun hQ ↦ ⟨(h Q).2 ⟨hQ.mem, hQ.klDiv_ne_top⟩, hQ.klDiv_ne_top, fun Q' hQ' ↦
      hQ.klDiv_le _ ((h Q').1 hQ').1⟩⟩
  by_cases hfin : klDiv Q' P = ∞
  · exact hfin ▸ le_top
  · exact hQ.klDiv_le _ ((h Q').2 ⟨hQ', hfin⟩)

omit [Fintype ι] in
/-- **The local martingale law of least entropy exists and is unique.** Let finitely many prices be
integrators for the probability `P` and a complete filtration, with locally bounded increments.
Suppose that some local martingale law on `[0, T]` is equivalent to `P` and has finite entropy. Then
exactly one of the local martingale laws of finite entropy has the least entropy. -/
theorem existsUnique_isMinEntropy_finiteEntropyMartingaleLaws [Finite ι]
    (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      klDiv Q P ≠ ∞) :
    ∃! Q, IsMinEntropy (finiteEntropyMartingaleLaws 𝓕 P S T) P Q := by
  have := Fintype.ofFinite ι
  obtain ⟨Q₀, hQ₀, hfin⟩ := hne
  simp only [isMinEntropy_iff_momentLaws hS hb hQ₀]
  exact existsUnique_isMinEntropy_momentLaws (fun _ hg ↦ integrable_exp_mul_of_mem_boundedGains hg)
    ⟨Q₀, ((mem_finiteEntropyMartingaleLaws_iff hS hb hQ₀).1
      (mem_finiteEntropyMartingaleLaws_of_mem hQ₀ hfin)).1, hfin⟩

omit [Fintype ι] in
/-- **The local martingale law of least entropy is equivalent to `P`**, under the hypotheses of the
existence theorem. -/
theorem IsMinEntropy.isEquivProbMeasure_of_finiteEntropyMartingaleLaws [Finite ι]
    (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      klDiv Q P ≠ ∞)
    (hQ : IsMinEntropy (finiteEntropyMartingaleLaws 𝓕 P S T) P Q) : IsEquivProbMeasure P Q := by
  have := Fintype.ofFinite ι
  obtain ⟨Q₀, hQ₀, hfin⟩ := hne
  have := hQ.mem.1
  have := hQ₀.1.isProb
  have h := (isMinEntropy_iff_momentLaws hS hb hQ₀).1 hQ
  exact ⟨hQ.mem.1, hQ.ac, hQ₀.1.ac'.trans (h.absolutelyContinuous (convex_momentLaws _ _)
    ((mem_finiteEntropyMartingaleLaws_iff hS hb hQ₀).1
      (mem_finiteEntropyMartingaleLaws_of_mem hQ₀ hfin)).1 hfin)⟩

/-- **The log-density of the local martingale law of least entropy is a gain from trade.** Let
finitely many prices be integrators for the probability `P` and a complete filtration, with locally
bounded increments, and suppose that some local martingale law on `[0, T]` is equivalent to `P` and
has finite entropy. If `Q` has the least entropy, then

`log (dQ/dP) = H(Q|P) + Y T`

almost surely, for a gain `Y = ∫ H dS` which is a martingale on `[0, T]` under every local
martingale law of finite entropy. -/
theorem IsMinEntropy.exists_isVectorIntegral_llr_eq
    (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      klDiv Q P ≠ ∞)
    (hQ : IsMinEntropy (finiteEntropyMartingaleLaws 𝓕 P S T) P Q) :
    ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧
      (∀ Q' ∈ finiteEntropyMartingaleLaws 𝓕 P S T, Martingale (fun t ↦ Y (min t T)) 𝓕 Q') ∧
      llr Q P =ᵐ[P] fun ω ↦ (klDiv Q P).toReal + Y T ω := by
  have hequiv := hQ.isEquivProbMeasure_of_finiteEntropyMartingaleLaws hS hb hne
  have hprob := hequiv.isProb
  have hcomp : 𝓕.IsComplete Q := .of_absolutelyContinuous hequiv.ac'
  have hQl : Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω :=
    ⟨hequiv, hQ.mem.2.2⟩
  have hmem (Q' : Measure Ω) := mem_finiteEntropyMartingaleLaws_iff (Q := Q') hS hb hQl
  have hmin := (isMinEntropy_iff_momentLaws hS hb hQl).1 hQ
  have hconv := convex_momentLaws (id : (Ω → ℝ) → Ω → ℝ) (boundedGains 𝓕 P S T)
  -- the log-density is a limit of bounded gains, which are martingales under `Q`
  obtain ⟨g, hg, hlim⟩ := hmin.exists_tendsto_integral_abs_llr_sub
  have hg' (n : ℕ) : g n ∈ boundedGains 𝓕 P S T := by
    have h := Submodule.span_le.2 (show id '' boundedGains 𝓕 P S T
      ⊆ (boundedGainsSubmodule hS T : Set (Ω → ℝ)) by rw [image_id]; exact subset_rfl) (hg n)
    exact h
  choose Hn Yn cn hYn hcn hgn using hg'
  have hl : Integrable (llr Q P) Q := hmin.integrable_llr hconv hmin.mem hmin.klDiv_ne_top
  have hYQ (n : ℕ) := (isVectorIntegral_iff_of_absolutelyContinuous hequiv.ac hequiv.ac').2 (hYn n)
  have hMn (n : ℕ) := martingale_min_of_forall_abs_le hQl (hYn n) (hcn n)
  obtain ⟨H, Y, hY, hM, hYf⟩ := exists_isVectorIntegral_martingale_min_of_tendsto
    (f := fun ω ↦ llr Q P ω - (klDiv Q P).toReal) (fun n ↦ ⟨_, hYQ n⟩) hMn (by
      have h1 := ENNReal.tendsto_ofReal hlim
      rw [ENNReal.ofReal_zero] at h1
      refine h1.congr fun n ↦ ?_
      have hi : Integrable (Yn n T) Q := by simpa only [min_self] using (hMn n).integrable T
      have hi' : Integrable (Yn n T - fun ω ↦ llr Q P ω - (klDiv Q P).toReal) Q :=
        hi.sub (hl.sub (integrable_const _))
      rw [eLpNorm_one_eq_lintegral_eNorm hi'.1, ← ofReal_integral_norm_eq_lintegral_eNorm hi']
      congr 1
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [hgn, Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_sub_comm])
  refine ⟨H, Y, (isVectorIntegral_iff_of_absolutelyContinuous hequiv.ac hequiv.ac').1 hY, ?_,
    hequiv.ac'.ae_le (hYf.mono fun ω hω ↦ by simp only [hω]; ring)⟩
  -- `exp (-Y T)` is a multiple of `dP/dQ`
  have hexp : Integrable (fun ω ↦ Real.exp (-Y T ω)) Q := by
    refine ((Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)).const_mul
      (Real.exp (klDiv Q P).toReal)).congr ?_
    filter_upwards [hYf, exp_neg_llr hequiv.ac] with ω h1 h2
    rw [← h2, h1, ← Real.exp_add]
    ring_nf
  -- the gain is a martingale under the equivalent laws
  have key (Q' : Measure Ω) (hQ' : Q' ∈ finiteEntropyMartingaleLaws 𝓕 P S T) (hPQ' : P ≪ Q') :
      Martingale (fun t ↦ Y (min t T)) 𝓕 Q' := by
    obtain ⟨hprob', hfin', hloc'⟩ := id hQ'
    have hac' := (klDiv_ne_top_iff.1 hfin').1
    have hequiv' : IsEquivProbMeasure P Q' := ⟨hprob', hac', hPQ'⟩
    have hcomp' : 𝓕.IsComplete Q' := .of_absolutelyContinuous hPQ'
    have hm' := ((hmem Q').1 hQ').1
    have hfinQ : klDiv Q' Q ≠ ∞ :=
      ne_top_of_le_ne_top hfin' (le_self_add.trans (hmin.klDiv_add_klDiv_le hconv hm'))
    have h0 : 0 ≤ ∫ ω, Y T ω ∂Q' := by
      have h1 : Y T =ᵐ[Q'] fun ω ↦ llr Q P ω - (klDiv Q P).toReal :=
        (hac'.trans hequiv.ac').ae_le hYf
      rw [integral_congr_ae h1, integral_sub (hmin.integrable_llr hconv hm' hfin')
        (integrable_const _), integral_const, probReal_univ, one_smul, sub_nonneg]
      exact hmin.toReal_klDiv_le_integral_llr hconv hm' hfin'
    have hYP := (isVectorIntegral_iff_of_absolutelyContinuous hequiv.ac hequiv.ac').1 hY
    have h1 := ((isVectorIntegral_iff_of_absolutelyContinuous hac' hPQ').2
      (isVectorIntegral_min hYP T)).martingale_of_klDiv_ne_top (T := T)
      (isSigmaMartingale_stoppedProcess hS ⟨hequiv', hloc'⟩)
      (by simpa only [min_assoc, min_self] using hM) (by simpa only [min_self] using hexp) hfinQ
      (by simpa only [min_self] using h0)
    simpa only [min_assoc, min_self] using h1
  -- the other laws are parts of equivalent ones
  intro Q' hQ'
  have hprob' := hQ'.1
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have h2' : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  have hmix : (2⁻¹ : ℝ≥0∞) • Q' + (2⁻¹ : ℝ≥0∞) • Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T :=
    (hmem _).2 ⟨hconv ((hmem Q').1 hQ').1 hmin.mem zero_le zero_le ENNReal.inv_two_add_inv_two,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h2' hQ'.2.1,
        ENNReal.mul_ne_top h2' hQ.klDiv_ne_top⟩)
        (klDiv_convex_left Q' Q P ENNReal.inv_two_add_inv_two)⟩
  exact (key _ hmix ((hequiv.ac'.trans (Measure.absolutelyContinuous_smul h2)).trans
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)))).of_smul_add_measure
      h2 h2' h2' hM

/-- **The least entropy as an infimum over bounded gains.** Let finitely many prices be integrators
for the probability `P` and a complete filtration, with locally bounded increments, and suppose that
some local martingale law on `[0, T]` is equivalent to `P` and has finite entropy. If `Q` has the
least entropy, then `exp (-H(Q|P))` is the infimum of `E[exp g]` over all bounded gains `g`. -/
theorem IsMinEntropy.isGLB_integral_exp_boundedGains
    (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      klDiv Q P ≠ ∞)
    (hQ : IsMinEntropy (finiteEntropyMartingaleLaws 𝓕 P S T) P Q) :
    IsGLB ((fun g : Ω → ℝ ↦ ∫ ω, Real.exp (g ω) ∂P) '' boundedGains 𝓕 P S T)
      (Real.exp (-(klDiv Q P).toReal)) := by
  have hequiv := hQ.isEquivProbMeasure_of_finiteEntropyMartingaleLaws hS hb hne
  obtain ⟨Q₀, hQ₀, -⟩ := hne
  have h := ((isMinEntropy_iff_momentLaws hS hb hQ₀).1 hQ).isGLB_integral_exp
    (fun _ hg ↦ integrable_exp_mul_of_mem_boundedGains hg) hequiv.ac'
  rw [image_id', show boundedGains 𝓕 P S T = (boundedGainsSubmodule hS T : Set (Ω → ℝ)) from rfl,
    Submodule.span_eq] at h
  exact h

end

/-! ### Martingale gains -/

/-- Martingale gains are integrable and have the mean zero under every local martingale law of
finite entropy. -/
theorem integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains
    (hg : g ∈ entropyMartingaleGains 𝓕 P S T) (hQ : Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T) :
    Integrable g Q ∧ ∫ ω, g ω ∂Q = 0 := by
  obtain ⟨H, Y, hY, hM, rfl⟩ := hg
  have := hQ.1
  exact integral_eq_zero_of_martingale_min (klDiv_ne_top_iff.1 hQ.2.1).1 hY (hM Q hQ)

/-- **The martingale gains form a linear space.** -/
def entropyMartingaleGainsSubmodule (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    Submodule ℝ (Ω → ℝ) where
  carrier := entropyMartingaleGains 𝓕 P S T
  zero_mem' :=
    have ⟨H, hH⟩ := (isAdmissibleGain_zero hS T).exists_integrand
    ⟨H, 0, hH, fun Q _ ↦ martingale_zero _ _ Q, rfl⟩
  add_mem' := by
    rintro _ _ ⟨H, Y, hY, hYM, rfl⟩ ⟨G, Z, hZ, hZM, rfl⟩
    exact ⟨_, _, by simpa only [one_smul] using hY.add_smul hZ 1,
      fun Q hQ ↦ (hYM Q hQ).add (hZM Q hQ), rfl⟩
  smul_mem' := by
    rintro a _ ⟨H, Y, hY, hYM, rfl⟩
    obtain ⟨G, hG⟩ := hY.exists_smul a
    exact ⟨G, _, hG, fun Q hQ ↦ (hYM Q hQ).smul a, rfl⟩

@[simp]
theorem mem_entropyMartingaleGainsSubmodule (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    g ∈ entropyMartingaleGainsSubmodule hS T ↔ g ∈ entropyMartingaleGains 𝓕 P S T := .rfl

/-- **Bounded gains are martingale gains**, if the prices have locally bounded increments and some
local martingale law is equivalent to `P`. -/
theorem boundedGains_subset_entropyMartingaleGains
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hQ₀ : Q₀ ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω) :
    boundedGains 𝓕 P S T ⊆ entropyMartingaleGains 𝓕 P S T := by
  rintro _ ⟨H, Y, c, hY, hc, rfl⟩
  refine ⟨H, Y, hY, fun Q hQ ↦ ?_, rfl⟩
  have := hQ.1
  exact martingale_min_of_isLocalMartingale_of_forall_abs_le hb hQ₀ (klDiv_ne_top_iff.1 hQ.2.1).1
    hQ.2.2 hY hc

/-- **The local martingale law of least entropy by its density.** Let finitely many prices be
integrators for the probability `P` and a complete filtration, with locally bounded increments, and
suppose that some local martingale law on `[0, T]` is equivalent to `P` and has finite entropy. Then
`Q` has the least entropy if and only if it is a local martingale law of finite entropy whose
density is proportional to `exp g` for a martingale gain `g`. -/
theorem isMinEntropy_finiteEntropyMartingaleLaws_iff (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      klDiv Q P ≠ ∞) :
    IsMinEntropy (finiteEntropyMartingaleLaws 𝓕 P S T) P Q ↔
      Q ∈ finiteEntropyMartingaleLaws 𝓕 P S T ∧
        ∃ g ∈ entropyMartingaleGains 𝓕 P S T, Q = P.tilted g := by
  constructor
  · intro h
    obtain ⟨H, Y, hY, hM, hl⟩ := h.exists_isVectorIntegral_llr_eq hS hb hne
    have hequiv := h.isEquivProbMeasure_of_finiteEntropyMartingaleLaws hS hb hne
    have := hequiv.isProb
    have hg : Y T ∈ entropyMartingaleGains 𝓕 P S T := ⟨H, Y, hY, hM, rfl⟩
    obtain ⟨hi, h0⟩ := integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains hg h.mem
    have he : (fun ω ↦ Real.exp (Y T ω)) =ᵐ[P]
        fun ω ↦ Real.exp (-(klDiv Q P).toReal) * (Q.rnDeriv P ω).toReal := by
      filter_upwards [hl, exp_llr_of_ac' Q P hequiv.ac'] with ω h1 h2
      rw [← h2, h1, ← Real.exp_add, neg_add_cancel_left]
    refine ⟨h.mem, Y T, hg, (integral_eq_toReal_klDiv_add_log_iff h.klDiv_ne_top hi
      (((Measure.integrable_toReal_rnDeriv).const_mul _).congr he.symm)).1 ?_⟩
    rw [h0, integral_congr_ae he, integral_const_mul, Measure.integral_toReal_rnDeriv hequiv.ac,
      probReal_univ, mul_one, Real.log_exp, add_neg_cancel]
  · rintro ⟨hQ, g, hg, rfl⟩
    have := hQ.1
    have hexp := integrable_exp_of_tilted_ne_zero (IsProbabilityMeasure.ne_zero (P.tilted g))
    have hm {Q' : Measure Ω} (hQ' : Q' ∈ finiteEntropyMartingaleLaws 𝓕 P S T) :=
      integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains hg hQ'
    refine ⟨hQ, hQ.2.1, fun Q' hQ' ↦ ?_⟩
    have := hQ'.1
    rw [← ENNReal.toReal_le_toReal hQ.2.1 hQ'.2.1]
    have h1 := (integral_eq_toReal_klDiv_add_log_iff hQ.2.1 (hm hQ).1 hexp).2 rfl
    have h2 := integral_le_toReal_klDiv_add_log hQ'.2.1 (hm hQ').1 hexp
    rw [(hm hQ).2] at h1
    rw [(hm hQ').2] at h2
    linarith

omit [Fintype ι] in
/-- **The entropy decomposes at the law of least entropy.** Let finitely many prices be integrators
for the probability `P` and a complete filtration, with locally bounded increments, and suppose that
some local martingale law on `[0, T]` is equivalent to `P` and has finite entropy. If `Q` has the
least entropy, then `H(Q'|P) = H(Q'|Q) + H(Q|P)` for every local martingale law `Q'` of finite
entropy. -/
theorem IsMinEntropy.klDiv_add_klDiv_of_finiteEntropyMartingaleLaws [Finite ι] {Q' : Measure Ω}
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      klDiv Q P ≠ ∞)
    (hQ : IsMinEntropy (finiteEntropyMartingaleLaws 𝓕 P S T) P Q)
    (hQ' : Q' ∈ finiteEntropyMartingaleLaws 𝓕 P S T) :
    klDiv Q' Q + klDiv Q P = klDiv Q' P := by
  have := Fintype.ofFinite ι
  obtain ⟨hQL, g, hg, rfl⟩ := (isMinEntropy_finiteEntropyMartingaleLaws_iff hS hb hne).1 hQ
  have := hQL.1
  have := hQ'.1
  have hexp := integrable_exp_of_tilted_ne_zero (IsProbabilityMeasure.ne_zero (P.tilted g))
  obtain ⟨hi, h0⟩ := integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains hg hQL
  obtain ⟨hi', h0'⟩ := integrable_and_integral_eq_zero_of_mem_entropyMartingaleGains hg hQ'
  have h1 := toReal_klDiv_tilted_right hQL.2.1 hi hexp
  have h2 := toReal_klDiv_tilted_right hQ'.2.1 hi' hexp
  have hfin := klDiv_tilted_right_ne_top hQ'.2.1 hi' hexp
  rw [klDiv_self, ENNReal.toReal_zero, h0] at h1
  rw [h0'] at h2
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hfin, hQL.2.1⟩) hQ'.2.1,
    ENNReal.toReal_add hfin hQL.2.1]
  linarith

omit [𝓕.IsComplete P] in
/-- **The equivalent laws define the same strategies.** Let finitely many prices be integrators for
the probability `P`, with locally bounded increments, and suppose that some local martingale law on
`[0, T]` is equivalent to `P` and has finite entropy. A gain is a martingale on `[0, T]` under every
local martingale law of finite entropy if it is one under those which are equivalent to `P`. -/
theorem entropyMartingaleGains_eq_equiv
    (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : ∃ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω),
      klDiv Q P ≠ ∞) :
    entropyMartingaleGains 𝓕 P S T = {g | ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧
      (∀ Q ∈ localMartingaleLaws 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω), klDiv Q P ≠ ∞ →
        Martingale (fun t ↦ Y (min t T)) 𝓕 Q) ∧ g = Y T} := by
  obtain ⟨R, hR, hfin⟩ := hne
  have := hR.1.isProb
  ext g
  refine ⟨fun ⟨H, Y, hY, hM, e⟩ ↦ ⟨H, Y, hY, fun Q hQ hf ↦
      hM Q (mem_finiteEntropyMartingaleLaws_of_mem hQ hf), e⟩,
    fun ⟨H, Y, hY, hM, e⟩ ↦ ⟨H, Y, hY, fun Q hQ ↦ ?_, e⟩⟩
  have := hQ.1
  have hac := (klDiv_ne_top_iff.1 hQ.2.1).1
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have h2' : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  have hP : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Q + (2⁻¹ : ℝ≥0∞) • R) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hmix : (2⁻¹ : ℝ≥0∞) • Q + (2⁻¹ : ℝ≥0∞) • R
      ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω :=
    ⟨⟨hP, .add_left (hac.smul_left _) (hR.1.ac.smul_left _),
      (hR.1.ac'.trans (Measure.absolutelyContinuous_smul h2)).trans
        (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))⟩, fun i ↦
      isLocalMartingale_smul_add_measure hS i (hb i) hac hR.1.ac h2' h2' (hQ.2.2 i) (hR.2 i)⟩
  have hfm : klDiv ((2⁻¹ : ℝ≥0∞) • Q + (2⁻¹ : ℝ≥0∞) • R) P ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h2' hQ.2.1,
      ENNReal.mul_ne_top h2' hfin⟩) (klDiv_convex_left Q R P ENNReal.inv_two_add_inv_two)
  exact (hM _ hmix hfm).of_smul_add_measure h2 h2' h2' (hM R hR hfin)

end LeastEntropy

/-! ### Continuous prices -/

section Continuous

variable [IsFiniteMeasure P] [𝓕.IsComplete P] (hcont : ∀ i ω, Continuous (S i · ω))

include hcont

omit [IsFiniteMeasure P] [𝓕.IsComplete P] [Fintype ι] in
/-- Continuous prices have locally bounded increments. -/
theorem isLocallyBounded_sub_zero_of_continuous (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (i : ι) :
    IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω) :=
  isLocallyBounded_of_continuous (X := fun t ω ↦ S i t ω - S i 0 ω)
    (fun t ↦ ((hS i).adapted t).sub (((hS i).adapted 0).mono (𝓕.mono zero_le)))
    fun ω ↦ (hcont i ω).sub continuous_const

/-- **Stopping a bounded gain at a loss.** For continuous prices a bounded gain `k` can be replaced,
for any `c > 0`, by a bounded gain which is at least `-c`, and which is `-c` where it differs from
`k`: trading stops when the loss reaches `c`. -/
theorem exists_boundedGains_neg_le {k : Ω → ℝ} (hk : k ∈ boundedGains 𝓕 P S T) {c : ℝ}
    (hc : 0 < c) : ∃ z ∈ boundedGains 𝓕 P S T, ∀ᵐ ω ∂P, -c ≤ z ω ∧ (z ω = k ω ∨ z ω = -c) := by
  obtain ⟨G, Y, b, hY, hb, rfl⟩ := hk
  -- a version with continuous paths
  set N := {ω | ¬Continuous (Y · ω)} with hNdef
  have hN : P N = 0 := hY.ae_continuous fun i ↦ .of_forall (hcont i)
  have hNm (t : ℝ≥0) : MeasurableSet[𝓕 t] N := Filtration.IsComplete.measurableSet_of_null hN t
  set X : ℝ≥0 → Ω → ℝ := fun t ↦ Nᶜ.indicator (Y t) with hXdef
  have hXa : StronglyAdapted 𝓕 X := fun t ↦ (hY.adapted t).indicator (hNm t).compl
  have hXc (ω : Ω) : Continuous (X · ω) := by
    by_cases h : ω ∈ N
    · simpa only [hXdef, indicator_of_notMem (notMem_compl_iff.2 h)] using continuous_const
    · simpa only [hXdef, indicator_of_mem (mem_compl h)] using not_not.1 h
  have hXY : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω h t
    simp only [hXdef, indicator_of_mem (mem_compl h)]
  have hX := hY.congr_ae hXa (fun ω ↦ (hXc ω).isCadlag) hXY
  have hτ := isStoppingTime_hittingAfter_of_isClosed (fun t ↦ (hXa t).measurable) hXc
    (isClosed_Iic (a := -c))
  set τ := hittingAfter X (Iic (-c)) 0 with hτdef
  refine ⟨stoppedProcess X τ T, ⟨_, _, b, hX.stoppedProcess hτ, ?_, rfl⟩, ?_⟩
  · filter_upwards [hb, hXY] with ω h1 h2 t ht
    have h3 : (min (t : WithTop ℝ≥0) (τ ω)).untopA ≤ t := WithTop.untopA_le (min_le_left _ _)
    exact (congrArg abs (h2 _)).symm.trans_le (h1 _ (h3.trans ht))
  · filter_upwards [hXY, hX.zero_ae_eq] with ω h1 h0
    have hlt {t : ℝ≥0} (h : (t : WithTop ℝ≥0) < τ ω) : -c < X t ω :=
      not_le.1 (notMem_of_lt_hittingAfter h zero_le)
    rcases lt_or_ge (T : WithTop ℝ≥0) (τ ω) with h | h
    · rw [stoppedProcess_eq_of_le h.le, h1]
      exact ⟨(hlt h).le, .inl rfl⟩
    · obtain ⟨σ, hσ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
      have hm : X σ ω ≤ -c := hittingAfter_mem_of_isClosed isClosed_Iic (hXc ω) hσ.symm
      have hpos : 0 < σ := pos_iff_ne_zero.2 fun h ↦ by
        rw [h, h0] at hm
        linarith
      have := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      have hge : -c ≤ X σ ω := ge_of_tendsto (((hXc ω).tendsto σ).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall (s := Iio σ) fun t ht ↦
          (hlt (hσ ▸ WithTop.coe_lt_coe.2 ht)).le)
      rw [stoppedProcess_eq_of_ge h, ← hσ]
      exact ⟨hge, .inr (hm.antisymm hge)⟩

end Continuous

end MathFinLib
