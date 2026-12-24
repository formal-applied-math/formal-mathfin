/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.DelbaenSchachermayer
public import MathFinLib.Pricing.FTAP.Continuous.TerminalDuality

/-!
# Superhedging duality for prices with jumps

A claim can be superhedged from the capital `a` if `a` plus the final gain of an admissible strategy
is at least the claim. For a claim `f` which is bounded below, this module proves that `a` is enough
if and only if `f` has a mean of at most `a` under every equivalent local martingale law. The prices
are locally bounded integrators, possibly with jumps, and the strategies are predictable vectors
integrable against them.

* **Bounded claims.** Without a free lunch with vanishing risk the superhedgeable claims are Fatou
  closed, so the bounded ones are closed for `σ(L∞, L¹)`. A bounded claim outside them is separated
  by a nonnegative weight. A positive multiple of it, added to the density of a separating law, is
  up to a factor the density of a separating law under which the claim has a positive mean
  (`MeasureTheory.mem_weakStarClosure_iff_of_isLowerSet`).
* **Claims bounded below.** Cut the claim off at the levels `b + n`. The cut claims are
  superhedgeable from `a`, and Fatou closedness gives the limit. The claim need not be integrable
  under any law beforehand: this is part of the criterion.

If some capital is enough, there is a least one. This follows from Fatou closedness and the absence
of arbitrage without the duality: the claims `f - xₙ`, for capitals `xₙ` which decrease to the
infimum, are superhedged from nothing and have a common lower bound.

The duality is proved for any Fatou closed cone of gains. For prices which are not locally bounded
it holds with separating laws in place of local martingale laws. For continuous prices and
strategies which are limits of simple ones the duality is
`ProbabilityTheory.covered_sub_const_iff_of_bddBelow`.

## Main results

* `MeasureTheory.Payoff.IsFatouClosed.exists_le_add_iff`: the duality for a cone of gains.
* `exists_le_add_admissibleGain_iff_separatingLaws`: the duality for all integrators, with
  separating laws.
* `exists_le_add_admissibleGain_iff`: the duality for locally bounded prices, with equivalent local
  martingale laws.
* `MeasureTheory.Payoff.IsFatouClosed.exists_isLeast_superhedge`,
  `exists_isLeast_superhedge_admissibleGains`: if some capital superhedges the claim, there is a
  least one, for a cone of gains and for admissible gains.
* `isLeast_superhedge_admissibleGains`: under the duality it is the supremum of the means.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Theorem 5.7
* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], Section 5
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer]
* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996]

## Tags

superhedging, duality, equivalent local martingale measure, separating measure, Fatou closed,
admissible strategy, semimartingale, JEL G13, MSC 91G20, MSC 60G44
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory.Payoff

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {K : PointedCone ℝ (Ω → ℝ)}
  {f : Ω → ℝ} {a b : ℝ}

/-! ### The least superhedging capital -/

/-- Without arbitrage a claim which is at least `b` cannot be superhedged from less than `b`. -/
theorem NoArbitrage.le_of_superhedge [NeZero P] {G : Set (Ω → ℝ)} (h : NoArbitrage P G)
    (hfb : ∀ᵐ ω ∂P, b ≤ f ω) {g : Ω → ℝ} (hg : g ∈ G) (hle : f ≤ᵐ[P] fun ω ↦ a + g ω) : b ≤ a := by
  by_contra! hab
  have h1 : ∀ᵐ ω ∂P, b - a ≤ g ω := by
    filter_upwards [hfb, hle] with ω h2 h3 using sub_le_iff_le_add'.2 (h2.trans h3)
  obtain ⟨ω, h2, h3⟩ := (h1.and (h g hg (h1.mono fun ω hω ↦ (sub_pos.2 hab).le.trans hω))).exists
  rw [h3, Pi.zero_apply] at h2
  exact h2.not_gt (sub_pos.2 hab)

/-- **The least superhedging capital exists.** Let `K` be a convex cone of gains without arbitrage
whose superhedgeable claims are Fatou closed, for a nonzero measure. If a measurable claim `f`,
bounded below by `b`, is dominated by some capital and a gain in `K`, then there is a least such
capital, and it is at least `b`. -/
theorem IsFatouClosed.exists_isLeast_superhedge [NeZero P]
    (hF : IsFatouClosed P (K : Set (Ω → ℝ))) (hNA : NoArbitrage P (K : Set (Ω → ℝ)))
    (hf : AEStronglyMeasurable f P) (hfb : ∀ᵐ ω ∂P, b ≤ f ω)
    (hne : {a : ℝ | ∃ g ∈ K, f ≤ᵐ[P] fun ω ↦ a + g ω}.Nonempty) :
    ∃ p, b ≤ p ∧ IsLeast {a : ℝ | ∃ g ∈ K, f ≤ᵐ[P] fun ω ↦ a + g ω} p := by
  set A := {a : ℝ | ∃ g ∈ K, f ≤ᵐ[P] fun ω ↦ a + g ω}
  have hA (a : ℝ) (ha : a ∈ A) : b ≤ a :=
    let ⟨_, hg, hle⟩ := ha
    hNA.le_of_superhedge hfb hg hle
  have hbd : BddBelow A := ⟨b, hA⟩
  obtain ⟨x, hx, hxlim, hxm⟩ := exists_seq_tendsto_sInf hne hbd
  -- all capitals `x n` are at most `x 0`, so `(f - x n) / c` is at least `-1`
  set c : ℝ := x 0 - b + 1
  have hc : 0 < c := by linarith [hA _ (hxm 0)]
  choose g hg hle using hxm
  obtain ⟨G, hG, hfG⟩ := hF (fun n ω ↦ c⁻¹ * (f ω - x n)) (fun ω ↦ c⁻¹ * (f ω - sInf A))
    (fun n ↦ (hf.sub aestronglyMeasurable_const).const_mul _)
    (fun n ↦ by
      filter_upwards [hfb] with ω hω
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      linarith [hx n.zero_le])
    (fun n ↦ ⟨c⁻¹ • g n, K.smul_mem (inv_nonneg.2 hc.le) (hg n), (hle n).mono fun ω hω ↦
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hω) (inv_nonneg.2 hc.le)⟩)
    (.of_forall fun ω ↦ (tendsto_const_nhds.sub hxlim).const_mul _)
  exact ⟨sInf A, le_csInf hne hA, ⟨c • G, K.smul_mem hc.le hG, hfG.mono fun ω hω ↦
    sub_le_iff_le_add'.1 ((inv_mul_le_iff₀ hc).1 hω)⟩, fun a ha ↦ csInf_le hbd ha⟩

/-! ### The duality -/

variable [IsProbabilityMeasure P]

/-- A bounded claim with a mean of at most zero under all separating laws is superhedgeable from
zero capital. -/
private theorem mem_superhedgeable_of_forall (hF : IsFatouClosed P (K : Set (Ω → ℝ)))
    (hm : ∀ g ∈ K, AEStronglyMeasurable g P) (hb : ∀ g ∈ K, ∃ a : ℝ, ∀ᵐ ω ∂P, -a ≤ g ω)
    (hne : (separatingLaws P (K : Set (Ω → ℝ))).Nonempty) {f : Lp ℝ ∞ P}
    (h : ∀ Q ∈ separatingLaws P (K : Set (Ω → ℝ)), ∫ ω, f ω ∂Q ≤ 0) :
    f ∈ superhedgeable P (K : Set (Ω → ℝ)) := by
  obtain ⟨R, hR⟩ := hne
  rw [← hF.weakStarClosure_eq]
  exact (mem_weakStarClosure_iff_of_isLowerSet (C := superhedgeableCone P K)
    isLowerSet_superhedgeable ⟨R, hR.1, (mem_separatingLaws_iff hR.1 hm hb).1 hR⟩ f).2
    fun Q hQ h' ↦ h Q ((mem_separatingLaws_iff hQ hm hb).2 h')

/-- **Superhedging duality for a Fatou closed cone of gains.** Let `K` be a convex cone of
measurable gains, each bounded below by its own constant, with Fatou closed superhedgeable claims
and at least one separating law. A measurable claim `f` bounded below is dominated by the capital
`a` and a gain in `K` if and only if it has a mean of at most `a` under every separating law. -/
theorem IsFatouClosed.exists_le_add_iff (hF : IsFatouClosed P (K : Set (Ω → ℝ)))
    (hm : ∀ g ∈ K, AEStronglyMeasurable g P) (hb : ∀ g ∈ K, ∃ a : ℝ, ∀ᵐ ω ∂P, -a ≤ g ω)
    (hne : (separatingLaws P (K : Set (Ω → ℝ))).Nonempty) (hf : AEStronglyMeasurable f P)
    (hfb : ∀ᵐ ω ∂P, b ≤ f ω) (a : ℝ) :
    (∃ g ∈ K, f ≤ᵐ[P] fun ω ↦ a + g ω) ↔
      ∀ Q ∈ separatingLaws P (K : Set (Ω → ℝ)), Integrable f Q ∧ ∫ ω, f ω ∂Q ≤ a := by
  constructor
  · rintro ⟨g, hg, hle⟩ Q hQ
    have := hQ.1.isProb
    have hi : Integrable (fun ω ↦ a + g ω) Q := (integrable_const a).add (hQ.2 g hg).1
    have hle' := hQ.1.ac.ae_le hle
    have hfi := integrable_of_le_of_le (hf.mono_ac hQ.1.ac) (hQ.1.ac.ae_le hfb) hle'
      (integrable_const b) hi
    refine ⟨hfi, (integral_mono_ae hfi hi hle').trans ?_⟩
    rw [integral_add (integrable_const a) (hQ.2 g hg).1, integral_const, probReal_univ, one_smul]
    linarith [(hQ.2 g hg).2]
  · intro h
    -- the bounded claims `min f (b + n) - a`, scaled to be at least `-1`
    set M : ℝ := |b - a| + 1 with hM
    have hM0 : 0 < M := by positivity
    set u : ℕ → Ω → ℝ := fun n ω ↦ min (f ω) (b + n) - a with hu
    have hum (n) : AEStronglyMeasurable (u n) P :=
      (hf.inf aestronglyMeasurable_const).sub aestronglyMeasurable_const
    have hub (n) : ∀ᵐ ω ∂P, b - a ≤ u n ω := by
      filter_upwards [hfb] with ω hω
      exact sub_le_sub_right (le_min hω (le_add_of_nonneg_right n.cast_nonneg)) a
    have hbd (n) : MemLp (u n) ∞ P := by
      refine memLp_top_of_bound (hum n) (|b - a| + n) ?_
      filter_upwards [hub n] with ω hω
      have h1 : u n ω ≤ b + n - a := sub_le_sub_right (min_le_right _ _) a
      have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [le_abs_self (b - a), neg_abs_le (b - a)]
    have hgn (n) : ∃ g ∈ K, u n ≤ᵐ[P] g := by
      obtain ⟨g, hg, hle⟩ := mem_superhedgeable_of_forall hF hm hb hne (f := (hbd n).toLp _)
        fun Q hQ ↦ by
          have := hQ.1.isProb
          have hi : Integrable (fun ω ↦ min (f ω) (b + n)) Q :=
            (((hbd n).integrable_of_ac_top hQ.1.ac).add (integrable_const a)).congr
              (ae_of_all _ fun ω ↦ by simp [hu])
          rw [integral_congr_ae (hQ.1.ac.ae_eq (hbd n).coeFn_toLp),
            integral_sub hi (integrable_const a), integral_const, probReal_univ, one_smul,
            sub_nonpos]
          exact (integral_mono hi (h Q hQ).1 fun ω ↦ min_le_left _ _).trans (h Q hQ).2
      exact ⟨g, hg, (hbd n).coeFn_toLp.symm.le.trans hle⟩
    choose g hg hle using hgn
    obtain ⟨x, hx, hxf⟩ := hF (fun n ω ↦ M⁻¹ * u n ω) (fun ω ↦ M⁻¹ * (f ω - a))
      (fun n ↦ (hum n).const_mul _) (fun n ↦ by
        filter_upwards [hub n] with ω hω
        rw [← div_eq_inv_mul, le_div_iff₀ hM0]
        linarith [neg_abs_le (b - a)])
      (fun n ↦ ⟨M⁻¹ • g n, K.smul_mem (inv_nonneg.2 hM0.le) (hg n), (hle n).mono fun ω hω ↦
        mul_le_mul_of_nonneg_left hω (inv_nonneg.2 hM0.le)⟩)
      (ae_of_all _ fun ω ↦ by
        refine Tendsto.const_mul _ (tendsto_const_nhds.congr' ?_)
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f ω - b))]
          with n hn
        simp only [hu, min_eq_left (show f ω ≤ b + (n : ℝ) by linarith)])
    refine ⟨M • x, K.smul_mem hM0.le hx, hxf.mono fun ω hω ↦ ?_⟩
    change M⁻¹ * (f ω - a) ≤ x ω at hω
    rw [← div_eq_inv_mul, div_le_iff₀' hM0] at hω
    change f ω ≤ a + M * x ω
    linarith

end MeasureTheory.Payoff

/-! ### Prices with jumps -/

namespace MathFinLib

/-- **The least superhedging capital for prices with jumps.** Let the prices `S i` of finitely many
assets have no free lunch with vanishing risk for the admissible gains on `[0, T]`, for a finite
nonzero measure and a complete filtration. If a measurable claim `f`, bounded below by `b`, is
dominated by some capital and an admissible gain, then there is a least such capital, and it is at
least `b`. The prices need not be locally bounded. That they are integrators follows, since there is
an admissible gain. -/
theorem exists_isLeast_superhedge_admissibleGains {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NeZero P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P]
    {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {f : Ω → ℝ} {b : ℝ}
    (h : Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P S T))
    (hf : AEStronglyMeasurable f P) (hfb : ∀ᵐ ω ∂P, b ≤ f ω)
    (hne : {a : ℝ | ∃ g ∈ admissibleGains 𝓕 P S T, f ≤ᵐ[P] fun ω ↦ a + g ω}.Nonempty) :
    ∃ p, b ≤ p ∧ IsLeast {a : ℝ | ∃ g ∈ admissibleGains 𝓕 P S T, f ≤ᵐ[P] fun ω ↦ a + g ω} p :=
  have hS := isIntegrator_of_mem_admissibleGains hne.some_mem.choose_spec.1
  Payoff.IsFatouClosed.exists_isLeast_superhedge (K := admissibleGainsCone hS T)
    (isFatouClosed_admissibleGains hS h) ((noFreeLunchVanishingRisk_admissibleGains_iff hS).1 h).1
    hf hfb hne

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {f : Ω → ℝ} {b : ℝ}

/-- **Superhedging duality with separating laws.** Let the prices `S i` of finitely many assets be
integrators, possibly with unbounded jumps, on a probability space with a complete filtration, with
at least one separating law for the admissible gains on `[0, T]`. A measurable claim `f` bounded
below is dominated by the capital `a` and an admissible gain if and only if it has a mean of at most
`a` under every separating law. -/
theorem exists_le_add_admissibleGain_iff_separatingLaws (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hne : (Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).Nonempty)
    (hf : AEStronglyMeasurable f P) (hfb : ∀ᵐ ω ∂P, b ≤ f ω) (a : ℝ) :
    (∃ g ∈ admissibleGains 𝓕 P S T, f ≤ᵐ[P] fun ω ↦ a + g ω) ↔
      ∀ Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T),
        Integrable f Q ∧ ∫ ω, f ω ∂Q ≤ a := by
  have hF := isFatouClosed_admissibleGains hS
    ((separatingLaws_nonempty_iff_noFreeLunchVanishingRisk hS).1 hne)
  exact Payoff.IsFatouClosed.exists_le_add_iff (K := admissibleGainsCone hS T) hF
    (fun g hg ↦ ((stronglyMeasurable_of_mem_admissibleGains hg).mono (𝓕.le T)).aestronglyMeasurable)
    (by
      rintro _ ⟨a, Y, hY, rfl⟩
      exact ⟨a, hY.le.mono fun ω hω ↦ hω T le_rfl⟩) hne hf hfb a

/-- **Superhedging duality for prices with jumps.** Let the prices `S i` of finitely many assets be
integrators, locally bounded and possibly with jumps, on a probability space with a complete
filtration, and let some equivalent probability make the increments of each price from the time `0`,
stopped at `T`, a local martingale. A measurable claim `f` bounded below is dominated by the capital
`a` and an admissible gain on `[0, T]` if and only if it has a mean of at most `a` under every
equivalent local martingale law. -/
theorem exists_le_add_admissibleGain_iff (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty)
    (hf : AEStronglyMeasurable f P) (hfb : ∀ᵐ ω ∂P, b ≤ f ω) (a : ℝ) :
    (∃ g ∈ admissibleGains 𝓕 P S T, f ≤ᵐ[P] fun ω ↦ a + g ω) ↔
      ∀ Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω,
        Integrable f Q ∧ ∫ ω, f ω ∂Q ≤ a := by
  rw [← separatingLaws_admissibleGains hS hb] at hne ⊢
  exact exists_le_add_admissibleGain_iff_separatingLaws hS hne hf hfb a

/-- **The superhedging price for prices with jumps is attained**, under the hypotheses of
`exists_le_add_admissibleGain_iff`: if the claim `f` has a mean under each equivalent local
martingale law and these means are bounded above, then their supremum is the least capital from
which an admissible strategy superhedges `f`. -/
theorem isLeast_superhedge_admissibleGains (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hne : (localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω).Nonempty)
    (hf : AEStronglyMeasurable f P) (hfb : ∀ᵐ ω ∂P, b ≤ f ω)
    (hi : ∀ Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω, Integrable f Q)
    (hbdd : BddAbove
      (localMartingaleValues 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω) f)) :
    IsLeast {a : ℝ | ∃ g ∈ admissibleGains 𝓕 P S T, f ≤ᵐ[P] fun ω ↦ a + g ω}
      (sSup (localMartingaleValues 𝓕 P (fun i t ω ↦ S i (min t T) ω - S i 0 ω) f)) := by
  have h (a : ℝ) := exists_le_add_admissibleGain_iff hS hb hne hf hfb a
  refine ⟨(h _).2 fun Q hQ ↦ ⟨hi Q hQ, le_csSup hbdd ⟨Q, hQ, rfl⟩⟩, fun a ha ↦ ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact ((h a).1 ha Q hQ).2

end MathFinLib
