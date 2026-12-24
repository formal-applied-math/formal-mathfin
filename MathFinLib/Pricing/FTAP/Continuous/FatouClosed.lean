/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.Continuous.TightGains
public import MathFinLib.Probability.Analysis.FatouClosure
public import MathFinLib.Probability.Analysis.KrepsYan
public import MathFinLib.Probability.Martingales.EquivMeasure
public import Mathlib.Geometry.Convex.Cone.Pointed

import MathFinLib.Probability.Analysis.FatouLowerBound

/-!
# Fatou closed cones of claims and separating probabilities

Let `K` be a convex cone of random variables, the final gains of trades which start with no money. A
claim is *superhedgeable* if a gain in `K` dominates it almost surely. The set `K - L⁰₊` of these
claims is **Fatou closed** if it contains the almost sure limit of each of its sequences which is
bounded below by a constant. Then the bounded superhedgeable claims are weak-star closed, by the
theorem of Krein and Šmulian, and the theorem of Kreps and Yan for cones
(`MeasureTheory.exists_equivalent_probability_iff_of_isLowerSet`) applies: there is an equivalent
probability under which no bounded superhedgeable claim has a positive mean exactly when `K`
contains no arbitrage.

**No free lunch with vanishing risk** asks that the closure of the bounded superhedgeable claims in
the essential supremum norm contains no nonnegative claim except `0`. For a cone this says that no
event of positive probability can be covered at arbitrarily small sure loss. It implies that there
is no arbitrage in `K` and that, for each `a`, the gains in `K` which are at least `-a` are bounded
in probability. The existence of a separating law, an equivalent probability under which no gain has
a positive mean, implies it for every cone `K`.

## Main definitions

* `MeasureTheory.Payoff.superhedgeable`: the bounded claims dominated by a member of a cone.
* `MeasureTheory.Payoff.NoFreeLunchVanishingRisk`, `MeasureTheory.Payoff.NoArbitrage`.
* `MeasureTheory.Payoff.separatingLaws`: the equivalent probabilities under which each gain has a
  mean, and the mean is not positive.
* `MeasureTheory.Payoff.IsFatouClosed`: the claims dominated by a member of the cone are closed
  under almost sure limits with a common lower bound.

## Main results

* `MeasureTheory.Payoff.IsFatouClosed.weakStarClosure_eq`: Fatou closed cones are weak-star closed.
* `MeasureTheory.Payoff.IsFatouClosed.exists_separating_iff_noArbitrage`: for a Fatou closed cone,
  separating probabilities exist exactly when there is no arbitrage.
* `MeasureTheory.Payoff.noFreeLunchVanishingRisk_iff`: covering events at small loss.
* `MeasureTheory.Payoff.NoFreeLunchVanishingRisk.bounded_in_probability`: gains with a common lower
  bound are bounded in probability.
* `MeasureTheory.Payoff.mem_separatingLaws_iff`: separating laws are tested on bounded claims.
* `MeasureTheory.Payoff.NoFreeLunchVanishingRisk.of_mem_separatingLaws`: the converse direction, for
  every set of gains.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], Sections 2 to 4
* [D. M. Kreps, *Arbitrage and equilibrium in economies with infinitely many
  commodities*][Kreps1981]
* [F. Delbaen and W. Schachermayer, *The Mathematics of Arbitrage*][DelbaenSchachermayer],
  Chapter 5

## Tags

Fatou closed, Kreps–Yan, Krein–Šmulian, no free lunch with vanishing risk, separating measure,
JEL G13, MSC 46E30, MSC 60G44
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}

namespace Payoff

/-! ### Superhedgeable claims -/

variable {K : PointedCone ℝ (Ω → ℝ)} {G : Set (Ω → ℝ)}

/-- The bounded claims which some gain in `G` superhedges: the bounded elements of `G - L⁰₊`. -/
def superhedgeable (P : Measure Ω) (G : Set (Ω → ℝ)) : Set (Lp ℝ ∞ P) := {f | ∃ g ∈ G, f ≤ᵐ[P] g}

/-- **No arbitrage** in the set `G` of gains: a gain which is almost surely nonnegative is almost
surely `0`. -/
def NoArbitrage (P : Measure Ω) (G : Set (Ω → ℝ)) : Prop := ∀ g ∈ G, 0 ≤ᵐ[P] g → g =ᵐ[P] 0

/-- **No free lunch with vanishing risk** in the set `G` of gains: the closure of the bounded
superhedgeable claims for the essential supremum norm contains no nonnegative claim except `0`.

`ProbabilityTheory.NoFreeLunchVanishingRisk` is another notion, for a space of gain processes and
their admissible limits. For a market with continuous prices
`MathFinLib.Market.noFreeLunchVanishingRisk_admissibleGains_iff_continuousGains` compares the two.
-/
def NoFreeLunchVanishingRisk (P : Measure Ω) (G : Set (Ω → ℝ)) : Prop :=
  ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ closure (superhedgeable P G) → f = 0

/-- The **separating laws** for the set `G` of gains: the equivalent probabilities under which each
gain has a mean, and the mean is not positive. -/
def separatingLaws (P : Measure Ω) (G : Set (Ω → ℝ)) : Set (Measure Ω) :=
  {Q | MathFinLib.IsEquivProbMeasure P Q ∧ ∀ g ∈ G, Integrable g Q ∧ ∫ ω, g ω ∂Q ≤ 0}

/-- The set `G - L⁰₊` of superhedgeable claims is **Fatou closed**: it contains the almost sure
limit of each of its sequences which is bounded below by `-1`. If `G` is a cone, any other constant
gives the same condition. -/
def IsFatouClosed (P : Measure Ω) (G : Set (Ω → ℝ)) : Prop :=
  ∀ (u : ℕ → Ω → ℝ) (f : Ω → ℝ), (∀ n, AEStronglyMeasurable (u n) P) →
    (∀ n, ∀ᵐ ω ∂P, -1 ≤ u n ω) → (∀ n, ∃ g ∈ G, u n ≤ᵐ[P] g) →
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (f ω))) → ∃ g ∈ G, f ≤ᵐ[P] g

/-- Fewer gains allow fewer free lunches. -/
theorem NoFreeLunchVanishingRisk.anti {G' : Set (Ω → ℝ)} (h : NoFreeLunchVanishingRisk P G')
    (hG : G ⊆ G') : NoFreeLunchVanishingRisk P G := fun f hf hc ↦
  h f hf (closure_mono (show superhedgeable P G ⊆ superhedgeable P G' from
    fun _ ⟨g, hg, hle⟩ ↦ ⟨g, hG hg, hle⟩) hc)

/-- Free disposal: a claim below a superhedgeable one is superhedgeable. -/
theorem isLowerSet_superhedgeable : IsLowerSet (superhedgeable P G) :=
  fun _ _ hle ⟨g, hg, h⟩ ↦ ⟨g, hg, ((Lp.coeFn_le _ _).2 hle).trans h⟩

/-- The bounded claims superhedged by a member of a convex cone form a convex cone. -/
def superhedgeableCone (P : Measure Ω) (K : PointedCone ℝ (Ω → ℝ)) : PointedCone ℝ (Lp ℝ ∞ P) where
  carrier := superhedgeable P K
  zero_mem' := ⟨0, K.zero_mem, (Lp.coeFn_zero ℝ ∞ P).le⟩
  add_mem' := by
    rintro x y ⟨g, hg, hx⟩ ⟨h, hh, hy⟩
    refine ⟨g + h, K.add_mem hg hh, ?_⟩
    filter_upwards [hx, hy, Lp.coeFn_add x y] with ω h1 h2 h3
    rw [h3]
    exact add_le_add h1 h2
  smul_mem' := by
    rintro c x ⟨g, hg, hx⟩
    refine ⟨c • g, K.smul_mem c.2 hg, ?_⟩
    filter_upwards [hx, Lp.coeFn_smul (c : ℝ) x] with ω h1 h2
    exact h2.trans_le (mul_le_mul_of_nonneg_left h1 c.2)

/-- A gain which is bounded below, cut off at the level `c`, is a bounded superhedgeable claim. -/
private lemma exists_superhedgeable_min {g : Ω → ℝ} (hg : g ∈ G) (hm : AEStronglyMeasurable g P)
    {a : ℝ} (ha : ∀ᵐ ω ∂P, -a ≤ g ω) (c : ℝ) :
    ∃ f ∈ superhedgeable P G, f =ᵐ[P] fun ω ↦ min (g ω) c := by
  have h : MemLp (fun ω ↦ min (g ω) c) ∞ P := by
    refine memLp_top_of_bound (hm.inf aestronglyMeasurable_const) (|a| + |c|) ?_
    filter_upwards [ha] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    have h1 := le_abs_self a
    have h2 := neg_abs_le c
    have h3 := le_abs_self c
    have h4 := abs_nonneg a
    have h5 := abs_nonneg c
    exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
  exact ⟨h.toLp _, ⟨g, hg, h.coeFn_toLp.le.trans (.of_forall fun ω ↦ min_le_left _ _)⟩,
    h.coeFn_toLp⟩

/-- If the only nonnegative claim in a set containing the superhedgeable ones is `0`, there is no
arbitrage. -/
private lemma noArbitrage_of_subset {C : Set (Lp ℝ ∞ P)} (hC : superhedgeable P G ⊆ C)
    (h : ∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ C → f = 0) (hm : ∀ g ∈ G, AEStronglyMeasurable g P) :
    NoArbitrage P G := by
  intro g hg h0
  obtain ⟨f, hf, he⟩ := exists_superhedgeable_min hg (hm g hg) (a := 0)
    (h0.mono fun ω hω ↦ by simpa using hω) 1
  have hf0 := h f ((Lp.coeFn_nonneg f).1 (by
    filter_upwards [he, h0] with ω h1 h2
    exact h1.symm ▸ le_min h2 zero_le_one)) (hC hf)
  rw [hf0] at he
  filter_upwards [he, Lp.coeFn_zero ℝ ∞ P] with ω h1 h2
  have h3 : min (g ω) 1 = 0 := h1.symm.trans h2
  exact (min_eq_iff.1 h3).elim (·.1) fun h ↦ absurd h.1 one_ne_zero

/-! ### Vanishing risk -/

/-- **Free lunches as covered events.** For a finite measure and a convex cone `K` of gains, there
is no free lunch with vanishing risk exactly when only null events `A` can be covered at arbitrarily
small sure loss: for each `ε > 0` some gain in `K` is at least `1_A - ε`. -/
theorem noFreeLunchVanishingRisk_iff [IsFiniteMeasure P] :
    NoFreeLunchVanishingRisk P (K : Set (Ω → ℝ)) ↔ NoSmallLoss P K := by
  constructor
  · intro h A hA hc
    let e := indicatorConstLp ∞ hA (measure_ne_top P A) (1 : ℝ)
    let u := Lp.const ∞ P (1 : ℝ)
    have heq : e =ᵐ[P] A.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    have ht : Tendsto (fun n : ℕ ↦ e - (1 / ((n : ℝ) + 1)) • u) atTop (𝓝 e) := by
      simpa only [zero_smul, sub_zero] using (tendsto_const_nhds (x := e)).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u)
    have hz := h e (KrepsYan.indicator_nonneg A hA)
      (mem_closure_of_tendsto ht (.of_forall fun n ↦ by
        obtain ⟨x, hx, hle⟩ := hc (1 / ((n : ℝ) + 1)) (by positivity)
        refine ⟨x, hx, ?_⟩
        filter_upwards [hle, heq, Lp.coeFn_const ∞ P (1 : ℝ),
          Lp.coeFn_smul (1 / ((n : ℝ) + 1)) u, Lp.coeFn_sub e ((1 / ((n : ℝ) + 1)) • u)]
          with ω h1 h2 h3 h4 h5
        have h3' : u ω = 1 := h3
        rw [h5, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul, h3', mul_one, h2]
        exact h1))
    rw [hz] at heq
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [heq, Lp.coeFn_zero ℝ ∞ P] with ω h1 h2 ha
    rw [indicator_of_mem ha] at h1
    exact zero_ne_one (h2.symm.trans h1)
  · intro h f hf hc
    have hf0 := (Lp.coeFn_nonneg f).2 hf
    have hA (n : ℕ) : P {ω | 1 / ((n : ℝ) + 1) ≤ f ω} = 0 := by
      set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
      have hδ0 : 0 < δ := by positivity
      refine h _ (measurableSet_le measurable_const (Lp.stronglyMeasurable f).measurable)
        fun ε hε ↦ ?_
      obtain ⟨f', ⟨x, hx, hle⟩, hd⟩ := Metric.mem_closure_iff.1 hc (δ * ε) (by positivity)
      rw [dist_eq_norm] at hd
      refine ⟨δ⁻¹ • x, K.smul_mem (inv_nonneg.2 hδ0.le) hx, ?_⟩
      filter_upwards [hle, hf0, Lp.ae_le_norm_top (f - f'), Lp.coeFn_sub f f'] with ω h1 h2 h3 h4
      rw [h4, Pi.sub_apply, Real.norm_eq_abs] at h3
      have h5 : f ω - δ * ε ≤ x ω := by linarith [le_abs_self (f ω - f' ω)]
      have h2' : 0 ≤ f ω := h2
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hδ0, sub_mul]
      by_cases hω : ω ∈ {ω | δ ≤ f ω}
      · rw [indicator_of_mem hω]
        have : δ ≤ f ω := hω
        linarith
      · rw [indicator_of_notMem hω]
        linarith
    refine Lp.ext ?_
    filter_upwards [ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (hA n), hf0,
      Lp.coeFn_zero ℝ ∞ P] with ω h1 h2 h3
    rw [h3]
    refine le_antisymm (not_lt.1 fun hlt ↦ ?_) h2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt
    exact h1 n hn.le

/-- No free lunch with vanishing risk implies that there is no arbitrage. -/
theorem NoFreeLunchVanishingRisk.noArbitrage (h : NoFreeLunchVanishingRisk P G)
    (hm : ∀ g ∈ G, AEStronglyMeasurable g P) : NoArbitrage P G :=
  noArbitrage_of_subset subset_closure h hm

/-- **Gains with a common lower bound are bounded in probability** if there is no free lunch with
vanishing risk in the convex cone of gains. -/
theorem NoFreeLunchVanishingRisk.bounded_in_probability [IsFiniteMeasure P]
    (h : NoFreeLunchVanishingRisk P (K : Set (Ω → ℝ))) (hm : ∀ g ∈ K, AEStronglyMeasurable g P)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ g ∈ K, (∀ᵐ ω ∂P, -a ≤ g ω) → P.real {ω | R ≤ g ω} < δ :=
  (noFreeLunchVanishingRisk_iff.1 h).bounded_in_probability hm a hδ

/-- **An equivalent separating probability excludes free lunches with vanishing risk**, for every
set of gains. -/
theorem noFreeLunchVanishingRisk_of_separating (hQ : MathFinLib.IsEquivProbMeasure P Q)
    (h : ∀ f ∈ superhedgeable P G, ∫ ω, f ω ∂Q ≤ 0) : NoFreeLunchVanishingRisk P G := by
  have := hQ.isProb
  intro f hf hc
  have hi (f : Lp ℝ ∞ P) : Integrable f Q := (Lp.memLp f).integrable_of_ac_top hQ.ac
  have hle : ∫ ω, f ω ∂Q ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨f', hf', hd⟩ := Metric.mem_closure_iff.1 hc ε hε
    rw [dist_eq_norm] at hd
    calc ∫ ω, f ω ∂Q ≤ ∫ ω, (f' ω + ε) ∂Q := by
          refine integral_mono_ae (hi f) ((hi f').add (integrable_const ε)) (hQ.ac.ae_le ?_)
          filter_upwards [Lp.ae_le_norm_top (f - f'), Lp.coeFn_sub f f'] with ω h1 h2
          rw [h2, Pi.sub_apply, Real.norm_eq_abs] at h1
          linarith [le_abs_self (f ω - f' ω)]
      _ = ∫ ω, f' ω ∂Q + ε := by rw [integral_add (hi f') (integrable_const ε)]; simp
      _ ≤ 0 + ε := by gcongr; exact h f' hf'
  have hf0 : 0 ≤ᵐ[Q] f := hQ.ac.ae_le ((Lp.coeFn_nonneg f).2 hf)
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hf0 (hi f)).1
    (hle.antisymm (integral_nonneg_of_ae hf0))
  exact Lp.ext ((hQ.ac'.ae_eq h0).trans (Lp.coeFn_zero ℝ ∞ P).symm)

/-- A gain which is bounded below has a mean under a separating probability, and the mean is not
positive. -/
theorem integrable_and_integral_nonpos_of_separating (hQ : MathFinLib.IsEquivProbMeasure P Q)
    (h : ∀ f ∈ superhedgeable P G, ∫ ω, f ω ∂Q ≤ 0) {g : Ω → ℝ} (hg : g ∈ G)
    (hm : AEStronglyMeasurable g P) {a : ℝ} (ha : ∀ᵐ ω ∂P, -a ≤ g ω) :
    Integrable g Q ∧ ∫ ω, g ω ∂Q ≤ 0 := by
  have := hQ.isProb
  choose f hf he using fun n : ℕ ↦ exists_superhedgeable_min hg hm ha n
  have he' : ∀ᵐ ω ∂Q, ∀ n, f n ω = min (g ω) n := ae_all_iff.2 fun n ↦ hQ.ac.ae_eq (he n)
  refine integrable_and_integral_le_of_tendsto (b := fun _ ↦ 0)
    (fun n ↦ (Lp.memLp (f n)).integrable_of_ac_top hQ.ac) (integrable_const (-|a|)) (fun n ↦ ?_)
    (.of_forall fun n ↦ h _ (hf n)) tendsto_const_nhds ?_
  · filter_upwards [he', hQ.ac.ae_le ha] with ω h1 h2
    rw [h1 n]
    exact le_min ((neg_le_neg (le_abs_self a)).trans h2)
      ((neg_nonpos.2 (abs_nonneg a)).trans n.cast_nonneg)
  · filter_upwards [he'] with ω h1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈g ω⌉₊] with n hn
    rw [h1 n, min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))]

/-- **Separating laws tested on bounded claims.** Let the gains in `G` be bounded below, each by its
own constant. An equivalent probability is a separating law if and only if no bounded superhedgeable
claim has a positive mean under it. -/
theorem mem_separatingLaws_iff (hQ : MathFinLib.IsEquivProbMeasure P Q)
    (hm : ∀ g ∈ G, AEStronglyMeasurable g P) (hb : ∀ g ∈ G, ∃ a : ℝ, ∀ᵐ ω ∂P, -a ≤ g ω) :
    Q ∈ separatingLaws P G ↔ ∀ f ∈ superhedgeable P G, ∫ ω, f ω ∂Q ≤ 0 := by
  have := hQ.isProb
  refine ⟨fun h f ⟨g, hg, hle⟩ ↦ ?_, fun h ↦ ⟨hQ, fun g hg ↦ ?_⟩⟩
  · exact (integral_mono_ae ((Lp.memLp f).integrable_of_ac_top hQ.ac) (h.2 g hg).1
      (hQ.ac.ae_le hle)).trans (h.2 g hg).2
  · obtain ⟨a, ha⟩ := hb g hg
    exact integrable_and_integral_nonpos_of_separating hQ h hg (hm g hg) ha

/-- **A separating law excludes free lunches with vanishing risk**, for every set of gains. -/
theorem NoFreeLunchVanishingRisk.of_mem_separatingLaws (hQ : Q ∈ separatingLaws P G) :
    NoFreeLunchVanishingRisk P G := by
  have := hQ.1.isProb
  exact noFreeLunchVanishingRisk_of_separating hQ.1 fun f ⟨g, hg, hle⟩ ↦
    (integral_mono_ae ((Lp.memLp f).integrable_of_ac_top hQ.1.ac) (hQ.2 g hg).1
      (hQ.1.ac.ae_le hle)).trans (hQ.2 g hg).2

/-! ### Fatou closed cones -/

/-- **A Fatou closed cone is weak-star closed**: if the claims superhedged by the convex cone `K`
are Fatou closed, then the bounded ones are closed for `σ(L∞, L¹)`. -/
theorem IsFatouClosed.weakStarClosure_eq [IsProbabilityMeasure P]
    (h : IsFatouClosed P (K : Set (Ω → ℝ))) :
    Lp.weakStarClosure (superhedgeable P (K : Set (Ω → ℝ))) = superhedgeable P K := by
  refine (Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence
    (superhedgeableCone P K).convex).2 ?_
  rintro u f hu ⟨c, hc⟩ ht
  have hc0 : 0 < |c| + 1 := by positivity
  choose g hg hle using hu
  obtain ⟨x, hx, hx'⟩ := h (fun n ω ↦ (|c| + 1)⁻¹ * u n ω) (fun ω ↦ (|c| + 1)⁻¹ * f ω)
    (fun n ↦ (Lp.aestronglyMeasurable (u n)).const_mul _)
    (fun n ↦ by
      filter_upwards [hc n] with ω hω
      rw [← div_eq_inv_mul, le_div_iff₀ hc0]
      linarith [neg_abs_le (u n ω), Real.norm_eq_abs (u n ω), le_abs_self c])
    (fun n ↦ ⟨(|c| + 1)⁻¹ • g n, K.smul_mem (inv_nonneg.2 hc0.le) (hg n),
      (hle n).mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω (inv_nonneg.2 hc0.le)⟩)
    (ht.mono fun ω hω ↦ hω.const_mul _)
  refine ⟨(|c| + 1) • x, K.smul_mem hc0.le hx, hx'.mono fun ω hω ↦ ?_⟩
  change (|c| + 1)⁻¹ * f ω ≤ x ω at hω
  rwa [← div_eq_inv_mul, div_le_iff₀' hc0] at hω

/-- **Separation for a Fatou closed cone.** If the claims superhedged by the convex cone `K` are
Fatou closed, then an equivalent probability under which no bounded superhedgeable claim has a
positive mean exists exactly when there is no arbitrage in `K`. -/
theorem IsFatouClosed.exists_separating_iff_noArbitrage [IsProbabilityMeasure P]
    (h : IsFatouClosed P (K : Set (Ω → ℝ))) (hm : ∀ g ∈ K, AEStronglyMeasurable g P) :
    (∃ Q : Measure Ω, MathFinLib.IsEquivProbMeasure P Q ∧
      ∀ f ∈ superhedgeable P (K : Set (Ω → ℝ)), ∫ ω, f ω ∂Q ≤ 0) ↔
        NoArbitrage P (K : Set (Ω → ℝ)) := by
  refine (exists_equivalent_probability_iff_of_isLowerSet (C := superhedgeableCone P K)
    isLowerSet_superhedgeable).trans ?_
  change (∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure (superhedgeable P (K : Set (Ω → ℝ))) →
    f = 0) ↔ _
  rw [h.weakStarClosure_eq]
  refine ⟨fun h' ↦ noArbitrage_of_subset subset_rfl h' hm, fun hna f hf ⟨g, hg, hle⟩ ↦ ?_⟩
  have hf0 := (Lp.coeFn_nonneg f).2 hf
  refine Lp.ext ?_
  filter_upwards [hna g hg (hf0.trans hle), hle, hf0, Lp.coeFn_zero ℝ ∞ P] with ω h1 h2 h3 h4
  rw [h4]
  exact le_antisymm (h2.trans_eq h1) h3

end Payoff

end MeasureTheory
