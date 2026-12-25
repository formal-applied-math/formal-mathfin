/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Probability.Laws.Entropy.MomentConstraints
public import MathFinLib.Risk.EntropicRisk

/-!
# Exponential utility hedging and the entropy dual

A seller owes the discounted liability `H` and can trade a gain `g` in a submodule `G`.
Maximizing expected CARA utility is equivalent to minimizing the entropic risk of `H - g`.
The Esscher tilt of an optimal residual loss is the pricing law when it integrates all gains
and sets their expectations to zero. The Gibbs identity then supplies a dual certificate.

## Main definitions

* `entropicHedgeDomain`: gains whose residual loss has an integrable exponential moment.
* `hedgedEntropicRisk`: the infimum of entropic risks over those gains.
* `finiteEntropyPricingMeasuresForGains`: probability laws of finite relative entropy
  which integrate all gains and price them at zero.
* `exponentialSellerPrice`, `exponentialBuyerPrice`: the two sides of CARA indifference.

## Main results

* `exponentialHedge_duality_of_tilt`: a tilt pricing every gain at zero attains the
  entropy-penalized dual and certifies primal attainment.
* `integrable_and_integral_eq_zero_of_isMinOn_entropicHedge`: at an attained hedge,
  a two-sided exponential moment condition justifies differentiation in trading directions.
* `exists_isMinOn_entropicHedge`, `exists_tilted_integral_eq_zero`: with finitely many instruments,
  an exponential moment of every residual loss, and an equivalent pricing law of finite entropy
  under which the liability is integrable, the hedge exists on any probability space, and its tilt
  prices every gain at zero.
* `mem_finiteEntropyPricingMeasuresForGains_span_iff`: for gains spanned by given functions the
  pricing laws are the laws with these moment constraints.
* `hedgedEntropicRisk_smul`, `exponentialSellerPrice_smul`: scaling the liability by a positive
  number multiplies the risk aversion by that number.
* `integral_caraUtility_add_sub`: expected CARA utility of hedged wealth is an exponential moment
  of the residual loss.
* `isGreatest_caraUtility_of_isLeast_hedgedEntropicRisk`: an attained entropic hedge
  gives the maximum expected exponential utility at any initial capital.
* `eq_exponentialSellerPrice_iff`: the seller's price is the cash payment that makes
  the two maximized expected utilities equal.
* `exponentialSellerPrice_mono_of_isGreatest`,
  `tendsto_exponentialSellerPrice_atTop_of_isGreatest`: for any gains whose price is an attained
  maximum over pricing laws with the entropy penalty, the price grows with the risk aversion and
  tends to the supremum of the means of the claim.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §3.2 and §4.9.
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal
  Semistatic Portfolios*][NutzWieselZhao2023], Propositions 1.1–1.2.

## Tags

exponential utility, relative entropy, indifference price, attainable gains, MSC 91G20,
MSC 91B16, JEL G13, JEL D81
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory InformationTheory ProbabilityTheory Filter
open scoped ENNReal Pointwise Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  {G : Submodule ℝ (Ω → ℝ)} {H g : Ω → ℝ} {γ : ℝ}

/-- The seller restricts to gains for which the exponential moment of the residual is finite. -/
def entropicHedgeDomain (P : Measure Ω) (G : Submodule ℝ (Ω → ℝ)) (H : Ω → ℝ) (γ : ℝ) :
    Set (Ω → ℝ) :=
  {g ∈ G | Integrable (fun ω ↦ Real.exp (γ * (H - g) ω)) P}

/-- The infimum of the entropic risk of the seller's residual loss. -/
noncomputable def hedgedEntropicRisk (P : Measure Ω) (G : Submodule ℝ (Ω → ℝ))
    (H : Ω → ℝ) (γ : ℝ) : ℝ :=
  sInf ((fun g ↦ entropicRisk (H - g) P γ) '' entropicHedgeDomain P G H γ)

/-- Finite-entropy probabilities for which each available gain is integrable with mean zero. -/
def finiteEntropyPricingMeasuresForGains (P : Measure Ω) (G : Submodule ℝ (Ω → ℝ)) :
    Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ klDiv Q P ≠ ∞ ∧
    ∀ g ∈ G, Integrable g Q ∧ (∫ ω, g ω ∂Q) = 0}

/-- The seller's indifference price is the increase in optimized risk upon assuming
the liability. -/
noncomputable def exponentialSellerPrice (P : Measure Ω) (G : Submodule ℝ (Ω → ℝ))
    (H : Ω → ℝ) (γ : ℝ) : ℝ :=
  hedgedEntropicRisk P G H γ - hedgedEntropicRisk P G 0 γ

/-- The buyer pays to acquire the claim, the reverse of receiving cash to assume its negative. -/
noncomputable def exponentialBuyerPrice (P : Measure Ω) (G : Submodule ℝ (Ω → ℝ))
    (H : Ω → ℝ) (γ : ℝ) : ℝ :=
  -exponentialSellerPrice P G (-H) γ

/-- When the liability is scaled by a positive number, rescale trading positions by the
same number and multiply risk aversion by that number. -/
theorem hedgedEntropicRisk_smul {a : ℝ} (ha : 0 < a) :
    hedgedEntropicRisk P G (a • H) γ = a * hedgedEntropicRisk P G H (a * γ) := by
  have hr (k : Ω → ℝ) : entropicRisk (a • H - a • k) P γ =
      a * entropicRisk (H - k) P (a * γ) := by
    rw [← smul_sub, entropicRisk_smul ha.ne']
  have hm (k : Ω → ℝ) : a • k ∈ entropicHedgeDomain P G (a • H) γ ↔
      k ∈ entropicHedgeDomain P G H (a * γ) := by
    refine and_congr (G.smul_mem_iff ha.ne') (iff_of_eq ?_)
    congr 1
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
  have hD : entropicHedgeDomain P G (a • H) γ = (a • ·) '' entropicHedgeDomain P G H (a * γ) := by
    ext g
    rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', ← hm, smul_inv_smul₀ ha.ne']
  rw [hedgedEntropicRisk, hedgedEntropicRisk, hD, Set.image_image,
    ← smul_eq_mul a (sInf _), ← Real.sInf_smul_of_nonneg ha.le, ← Set.image_smul, Set.image_image]
  simp only [hr, smul_eq_mul]

/-- The seller's price for selling `a` units is `a` times the unit price with risk aversion
`a * γ`. -/
theorem exponentialSellerPrice_smul {a : ℝ} (ha : 0 < a) :
    exponentialSellerPrice P G (a • H) γ = a * exponentialSellerPrice P G H (a * γ) := by
  have h0 := hedgedEntropicRisk_smul (P := P) (G := G) (H := 0) (γ := γ) ha
  rw [smul_zero] at h0
  rw [exponentialSellerPrice, exponentialSellerPrice, hedgedEntropicRisk_smul ha, h0, mul_sub]

/-- Expected CARA utility of the wealth `x + g - H` is, up to the cash factor, minus the
exponential moment of the residual loss `H - g`. -/
theorem integral_caraUtility_add_sub (γ x : ℝ) (g H : Ω → ℝ) :
    (∫ ω, caraUtility γ (x + g ω - H ω) ∂P) =
      -(Real.exp (-γ * x) * ∫ ω, Real.exp (γ * (H - g) ω) ∂P) := by
  rw [← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [caraUtility, Pi.sub_apply, ← Real.exp_add]
  ring_nf

/-- Every entropy-penalized expectation under a pricing probability bounds the residual risk
of every admissible hedge. -/
theorem exponentialDual_le_entropicRisk [IsProbabilityMeasure P] (hγ : 0 < γ)
    (hg : g ∈ entropicHedgeDomain P G H γ) (hQ : Q ∈ finiteEntropyPricingMeasuresForGains P G)
    (hHQ : Integrable H Q) :
    (∫ ω, H ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal ≤ entropicRisk (H - g) P γ := by
  have := hQ.1
  obtain ⟨hint, hzero⟩ := hQ.2.2 g hg.1
  have h := integral_sub_inv_mul_klDiv_le_entropicRisk hγ hg.2 hQ.2.1 (hHQ.sub hint)
  simpa only [integral_sub' hHQ hint, hzero, sub_zero] using h

/-- The same bound holds after minimizing the hedge, provided the hedge domain is nonempty. -/
theorem exponentialDual_le_hedgedEntropicRisk [IsProbabilityMeasure P] (hγ : 0 < γ)
    (hD : (entropicHedgeDomain P G H γ).Nonempty)
    (hQ : Q ∈ finiteEntropyPricingMeasuresForGains P G) (hHQ : Integrable H Q) :
    (∫ ω, H ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal ≤ hedgedEntropicRisk P G H γ := by
  refine le_csInf (hD.image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  exact exponentialDual_le_entropicRisk hγ hg hQ hHQ

/-- If the Esscher tilt of a residual risk is itself a pricing probability, the hedge and
the tilt attain the primal and dual values, respectively. The loss is integrable under the
tilt when the liability and all available gains are integrable there. -/
theorem exponentialHedge_duality_of_tilt [IsProbabilityMeasure P] (hγ : 0 < γ)
    (hg : g ∈ entropicHedgeDomain P G H γ)
    (hH : Integrable H (P.tilted fun ω ↦ γ * (H - g) ω))
    (hFair : ∀ k ∈ G, Integrable k (P.tilted fun ω ↦ γ * (H - g) ω) ∧
      (∫ ω, k ω ∂(P.tilted fun ν ↦ γ * (H - g) ν)) = 0) :
    let R := P.tilted fun ω ↦ γ * (H - g) ω
    R ∈ finiteEntropyPricingMeasuresForGains P G ∧
      (∫ ω, H ω ∂R) - γ⁻¹ * (klDiv R P).toReal = hedgedEntropicRisk P G H γ ∧
      IsLeast ((fun k ↦ entropicRisk (H - k) P γ) '' entropicHedgeDomain P G H γ)
        (entropicRisk (H - g) P γ) ∧
      IsGreatest ((fun Q ↦ (∫ ω, H ω ∂Q) - γ⁻¹ * (klDiv Q P).toReal) ''
        {Q ∈ finiteEntropyPricingMeasuresForGains P G | Integrable H Q})
        (hedgedEntropicRisk P G H γ) := by
  let R := P.tilted fun ω ↦ γ * (H - g) ω
  change R ∈ _ ∧ _ = _ ∧ _ ∧ _
  have : IsProbabilityMeasure R := isProbabilityMeasure_tilted hg.2
  obtain ⟨hgi, hgz⟩ := hFair g hg.1
  obtain ⟨hK, he⟩ := klDiv_tilted_ne_top_and_eq_entropicRisk hγ hg.2 (hH.sub hgi)
  have hR : R ∈ finiteEntropyPricingMeasuresForGains P G := ⟨inferInstance, hK, hFair⟩
  have heq : (∫ ω, H ω ∂R) - γ⁻¹ * (klDiv R P).toReal = entropicRisk (H - g) P γ := by
    change (∫ ω, (H - g) ω ∂R) - γ⁻¹ * (klDiv R P).toReal =
      entropicRisk (H - g) P γ at he
    have hsub : (∫ ω, (H - g) ω ∂R) = (∫ ω, H ω ∂R) - ∫ ω, g ω ∂R :=
      integral_sub' (show Integrable H R from hH) (show Integrable g R from hgi)
    rw [hsub, show (∫ ω, g ω ∂R) = 0 from hgz, sub_zero] at he
    exact he
  have hmin : IsLeast ((fun k ↦ entropicRisk (H - k) P γ) '' entropicHedgeDomain P G H γ)
      (entropicRisk (H - g) P γ) := by
    refine ⟨⟨g, hg, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    rw [← heq]
    exact exponentialDual_le_entropicRisk hγ hk hR hH
  have hval : hedgedEntropicRisk P G H γ = entropicRisk (H - g) P γ := hmin.csInf_eq
  refine ⟨hR, heq.trans hval.symm, hmin, ⟨R, ⟨hR, hH⟩, heq.trans hval.symm⟩, ?_⟩
  rintro _ ⟨Q, ⟨hQ, hHQ⟩, rfl⟩
  exact exponentialDual_le_hedgedEntropicRisk hγ ⟨g, hg⟩ hQ hHQ

/-- At an attained optimum, a two-sided exponential-moment neighborhood under the
residual tilt gives a derivative in each trading direction. Those derivatives vanish
because the original hedge minimizes the exponential moment. -/
theorem integrable_and_integral_eq_zero_of_isMinOn_entropicHedge [IsProbabilityMeasure P]
    (hγ : 0 < γ) (hg : g ∈ entropicHedgeDomain P G H γ)
    (hmin : IsMinOn (fun k ↦ entropicRisk (H - k) P γ) (entropicHedgeDomain P G H γ) g)
    (hmom : ∀ k ∈ G, 0 ∈ interior (integrableExpSet k (P.tilted fun ω ↦ γ * (H - g) ω))) :
    ∀ k ∈ G, Integrable k (P.tilted fun ω ↦ γ * (H - g) ω) ∧
      (∫ ω, k ω ∂(P.tilted fun ν ↦ γ * (H - g) ν)) = 0 := by
  intro k hk
  refine integrable_and_integral_tilted_eq_zero hg.2 (hmom k hk) fun t ht ↦ ?_
  have he (ω : Ω) : γ * (H - g) ω + t * k ω = γ * (H - (g - (t / γ) • k)) ω := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  simp only [he] at ht ⊢
  exact (entropicRisk_le_entropicRisk_iff hγ hg.2 ht).1
    (hmin ⟨G.sub_mem hg.1 (G.smul_mem _ hk), ht⟩)

/-- **With finitely many hedging instruments the entropic risk of the residual loss attains its
minimum.** The space of gains `G` is finite-dimensional and every residual loss `H - g` has an
exponential moment. `G` is a linear space, so this is a condition on every multiple of every
instrument; for a bounded liability it excludes a stock with a lognormal price. The other hypothesis
is one pricing law `Q` of finite entropy that is equivalent to `P` and integrates the liability `H`.
Different gains may agree almost surely, so the instruments may be redundant and the minimiser need
not be unique. -/
theorem exists_isMinOn_entropicHedge [IsProbabilityMeasure P] [FiniteDimensional ℝ G] (hγ : 0 < γ)
    (hexp : ∀ g ∈ G, Integrable (fun ω ↦ Real.exp (γ * (H - g) ω)) P)
    (hQ : Q ∈ finiteEntropyPricingMeasuresForGains P G) (hPQ : P ≪ Q) (hH : Integrable H Q) :
    ∃ g ∈ G, IsMinOn (fun k ↦ entropicRisk (H - k) P γ) (entropicHedgeDomain P G H γ) g := by
  have := hQ.1
  have he (k : Ω → ℝ) : (fun ω ↦ Real.exp (γ * (H - k) ω)) =
      fun ω ↦ Real.exp (γ * H ω - (γ • k) ω) := by
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
  have he' (k : Ω → ℝ) : γ • γ⁻¹ • k = k := smul_inv_smul₀ hγ.ne' k
  obtain ⟨g, hg, hmin⟩ := exists_forall_integral_exp_sub_le (G := G) (L := fun ω ↦ γ * H ω)
    (fun g hg ↦ by simpa only [he, he'] using hexp _ (G.smul_mem γ⁻¹ hg)) hQ.2.1 hPQ
    (hH.const_mul γ) hQ.2.2
  refine ⟨γ⁻¹ • g, G.smul_mem _ hg, fun k hk ↦
    (entropicRisk_le_entropicRisk_iff hγ (hexp _ (G.smul_mem _ hg)) hk.2).2 ?_⟩
  simpa only [he, he'] using hmin _ (G.smul_mem γ hk.1)

/-- **The Esscher tilt of the optimal residual loss prices every gain at zero**, if there are
finitely many hedging instruments and an equivalent pricing law of finite entropy. -/
theorem exists_tilted_integral_eq_zero [IsProbabilityMeasure P] [FiniteDimensional ℝ G]
    (hγ : 0 < γ) (hexp : ∀ g ∈ G, Integrable (fun ω ↦ Real.exp (γ * (H - g) ω)) P)
    (hQ : Q ∈ finiteEntropyPricingMeasuresForGains P G) (hPQ : P ≪ Q) (hH : Integrable H Q) :
    ∃ g ∈ G, ∀ k ∈ G, Integrable k (P.tilted fun ω ↦ γ * (H - g) ω) ∧
      ∫ ω, k ω ∂(P.tilted fun ω ↦ γ * (H - g) ω) = 0 := by
  obtain ⟨g, hg, hmin⟩ := exists_isMinOn_entropicHedge hγ hexp hQ hPQ hH
  refine ⟨g, hg, integrable_and_integral_eq_zero_of_isMinOn_entropicHedge hγ
    ⟨hg, hexp g hg⟩ hmin fun k hk ↦ ?_⟩
  suffices h : integrableExpSet k (P.tilted fun ω ↦ γ * (H - g) ω) = Set.univ by
    rw [h, interior_univ]
    exact Set.mem_univ 0
  refine Set.eq_univ_of_forall fun t ↦ (integrable_tilted_iff (hexp g hg) _).2 ?_
  refine (hexp (g - (t / γ) • k) (G.sub_mem hg (G.smul_mem _ hk))).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [smul_eq_mul, ← Real.exp_add, Pi.sub_apply, Pi.smul_apply]
  congr 1
  field_simp
  ring

/-- **Pricing laws and moment laws.** If the gains are the linear combinations of the functions
`u i`, `i ∈ s`, the pricing laws of finite entropy are the moment laws of finite entropy. -/
theorem mem_finiteEntropyPricingMeasuresForGains_span_iff {ι : Type*} {u : ι → Ω → ℝ} {s : Set ι} :
    Q ∈ finiteEntropyPricingMeasuresForGains P (Submodule.span ℝ (u '' s)) ↔
      Q ∈ momentLaws u s ∧ klDiv Q P ≠ ∞ :=
  ⟨fun h ↦ ⟨⟨h.1, fun _ hi ↦ h.2.2 _ (Submodule.subset_span (Set.mem_image_of_mem u hi))⟩, h.2.1⟩,
    fun ⟨h, hP⟩ ↦ ⟨h.1, hP, fun _ hg ↦ integrable_and_integral_eq_zero_of_mem_span h hg⟩⟩

/-- The optimized exponential utility is a strictly decreasing function of the minimum
residual risk. Initial wealth enters only through the deterministic cash term. -/
theorem isGreatest_caraUtility_of_isLeast_hedgedEntropicRisk [IsProbabilityMeasure P]
    (hγ : 0 < γ) (x : ℝ)
    (hmin : IsLeast ((fun g ↦ entropicRisk (H - g) P γ) '' entropicHedgeDomain P G H γ)
      (hedgedEntropicRisk P G H γ)) :
    IsGreatest ((fun g ↦ ∫ ω, caraUtility γ (x + g ω - H ω) ∂P) ''
      entropicHedgeDomain P G H γ)
      (-Real.exp (γ * (hedgedEntropicRisk P G H γ - x))) := by
  have heval (g : Ω → ℝ) (hg : g ∈ entropicHedgeDomain P G H γ) :
      (∫ ω, caraUtility γ (x + g ω - H ω) ∂P) =
        -Real.exp (γ * (entropicRisk (H - g) P γ - x)) := by
    rw [integral_caraUtility_add_sub, entropicRisk, mul_sub, mul_inv_cancel_left₀ hγ.ne',
      Real.exp_sub, Real.exp_log (integral_exp_pos hg.2), neg_mul, Real.exp_neg, inv_mul_eq_div]
  obtain ⟨g, hg, heq⟩ := hmin.1
  change entropicRisk (H - g) P γ = hedgedEntropicRisk P G H γ at heq
  refine ⟨⟨g, hg, (heval g hg).trans (by rw [heq])⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  change (∫ ω, caraUtility γ (x + k ω - H ω) ∂P) ≤ _
  rw [heval k hk]
  exact neg_le_neg (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hmin.2 ⟨k, hk, rfl⟩) x) hγ.le))

/-- The cash that makes the seller's attained utility with the claim equal to her attained
utility without it is uniquely the difference of the two optimized entropic risks. -/
theorem eq_exponentialSellerPrice_iff [IsProbabilityMeasure P] (hγ : 0 < γ) {x m : ℝ}
    (hH : IsLeast ((fun g ↦ entropicRisk (H - g) P γ) '' entropicHedgeDomain P G H γ)
      (hedgedEntropicRisk P G H γ))
    (h0 : IsLeast ((fun g ↦ entropicRisk (-g) P γ) '' entropicHedgeDomain P G 0 γ)
      (hedgedEntropicRisk P G 0 γ)) :
    m = exponentialSellerPrice P G H γ ↔ ∃ u,
      IsGreatest ((fun g ↦ ∫ ω, caraUtility γ (x + m + g ω - H ω) ∂P) ''
        entropicHedgeDomain P G H γ) u ∧
      IsGreatest ((fun g ↦ ∫ ω, caraUtility γ (x + g ω) ∂P) ''
        entropicHedgeDomain P G 0 γ) u := by
  have hwith := isGreatest_caraUtility_of_isLeast_hedgedEntropicRisk hγ (x + m) hH
  have hwithout := isGreatest_caraUtility_of_isLeast_hedgedEntropicRisk hγ x
    (H := (0 : Ω → ℝ)) (by simpa only [zero_sub] using h0)
  simp only [Pi.zero_apply, sub_zero] at hwithout
  constructor
  · intro hm
    refine ⟨_, hwith, ?_⟩
    have he : hedgedEntropicRisk P G H γ - (x + m) = hedgedEntropicRisk P G 0 γ - x := by
      rw [hm, exponentialSellerPrice]
      ring
    rwa [he]
  · rintro ⟨u, huH, hu0⟩
    have he := (hwith.unique huH).trans (hwithout.unique hu0).symm
    have hr := mul_right_injective₀ hγ.ne' (Real.exp_injective (neg_injective he))
    unfold exponentialSellerPrice
    linarith

/-! ### The price as an attained maximum over pricing laws

On a finite state space and in continuous time the seller's price is the greatest value of
`E_Q[H] - (H(Q|P) - H(Q₀|P)) / γ` over a set of pricing laws `Q`, where `Q₀` has the least entropy.
The statements of this section use nothing else. -/

/-- **The seller's price grows with the risk aversion**, if at both risk aversions it is the
greatest value of `E_Q[H] - (H(Q|P) - H(Q₀|P)) / γ` over the laws `Q` in `𝒬`, and no law in `𝒬` has
a smaller entropy than `Q₀`. -/
theorem exponentialSellerPrice_mono_of_isGreatest {𝒬 : Set (Measure Ω)} {Q₀ : Measure Ω} {γ' : ℝ}
    (hmin : ∀ Q ∈ 𝒬, (klDiv Q₀ P).toReal ≤ (klDiv Q P).toReal) (hγ : 0 < γ) (hγ' : γ ≤ γ')
    (h : IsGreatest ((fun Q : Measure Ω ↦
        ∫ ω, H ω ∂Q - γ⁻¹ * ((klDiv Q P).toReal - (klDiv Q₀ P).toReal)) '' 𝒬)
      (exponentialSellerPrice P G H γ))
    (h' : IsGreatest ((fun Q : Measure Ω ↦
        ∫ ω, H ω ∂Q - γ'⁻¹ * ((klDiv Q P).toReal - (klDiv Q₀ P).toReal)) '' 𝒬)
      (exponentialSellerPrice P G H γ')) :
    exponentialSellerPrice P G H γ ≤ exponentialSellerPrice P G H γ' := by
  obtain ⟨Q, hQ, h1⟩ := h.1
  have h2 := h'.2 ⟨Q, hQ, rfl⟩
  rw [← h1]
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hγ hγ')
    (sub_nonneg.2 (hmin Q hQ))) _) h2

/-- **The price for large risk aversion.** Let the seller's price be, at each risk aversion, the
greatest value of `E_Q[H] - (H(Q|P) - H(Q₀|P)) / γ` over the laws `Q` in `𝒬`, where no law in `𝒬`
has a smaller entropy than `Q₀`, and let `L` be the supremum of the means `E_Q[H]` over `𝒬`. Then
the price tends to `L` as the risk aversion tends to infinity. -/
theorem tendsto_exponentialSellerPrice_atTop_of_isGreatest {𝒬 : Set (Measure Ω)} {Q₀ : Measure Ω}
    {L : ℝ} (h : ∀ γ : ℝ, 0 < γ → IsGreatest ((fun Q : Measure Ω ↦
        ∫ ω, H ω ∂Q - γ⁻¹ * ((klDiv Q P).toReal - (klDiv Q₀ P).toReal)) '' 𝒬)
      (exponentialSellerPrice P G H γ))
    (hmin : ∀ Q ∈ 𝒬, (klDiv Q₀ P).toReal ≤ (klDiv Q P).toReal)
    (hL : IsLUB ((fun Q : Measure Ω ↦ ∫ ω, H ω ∂Q) '' 𝒬) L) :
    Tendsto (fun γ ↦ exponentialSellerPrice P G H γ) atTop (𝓝 L) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨Q, hQ, rfl⟩, haQ, -⟩ := hL.exists_between ha
    have hlim : Tendsto (fun γ : ℝ ↦
        ∫ ω, H ω ∂Q - γ⁻¹ * ((klDiv Q P).toReal - (klDiv Q₀ P).toReal)) atTop
        (𝓝 (∫ ω, H ω ∂Q)) := by
      simpa using (tendsto_inv_atTop_zero.mul_const _).const_sub (∫ ω, H ω ∂Q)
    filter_upwards [hlim.eventually (lt_mem_nhds haQ), eventually_gt_atTop 0] with γ h1 hγ
    exact h1.trans_le ((h γ hγ).2 ⟨Q, hQ, rfl⟩)
  · filter_upwards [eventually_gt_atTop 0] with γ hγ
    obtain ⟨Q, hQ, h1⟩ := (h γ hγ).1
    rw [← h1]
    exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (inv_nonneg.2 hγ.le)
      (sub_nonneg.2 (hmin Q hQ)))) ((hL.1 ⟨Q, hQ, rfl⟩).trans_lt hb)

end MathFinLib
