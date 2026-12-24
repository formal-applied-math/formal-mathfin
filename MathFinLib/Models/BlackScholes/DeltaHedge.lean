/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.PriceGreeks
public import MathFinLib.Pricing.DeltaHedging
public import MathFinLib.Probability.Brownian.Ito.Filtered.PredictableModification
public import MathFinLib.Probability.Gaussian.NormalQuantile
public import MathFinLib.Probability.Gaussian.NormalTail

/-!
# The Black–Scholes delta hedge of a call

Let `C(t, x)` be the Black–Scholes price of a call with strike `K` and maturity `T`, at the rate `r`
and the volatility `σ > 0`. Let `S` be a positive price with an Itô differential
`dS = a dt + ∑ⱼ ηⱼ dBʲ` and `∑ⱼ ηⱼ² = σ² S²`. Then holding `Φ(d₁(S_t, T − t))` shares and the rest
of `C(t, S_t)` in the bank account `e^{rt}` is self-financing on `[0, T]`, and it is worth the
payoff `(S_T − K)⁺` at `T` (`isSelfFinancingPortfolio_hedge`).

Only the volatility of the stock is assumed. The drift `a` is any predictable process that is
integrable in time, and the stock may be driven by several Brownian motions with random
coefficients, provided that its volatility is `σ`: the Black–Scholes hedge works in every such
market, and under every measure that keeps the equation. The differential of the value is

  `dC(t, S_t) = Δ_t dS_t + r (C(t, S_t) − Δ_t S_t) dt`,

and discounting leaves `d(e^{−rt} C(t, S_t)) = Δ_t d(e^{−rt} S_t)`.

The proof is the delta hedge of a general pricing function
(`isSelfFinancingPortfolio_of_pricingEquation_of_lt`) with the Black–Scholes equation
(`bs_pde_holds`). The price is singular at the maturity: its derivatives are used before `T` only.
At `T` it is enough that `C(t, S_t)` tends to the payoff along the path
(`tendsto_bsCallPrice_payoff`) and that the gain is integrable, which holds because the delta is
between `0` and `1` and the price between `0` and the spot.

At the maturity itself `Φ(d₁)` has no meaning, since `d₁` divides by the remaining time. The number
that Lean assigns to it there does not matter: one date does not contribute to a gain, and the bank
position is defined as the rest of the price, so the value at `T` is the payoff.

## Main definitions

* `hedgeDelta`, `hedgeBankUnits`: the holdings in the stock and in the bank account, along the path
  of any stock.

## Main results

* `hasC12On_bsCallPrice`: the call price is of class `C^{1,2}` before the maturity.
* `tendsto_bsCallPrice_payoff`: the call price tends to the payoff.
* `isSelfFinancingPortfolio_hedge`: the delta hedge is self-financing up to the maturity.
* `hasItoDifferential_bsCallPrice`, `hasItoDifferential_discounted_bsCallPrice`: the differential of
  the call price and of the discounted call price along the path.

## References

* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], 15.6

## Tags

Black–Scholes, delta hedging, replication, Itô formula, self-financing strategy,
Black–Scholes PDE, MSC 91G20, MSC 60H05, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology Set
open FilteredIto FilteredIto.CommonIto FilteredIto.CommonNoise FilteredIto.CommonPredictable
open ContinuousMarket (IsSelfFinancingPortfolio isSelfFinancingPortfolio_elim_iff
  isSelfFinancingPortfolio_of_pricingEquation_of_lt)
open ItoLocalMartingale (nullsAlg)
open scoped NNReal

variable {K r σ : ℝ}

/-! ### The call price before and at the maturity -/

/-- `d₁` is continuous in any continuous positive price and time to maturity. -/
theorem continuous_bsd1_comp {X : Type*} [TopologicalSpace X] {g τ : X → ℝ} (hK : 0 < K)
    (hσ : 0 < σ) (hg : Continuous g) (hg0 : ∀ x, 0 < g x) (hτ : Continuous τ)
    (hτ0 : ∀ x, 0 < τ x) : Continuous fun x ↦ bsd1 (g x) K r σ (τ x) := by
  unfold bsd1
  refine Continuous.div ((((hg.div_const K).log fun x ↦ (div_pos (hg0 x) hK).ne').add
    (continuous_const.mul hτ))) (continuous_const.mul (Real.continuous_sqrt.comp hτ)) fun x ↦ ?_
  exact (mul_pos hσ (Real.sqrt_pos.2 (hτ0 x))).ne'

/-- **The Black–Scholes call price is of class `C^{1,2}` before the maturity**, at positive spots,
with the closed forms of theta, delta and gamma. -/
theorem hasC12On_bsCallPrice (hK : 0 < K) (hσ : 0 < σ) (r T : ℝ) :
    HasC12On (fun p : ℝ × (Unit → ℝ) ↦ bsCallPrice K r σ (p.2 ()) (T - p.1))
      (fun p ↦ -(σ * p.2 () * gaussianPDFReal 0 1 (bsd1 (p.2 ()) K r σ (T - p.1))
          / (2 * Real.sqrt (T - p.1))
        + r * K * Real.exp (-(r * (T - p.1))) * Phi (bsd2 (p.2 ()) K r σ (T - p.1))))
      (fun _ p ↦ Phi (bsd1 (p.2 ()) K r σ (T - p.1)))
      (fun _ _ p ↦ bsGamma K r (p.2 ()) (T - p.1) σ) {p | p.1 < T ∧ 0 < p.2 ()} := by
  let U : Set (ℝ × ℝ) := {p | p.1 < T ∧ 0 < p.2}
  have hU : IsOpen U := (isOpen_lt continuous_fst continuous_const).and
    (isOpen_lt continuous_const continuous_snd)
  have hd1 : ContinuousOn (fun p : ℝ × ℝ ↦ bsd1 p.2 K r σ (T - p.1)) U :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      continuous_bsd1_comp (g := fun p : U ↦ p.1.2) (τ := fun p : U ↦ T - p.1.1) hK hσ
        (by fun_prop) (fun p ↦ p.2.2) (by fun_prop) fun p ↦ sub_pos.2 p.2.1
  have hsq : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (T - p.1)) U :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (T - p.1)).continuousOn
  have hsq0 (p : ℝ × ℝ) (hp : p ∈ U) : Real.sqrt (T - p.1) ≠ 0 :=
    (Real.sqrt_pos.2 (sub_pos.2 hp.1)).ne'
  have hd2 : ContinuousOn (fun p : ℝ × ℝ ↦ bsd2 p.2 K r σ (T - p.1)) U :=
    hd1.sub (continuousOn_const.mul hsq)
  have hx : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) U := continuousOn_snd
  have he : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-(r * (T - p.1)))) U :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(r * (T - p.1)))).continuousOn
  have hφ := (continuous_gaussianPDFReal 0 1).comp_continuousOn hd1
  have hΦ1 := continuous_Phi.comp_continuousOn hd1
  have hΦ2 := continuous_Phi.comp_continuousOn hd2
  refine (HasC12On.of_scalar (U := U) (f := fun t x ↦ bsCallPrice K r σ x (T - t))
    (f_t := fun t x ↦ -(σ * x * gaussianPDFReal 0 1 (bsd1 x K r σ (T - t))
        / (2 * Real.sqrt (T - t))
      + r * K * Real.exp (-(r * (T - t))) * Phi (bsd2 x K r σ (T - t))))
    (f_x := fun t x ↦ Phi (bsd1 x K r σ (T - t))) (f_xx := fun t x ↦ bsGamma K r x (T - t) σ)
    (fun p hp ↦ hasDerivAt_bsCallPrice_t hK hσ (interior_subset hp).2 (interior_subset hp).1)
    (fun p hp ↦ hasDerivAt_bsCallPrice_S hK hσ hp.2 (sub_pos.2 hp.1))
    (fun p hp ↦ hasDerivAt_Phi_bsd1_S hK hσ hp.2 (sub_pos.2 hp.1)) ?_ ?_ hΦ1 ?_).mono fun p hp ↦ hp
  · exact ((hx.mul hΦ1).sub ((continuousOn_const.mul he).mul hΦ2)).congr fun p hp ↦
      bsCallPrice_eq_formula hp.2 hK hσ (sub_pos.2 hp.1)
  · exact ((((continuousOn_const.mul hx).mul hφ).div (continuousOn_const.mul hsq) fun p hp ↦
      mul_ne_zero two_ne_zero (hsq0 p hp)).add ((continuousOn_const.mul he).mul hΦ2)).neg
  · exact hφ.div ((hx.mul continuousOn_const).mul hsq) fun p hp ↦
      mul_ne_zero (mul_ne_zero hp.2.ne' hσ.ne') (hsq0 p hp)

/-- **The Black–Scholes call value converges to the call payoff at maturity.** If `S → S* > 0`
and the time to maturity `τ → 0⁺` along a filter, then `bsCallFormula K r σ S τ → (S* − K)⁺`. Write
`V = S(Φ(d₁) − Φ(d₂)) + (S − Ke^{−rτ})Φ(d₂)`: the first term is at most `S σ √τ`
(`Phi_sub_le`, `d₁ − d₂ = σ√τ`), and `Φ(d₂) → 1` or `0` according as `S* > K` or `S* < K`,
while at `S* = K` the factor `S − Ke^{−rτ}` tends to `0`. -/
theorem tendsto_bsCallFormula_payoff {α : Type*} {l : Filter α} {S' : ℝ} {S τ : α → ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (hS' : 0 < S') (hS : Tendsto S l (𝓝 S'))
    (hτ : Tendsto τ l (𝓝[>] 0)) :
    Tendsto (fun a ↦ bsCallFormula K r σ (S a) (τ a)) l (𝓝 (max (S' - K) 0)) := by
  have hτ0 : Tendsto τ l (𝓝 0) := hτ.mono_right nhdsWithin_le_nhds
  have hτpos : ∀ᶠ a in l, 0 < τ a := (tendsto_nhdsWithin_iff.1 hτ).2
  have hSpos : ∀ᶠ a in l, 0 < S a := hS.eventually (lt_mem_nhds hS')
  have hsq : Tendsto (fun a ↦ σ * Real.sqrt (τ a)) l (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hτ0).const_mul σ
  have hdecomp (a : ℝ) (s : ℝ) : bsCallFormula K r σ s a =
      s * (Phi (bsd1 s K r σ a) - Phi (bsd2 s K r σ a))
        + (s - K * Real.exp (-(r * a))) * Phi (bsd2 s K r σ a) := by
    unfold bsCallFormula; ring
  -- the first term vanishes
  have hT1 : Tendsto (fun a ↦ S a * (Phi (bsd1 (S a) K r σ (τ a))
      - Phi (bsd2 (S a) K r σ (τ a)))) l (𝓝 0) := by
    have hd (a : α) : bsd2 (S a) K r σ (τ a) ≤ bsd1 (S a) K r σ (τ a) := by
      unfold bsd2; linarith [mul_nonneg hσ.le (Real.sqrt_nonneg (τ a))]
    refine squeeze_zero' (g := fun a ↦ S a * (σ * Real.sqrt (τ a))) ?_ ?_
      (by simpa using hS.mul hsq)
    · filter_upwards [hSpos] with a ha
      exact mul_nonneg ha.le (sub_nonneg.2 (strictMono_Phi.monotone (hd a)))
    · filter_upwards [hSpos] with a ha
      exact mul_le_mul_of_nonneg_left ((Phi_sub_le (hd a)).trans_eq (by unfold bsd2; ring)) ha.le
  -- the second term
  have hE : Tendsto (fun a ↦ Real.exp (-(r * τ a))) l (𝓝 1) := by
    simpa [Function.comp_def] using
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(r * x))).tendsto 0).comp hτ0
  have hA : Tendsto (fun a ↦ S a - K * Real.exp (-(r * τ a))) l (𝓝 (S' - K)) := by
    simpa using hS.sub (hE.const_mul K)
  have hnum : Tendsto (fun a ↦ Real.log (S a / K) + (r + σ ^ 2 / 2) * τ a) l
      (𝓝 (Real.log (S' / K))) := by
    simpa using ((hS.div_const K).log (div_pos hS' hK).ne').add (hτ0.const_mul (r + σ ^ 2 / 2))
  have hinv : Tendsto (fun a ↦ (σ * Real.sqrt (τ a))⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hsq,
      hτpos.mono fun a ha ↦ mul_pos hσ (Real.sqrt_pos.2 ha)⟩)
  have hd2 (a : α) : bsd2 (S a) K r σ (τ a) =
      (Real.log (S a / K) + (r + σ ^ 2 / 2) * τ a) * (σ * Real.sqrt (τ a))⁻¹
        + -(σ * Real.sqrt (τ a)) := by
    unfold bsd2 bsd1; ring
  have hT2 : Tendsto (fun a ↦ (S a - K * Real.exp (-(r * τ a))) *
      Phi (bsd2 (S a) K r σ (τ a))) l (𝓝 (max (S' - K) 0)) := by
    rcases lt_trichotomy S' K with hlt | heq | hgt
    · have hbot : Tendsto (fun a ↦ bsd2 (S a) K r σ (τ a)) l atBot :=
        ((Tendsto.neg_mul_atTop (Real.log_neg (div_pos hS' hK) ((div_lt_one hK).2 hlt)) hnum
          hinv).atBot_add hsq.neg).congr fun a ↦ (hd2 a).symm
      rw [max_eq_right (by linarith)]
      simpa using hA.mul (tendsto_Phi_atBot.comp hbot)
    · have hA0 : Tendsto (fun a ↦ ‖S a - K * Real.exp (-(r * τ a))‖) l (𝓝 0) := by
        simpa [heq] using hA.norm
      rw [heq, sub_self, max_self]
      refine squeeze_zero_norm (fun a ↦ ?_) hA0
      rw [norm_mul, Real.norm_of_nonneg (Phi_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Phi_le_one _)
    · have htop : Tendsto (fun a ↦ bsd2 (S a) K r σ (τ a)) l atTop :=
        ((Tendsto.pos_mul_atTop (Real.log_pos ((one_lt_div hK).2 hgt)) hnum
          hinv).atTop_add hsq.neg).congr fun a ↦ (hd2 a).symm
      rw [max_eq_left (by linarith)]
      simpa using hA.mul (tendsto_Phi_atTop.comp htop)
  simpa [hdecomp] using hT1.add hT2

/-- **The call price tends to the payoff at the maturity**, along any spot that has a positive
limit. -/
theorem tendsto_bsCallPrice_payoff {α : Type*} {l : Filter α} {S' : ℝ} {S τ : α → ℝ} (hK : 0 < K)
    (hσ : 0 < σ) (hS' : 0 < S') (hS : Tendsto S l (𝓝 S')) (hτ : Tendsto τ l (𝓝[>] 0)) :
    Tendsto (fun a ↦ bsCallPrice K r σ (S a) (τ a)) l (𝓝 (max (S' - K) 0)) :=
  (tendsto_bsCallFormula_payoff hK hσ hS' hS hτ).congr' <| by
    filter_upwards [hS.eventually (lt_mem_nhds hS'), (tendsto_nhdsWithin_iff.1 hτ).2] with a h1 h2
    exact (bsCallPrice_eq_formula h1 hK hσ h2).symm

/-! ### The holdings -/

section Holdings

variable {Ω : Type*} {T : ℝ} {S : ℝ≥0 → Ω → ℝ}

/-- The delta `Φ(d₁(S_t, T − t))` of the call along the path of the stock `S`, for `t < T`. -/
noncomputable def hedgeDelta (K r σ T : ℝ) (S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Phi (bsd1 (S t ω) K r σ (T - t))

/-- The units of the bank account `e^{rt}` in the hedge: what is left of the call price after the
purchase of the shares. -/
noncomputable def hedgeBankUnits (K r σ T : ℝ) (S : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (bsCallPrice K r σ (S t ω) (T - t) - hedgeDelta K r σ T S t ω * S t ω) / Real.exp (r * t)

/-- The delta is between `0` and `1`. -/
theorem norm_hedgeDelta_le_one (t : ℝ≥0) (ω : Ω) : ‖hedgeDelta K r σ T S t ω‖ ≤ 1 :=
  (Real.norm_of_nonneg (Phi_nonneg _)).trans_le (Phi_le_one _)

/-- The cash in the bank account. -/
theorem hedgeBankUnits_mul_exp (t : ℝ≥0) (ω : Ω) :
    hedgeBankUnits K r σ T S t ω * Real.exp (r * t)
      = bsCallPrice K r σ (S t ω) (T - t) - hedgeDelta K r σ T S t ω * S t ω :=
  div_mul_cancel₀ _ (Real.exp_pos _).ne'

/-- The delta at one date is measurable for any information that contains the stock price at that
date. -/
theorem stronglyMeasurable_hedgeDelta {m : MeasurableSpace Ω} {t : ℝ≥0} (hS : Measurable[m] (S t)) :
    StronglyMeasurable[m] (hedgeDelta K r σ T S t) := by
  have hf : Measurable fun x : ℝ ↦ Phi (bsd1 x K r σ (T - t)) := by
    have := continuous_Phi.measurable
    unfold bsd1
    fun_prop
  exact (hf.comp hS).stronglyMeasurable

variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

/-- The call price along a predictable stock is predictable. -/
theorem isStronglyPredictable_bsCallPrice (hS : IsStronglyPredictable ℱ S) :
    IsStronglyPredictable ℱ fun t ω ↦ bsCallPrice K r σ (S t ω) (T - t) :=
  FilteredIto.IsStronglyPredictable.comp_time hS (f := fun t x ↦ bsCallPrice K r σ x (T - t))
    ((measurable_bsCallPrice K r σ).comp (measurable_snd.prodMk (by fun_prop)))

/-- The delta along a predictable stock is predictable. -/
theorem isStronglyPredictable_hedgeDelta (hS : IsStronglyPredictable ℱ S) :
    IsStronglyPredictable ℱ (hedgeDelta K r σ T S) := by
  have hf : Measurable (Function.uncurry fun (t : ℝ≥0) (x : ℝ) ↦ Phi (bsd1 x K r σ (T - t))) := by
    have := continuous_Phi.measurable
    unfold bsd1
    fun_prop
  exact FilteredIto.IsStronglyPredictable.comp_time hS hf

/-- The bank position along a predictable stock is predictable. -/
theorem isStronglyPredictable_hedgeBankUnits (hS : IsStronglyPredictable ℱ S) :
    IsStronglyPredictable ℱ (hedgeBankUnits K r σ T S) :=
  have he : IsStronglyPredictable ℱ fun (t : ℝ≥0) (_ : Ω) ↦ Real.exp (r * t) :=
    FilteredIto.IsStronglyPredictable.comp_time hS (f := fun t _ ↦ Real.exp (r * t))
      (by fun_prop)
  ((isStronglyPredictable_bsCallPrice hS).sub
    ((isStronglyPredictable_hedgeDelta hS).mul hS)).div he

end Holdings

/-! ### The hedge is self-financing -/

section Hedge

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {S a : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ}
  (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hT : 0 < T) (hK : 0 < K)
  (hσ : 0 < σ) (hSp : IsStronglyPredictable ℱ S) (hS : HasItoDifferential hB T S a η)
  (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < S t ω)
  (hvol : ∀ᵐ ω ∂μ, ∀ᵐ (s : ℝ≥0) ∂timeMeasureT T, ∑ j, η j s ω ^ 2 = (σ * S s ω) ^ 2)
include hBc h0 hT hK hσ hSp hS hpos hvol

/-- **The Black–Scholes hedge of a call is self-financing up to and including the maturity.** Let
the stock be positive on `[0, T]` with `dS = a dt + ∑ⱼ ηⱼ dBʲ` and `∑ⱼ ηⱼ² = σ² S²` for a constant
`σ > 0`. Then `Φ(d₁(S_t, T − t))` shares and the rest of the Black–Scholes price in the bank account
`e^{rt}` are self-financing on `[0, T]`. The drift `a` is any coefficient that is integrable in
time. The Brownian paths are continuous and the null events are known at time zero. -/
theorem isSelfFinancingPortfolio_hedge :
    IsSelfFinancingPortfolio hB T
      (fun k : Option Unit ↦ k.elim (fun t _ ↦ Real.exp (r * t)) fun _ ↦ S)
      fun k ↦ k.elim (hedgeBankUnits K r σ T S) fun _ ↦ hedgeDelta K r σ T S := by
  have hU : IsOpen {p : ℝ × (Unit → ℝ) | p.1 < T ∧ 0 < p.2 ()} :=
    (isOpen_lt continuous_fst continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  have hsum (f : Unit → ℝ) : ∑ i, f i = f () := Fintype.sum_unique f
  have hc := hS.ae_continuousOn hBc
  have hΔ (p : ENNReal) : PredictableMemLp ℱ μ T p (hedgeDelta K r σ T S) :=
    .of_norm_le (isStronglyPredictable_hedgeDelta hSp) (g := fun _ _ ↦ 1)
      (fun _ ↦ continuousOn_const) fun ω s _ ↦ norm_hedgeDelta_le_one s ω
  have hcash : PredictableMemLp ℱ μ T 1 fun s ω ↦
      bsCallPrice K r σ (S s ω) (T - s) - hedgeDelta K r σ T S s ω * S s ω := by
    refine .of_ae_norm_le h0 ((isStronglyPredictable_bsCallPrice hSp).sub
      ((isStronglyPredictable_hedgeDelta hSp).mul hSp)) (g := fun ω s ↦ S s ω) hc ?_
    filter_upwards [hpos] with ω h s hs
    have h1 := bsCallPrice_nonneg K r σ (S s ω) (T - s)
    have h2 := bsCallPrice_le_spot K r σ (S s ω) (T - s) (h s hs).le hK.le
    have h3 : 0 ≤ hedgeDelta K r σ T S s ω * S s ω := mul_nonneg (Phi_nonneg _) (h s hs).le
    have h4 : hedgeDelta K r σ T S s ω * S s ω ≤ S s ω :=
      mul_le_of_le_one_left (h s hs).le (Phi_le_one _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine isSelfFinancingPortfolio_of_pricingEquation_of_lt (ρ := fun _ _ ↦ r)
    (S := fun _ : Unit ↦ S) (φ := fun _ ↦ hedgeDelta K r σ T S) hBc h0 hT
    (HasItoDifferential.exp_mul hB hBc T r) (fun _ ↦ hS) hU (hasC12On_bsCallPrice hK hσ r T)
    (hpos.mono fun ω h t ht ↦ ⟨NNReal.coe_lt_coe.2 ht, h t ht.le⟩) ?_
    (fun _ ↦ isStronglyPredictable_hedgeDelta hSp) (isStronglyPredictable_hedgeBankUnits hSp)
    (fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω t _ ↦ ?_) ?_
    (fun j ↦ ?_) ?_
  · -- the Black–Scholes equation along the path, before `T`
    have hlt : ∀ᵐ s ∂timeMeasureT T, s < T := by
      have h1 : ∀ᵐ s ∂timeMeasureT T, s ≠ T :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (ItoIntegralL2.timeMeasure_singleton T))
      filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with s h2 h3 using h3.2.lt_of_ne h2
    filter_upwards [hpos, hvol] with ω h1 h2
    filter_upwards [h2, hlt] with s h3 hs
    have hs' : (s : ℝ) < T := NNReal.coe_lt_coe.2 hs
    have h4 : ∑ j, η j s ω * η j s ω = (σ * S s ω) ^ 2 := by simpa only [← sq] using h3
    have h5 := bs_pde_holds (K := K) (r := r) hσ (h1 s hs.le) hs'
    rw [← bsCallPrice_eq_formula (h1 s hs.le) hK hσ (sub_pos.2 hs')] at h5
    simp only [itoDriftND, hsum, h4, bsGamma]
    linear_combination h5
  · rw [hsum, hedgeBankUnits_mul_exp, sub_add_cancel]
  · refine ((hcash.const_mul r).add ((hΔ ⊤).mul hS.drift)).congr
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    rw [hsum]
    linear_combination -r * hedgeBankUnits_mul_exp (K := K) (r := r) (σ := σ) (T := T) (S := S) s ω
  · exact ((hΔ ⊤).mul (hS.noise j)).congr
      (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp only [hsum])
  · -- the price tends to the payoff, which is the value of the holdings at `T`
    filter_upwards [hpos, hc] with ω h1 h2
    rw [hsum, hedgeBankUnits_mul_exp, sub_add_cancel, sub_self, bsCallPrice_zero_tau]
    refine tendsto_bsCallPrice_payoff hK hσ (h1 T le_rfl)
      ((h2 T ⟨zero_le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT hT)))
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h := (tendsto_const_nhds (x := (T : ℝ))).sub (NNReal.continuous_coe.tendsto T)
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (NNReal.coe_lt_coe.2 ht)

/-- **The differential of the call price along the stock**: on `[0, T]`, with
`Δ_t = Φ(d₁(S_t, T − t))`, `dC(t, S_t) = Δ_t dS_t + r (C(t, S_t) − Δ_t S_t) dt`. At `T` the value is
the payoff (`bsCallPrice_zero_tau`). -/
theorem hasItoDifferential_bsCallPrice :
    HasItoDifferential hB T (fun t ω ↦ bsCallPrice K r σ (S t ω) (T - t))
      (fun s ω ↦ hedgeDelta K r σ T S s ω * a s ω
        + r * (bsCallPrice K r σ (S s ω) (T - s) - hedgeDelta K r σ T S s ω * S s ω))
      fun j s ω ↦ hedgeDelta K r σ T S s ω * η j s ω := by
  have hsum (f : Unit → ℝ) : ∑ i, f i = f () := Fintype.sum_unique f
  refine ((isSelfFinancingPortfolio_elim_iff hBc (HasItoDifferential.exp_mul hB hBc T r)
    fun _ ↦ hS).mp (isSelfFinancingPortfolio_hedge hBc h0 hT hK hσ hSp hS hpos hvol)).2.congr
    (ae_of_all _ fun ω t _ ↦ ?_) (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ ?_
  · rw [hsum, hedgeBankUnits_mul_exp, sub_add_cancel]
  · rw [hsum]
    linear_combination r * hedgeBankUnits_mul_exp (K := K) (r := r) (σ := σ) (T := T) (S := S) s ω
  · rw [hsum, mul_zero, zero_add]

/-- **The discounted call price moves with the discounted stock**: on `[0, T]`,
`d(e^{−rt} C(t, S_t)) = Δ_t d(e^{−rt} S_t)`, where `d(e^{−rt} S_t)` has the drift
`e^{−rt} (a_t − r S_t)` and the noise coefficients `e^{−rt} ηⱼ`. -/
theorem hasItoDifferential_discounted_bsCallPrice :
    HasItoDifferential hB T (fun t ω ↦ Real.exp (-r * t) * bsCallPrice K r σ (S t ω) (T - t))
      (fun s ω ↦ hedgeDelta K r σ T S s ω * (Real.exp (-r * s) * (a s ω - r * S s ω)))
      fun j s ω ↦ hedgeDelta K r σ T S s ω * (Real.exp (-r * s) * η j s ω) :=
  ((HasItoDifferential.exp_mul hB hBc T (-r)).mul hBc h0
    (hasItoDifferential_bsCallPrice hBc h0 hT hK hσ hSp hS hpos hvol)).congr
    (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp only [zero_mul, Finset.sum_const_zero]; ring)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring

end Hedge

end MathFinLib
