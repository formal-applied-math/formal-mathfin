/-
Copyright (c) 2026 axknxla, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.AffineMinorant
public import MathFinLib.Probability.Martingales.EquivMeasure
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Utility maximisation and no arbitrage in one period

One trading period, finitely many assets, any probability space. The discounted excess return is a
random vector `Y : Ω → F` in a finite-dimensional real inner product space; for `d` assets
`F = EuclideanSpace ℝ (Fin d)`. A portfolio is a vector `θ : F` of holdings in the risky assets. The
rest of the capital `w` is in the riskless asset, which is the numéraire and not a coordinate of
`Y`, and the discounted final wealth is `w + ⟪θ, Y⟫`. An investor with utility `u : ℝ → ℝ`
maximises `𝔼[u(w + ⟪θ, Y⟫)]`. A utility `v` of undiscounted wealth, with interest rate `r`, is the
case `u x = v ((1 + r) x)`.

* **Existence.** For `u` concave, strictly increasing and bounded above, an optimal portfolio exists
  if and only if there is no arbitrage (`exists_isOptimalPortfolio_iff_noArbitrage`). `Y` need not
  be integrable.
* **Redundant assets.** For a strictly concave `u` bounded above, the optimal portfolios, if there
  are any, are one coset of `gainsKernel P Y`, the space of portfolios whose gain is almost surely
  zero (`IsOptimalPortfolio.iff_sub_mem_gainsKernel`). The optimal wealth is unique, and the optimal
  portfolio is unique exactly when no asset is redundant (`existsUnique_isOptimalPortfolio_iff`).
* **Pricing.** If `u` is concave, strictly increasing and differentiable, and every portfolio near
  `θ` has finite expected utility, then `θ` is optimal if and only if the density `u'(w + ⟪θ, Y⟫)`,
  normalised, is that of an equivalent martingale measure
  (`isOptimalPortfolio_iff_isCentringMeasure`).

## Which portfolios are compared

A utility bounded above has an expectation in `[-∞, ∞)`, and `IsOptimalPortfolio` compares the
portfolios for which it is finite. The others have expected utility `-∞`, so nothing better is left
out: `isOptimalPortfolio_iff_lintegral` states the same optimality over all portfolios, as least
expected loss `𝔼[B - u(w + ⟪θ, Y⟫)] ∈ [0, ∞]` below an upper bound `B`. For a utility that is not
bounded above the definition also leaves out portfolios with expected utility `+∞`; the first-order
conditions below hold for it as it stands, the existence theorem is not stated for it.

## When marginal utility does not price the assets

At an optimal `θ`, for every portfolio `θ'` with finite expected utility,
`u'(w + ⟪θ, Y⟫) ⟪θ' - θ, Y⟫` is integrable with expectation at most zero, and this characterises
optimality (`isOptimalPortfolio_iff_integral_deriv_mul_inner_nonpos`). The expectation is zero,
which makes `u'` a pricing density, as soon as a small move from `θ` in every direction and in its
opposite keeps the expected utility finite. Two things can happen without that, both for the
exponential utility and a single asset without arbitrage
(`MathFinLibExamples/Applications/HeavyTailedClaims.lean`):

* `u'(w + ⟪θ, Y⟫)` is integrable, also against `Y`, but does not price `Y`: the portfolios on one
  side of the optimal one have expected utility `-∞`, and the inequality above is strict. So
  integrability against the prices alone does not make marginal utility a pricing density;
* `u'(w + ⟪θ, Y⟫) Y` is not integrable. By `IsOptimalPortfolio.integral_deriv_smul_eq_zero` there
  are then portfolios with infinite expected loss arbitrarily near `θ`.

An equivalent martingale measure exists in both cases by the fundamental theorem
(`Pricing/FTAP/FTAPOnePeriodVector.lean`); it is not this one. Theorem 6.6 of Spreij's notes assumes
that all portfolios have finite expected utility, which implies the condition used here.

## Main definitions

* `NoArbitrage`: a portfolio whose gain is almost surely nonnegative has almost surely gain zero.
* `IsCentringMeasure`: `Q ~ P`, `Y` is `Q`-integrable and `E_Q[Y] = 0`.
* `gainsKernel`: the subspace of portfolios with almost surely zero gain.
* `IsOptimalPortfolio`: `θ` has finite expected utility, the largest among such portfolios.

## Main results

* `exists_isOptimalPortfolio_iff_noArbitrage`: an optimal portfolio exists iff there is no
  arbitrage; `exists_isOptimalPortfolio` gives one without monotonicity of `u`.
* `existsUnique_isOptimalPortfolio_iff`: exactly one exists iff moreover no asset is redundant.
* `IsOptimalPortfolio.iff_sub_mem_gainsKernel`: the optimal portfolios are a coset of `gainsKernel`.
* `isOptimalPortfolio_iff_integral_deriv_mul_inner_nonpos`: optimality as a variational inequality.
* `isOptimalPortfolio_iff_isCentringMeasure`: optimality as a pricing measure.
* `isOptimalPortfolio_neg_exp_iff_isCentringMeasure_tilted`: for the utility `-e^{-γx}` the pricing
  measure is the exponential tilt of `P` by `-γ⟪θ, Y⟫`.
* `exists_isCentringMeasure_tilted_iff_noArbitrage`: if `Y` has all exponential moments, no
  arbitrage holds iff some exponential tilt of `P` by a portfolio gain is an equivalent martingale
  measure.

## References

* [P. J. C. Spreij, *Portfolio Theory*][Spreij2021], Theorems 6.5 and 6.6, Proposition 6.7
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  the book that the notes follow

## Tags

utility maximisation, optimal portfolio, no arbitrage, equivalent martingale measure, marginal
utility, exponential utility, Esscher transform, redundant assets, MSC 91B16, MSC 91G10, MSC 90C25,
JEL G11, JEL G13, JEL D81
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace MathFinLib.OnePeriodVector

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (Y : Ω → F)

/-! ### The market -/

/-- **No arbitrage** (finite-dim market, one period): no constant portfolio `θ ∈ F` turns
zero cost into a sure non-negative discounted gain `⟪θ, Y⟫` with a chance of profit —
any `θ` whose gain `⟪θ, Y⟫` is `≥ 0` a.e. already has `⟪θ, Y⟫ = 0` a.e. -/
def NoArbitrage : Prop :=
  ∀ θ : F, 0 ≤ᵐ[P] (fun ω ↦ inner ℝ θ (Y ω)) →
    (fun ω ↦ inner ℝ θ (Y ω)) =ᵐ[P] 0

/-- **Equivalent martingale measure** (one period, finite-dim): `Q ~ P`, `Y` is
`Q`-integrable, and `E_Q[Y] = 0 ∈ F`. The library's canonical one-period notion; see the
module docstring of `Pricing/FTAP/FTAPOnePeriodVector.lean` for the encodings proved equivalent to
it. -/
structure IsCentringMeasure (Q : Measure Ω) : Prop extends IsEquivProbMeasure P Q where
  int  : Integrable Y Q
  fair : ∫ ω, Y ω ∂Q = 0

/-- The **gains kernel** `N = {θ : ⟪θ,Y⟫ = 0 a.e.}`: the **redundant** portfolios, whose discounted
gain is a.e. zero. A linear subspace of `F`; the market is non-redundant iff `N = ⊥`. Two portfolios
have a.e. the same gain iff they differ by an element of `N`. -/
def gainsKernel : Submodule ℝ F where
  carrier := {θ | (fun ω ↦ inner ℝ θ (Y ω)) =ᵐ[P] 0}
  zero_mem' := by
    change (fun ω ↦ inner ℝ (0 : F) (Y ω)) =ᵐ[P] 0
    filter_upwards with ω; simp
  add_mem' := by
    intro a b ha hb
    change (fun ω ↦ inner ℝ (a + b) (Y ω)) =ᵐ[P] 0
    have ha' : (fun ω ↦ inner ℝ a (Y ω)) =ᵐ[P] 0 := ha
    have hb' : (fun ω ↦ inner ℝ b (Y ω)) =ᵐ[P] 0 := hb
    filter_upwards [ha', hb'] with ω ea eb
    simp only [Pi.zero_apply] at ea eb ⊢
    rw [inner_add_left, ea, eb, add_zero]
  smul_mem' := by
    intro c b hb
    change (fun ω ↦ inner ℝ (c • b) (Y ω)) =ᵐ[P] 0
    have hb' : (fun ω ↦ inner ℝ b (Y ω)) =ᵐ[P] 0 := hb
    filter_upwards [hb'] with ω eb
    simp only [Pi.zero_apply] at eb ⊢
    rw [real_inner_smul_left, eb, mul_zero]

@[simp] lemma mem_gainsKernel {θ : F} :
    θ ∈ gainsKernel P Y ↔ (fun ω ↦ inner ℝ θ (Y ω)) =ᵐ[P] 0 := Iff.rfl

variable {P Y}

/-- A strictly positive weight `z`, normalised, is the density of an equivalent martingale measure
if and only if `z` and `z • Y` are integrable and `𝔼[z • Y] = 0`. -/
lemma isCentringMeasure_withDensity_div_integral_iff [NeZero P] {z : Ω → ℝ} (hpos : ∀ ω, 0 < z ω) :
    IsCentringMeasure P Y (P.withDensity fun ω ↦ ENNReal.ofReal (z ω / ∫ x, z x ∂P)) ↔
      Integrable z P ∧ Integrable (fun ω ↦ z ω • Y ω) P ∧ ∫ ω, z ω • Y ω ∂P = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hz, hzY, h0⟩ ↦
    ⟨(isEquivProbMeasure_withDensity_div_integral_iff hpos).2 hz,
      (integrable_withDensity_div_integral_iff hpos hz).2 hzY, by
        rw [integral_withDensity_div_integral hpos, h0, smul_zero]⟩⟩
  have hz := (isEquivProbMeasure_withDensity_div_integral_iff hpos).1 h.toIsEquivProbMeasure
  have hne : (∫ ω, z ω ∂P)⁻¹ ≠ 0 := inv_ne_zero
    ((integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos ω).le) hz).2 (by
      rw [show Function.support z = univ from eq_univ_of_forall fun ω ↦ (hpos ω).ne']
      exact Measure.measure_univ_pos.2 (NeZero.ne P))).ne'
  exact ⟨hz, (integrable_withDensity_div_integral_iff hpos hz).1 h.int,
    (smul_eq_zero.1 ((integral_withDensity_div_integral hpos Y).symm.trans h.fair)).resolve_left
      hne⟩

/-! ### Optimal portfolios -/

variable (P Y) in
/-- **Optimal portfolio.** From the capital `w`, the portfolio `θ` has finite expected utility
`𝔼[u(w + ⟪θ, Y⟫)]`, and no portfolio with finite expected utility does better. For `u` bounded above
the portfolios left out of the comparison are those with expected utility `-∞`
(`isOptimalPortfolio_iff_lintegral`). For a utility that is not bounded above this is weaker than
optimality: portfolios with expected utility `+∞` are left out too, and a portfolio can satisfy the
definition in a market with arbitrage (linear utility, a nonnegative gain without a mean). -/
structure IsOptimalPortfolio (u : ℝ → ℝ) (w : ℝ) (θ : F) : Prop where
  integrable : Integrable (fun ω ↦ u (w + inner ℝ θ (Y ω))) P
  isMaxOn : IsMaxOn (fun θ' : F ↦ ∫ ω, u (w + inner ℝ θ' (Y ω)) ∂P)
    {θ' | Integrable (fun ω ↦ u (w + inner ℝ θ' (Y ω))) P} θ

variable {u : ℝ → ℝ} {w : ℝ} {θ θ' : F}

/-- Portfolios that differ by a redundant one have almost surely the same gain. -/
lemma inner_ae_eq_of_sub_mem_gainsKernel (h : θ' - θ ∈ gainsKernel P Y) :
    (fun ω ↦ inner ℝ θ' (Y ω)) =ᵐ[P] fun ω ↦ inner ℝ θ (Y ω) := by
  filter_upwards [(mem_gainsKernel P Y).1 h] with ω hω
  simpa only [inner_sub_left, Pi.zero_apply, sub_eq_zero] using hω

/-- **Optimality over all portfolios.** For a utility bounded above by `B` on a finite measure
space, `θ` is optimal if and only if it has the least expected loss `𝔼[B - u(w + ⟪θ, Y⟫)] ∈ [0, ∞]`
of all portfolios. An infinite loss is an expected utility of `-∞`. -/
lemma isOptimalPortfolio_iff_lintegral [IsFiniteMeasure P] {B : ℝ} (hB : ∀ x, u x ≤ B)
    (hm : ∀ θ : F, AEStronglyMeasurable (fun ω ↦ u (w + inner ℝ θ (Y ω))) P) :
    IsOptimalPortfolio P Y u w θ ↔
      ∀ θ' : F, ∫⁻ ω, ENNReal.ofReal (B - u (w + inner ℝ θ (Y ω))) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (B - u (w + inner ℝ θ' (Y ω))) ∂P := by
  have hnn (θ : F) (ω : Ω) : 0 ≤ B - u (w + inner ℝ θ (Y ω)) := sub_nonneg.2 (hB _)
  have hint (θ : F) : ∫⁻ ω, ENNReal.ofReal (B - u (w + inner ℝ θ (Y ω))) ∂P ≠ ⊤ ↔
      Integrable (fun ω ↦ u (w + inner ℝ θ (Y ω))) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable (aestronglyMeasurable_const.sub (hm θ))
      (ae_of_all _ (hnn θ))).trans
      ⟨fun h ↦ ((integrable_const B).sub h).congr (ae_of_all _ fun ω ↦ by simp),
      fun h ↦ (integrable_const B).sub h⟩
  have hval (θ : F) (h : Integrable (fun ω ↦ u (w + inner ℝ θ (Y ω))) P) :
      ∫⁻ ω, ENNReal.ofReal (B - u (w + inner ℝ θ (Y ω))) ∂P =
        ENNReal.ofReal (∫ _, B ∂P - ∫ ω, u (w + inner ℝ θ (Y ω)) ∂P) := by
    rw [← integral_sub (integrable_const B) h]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrable_const B).sub h)
      (ae_of_all _ (hnn θ))).symm
  refine ⟨fun h θ' ↦ ?_, fun h ↦ ?_⟩
  · by_cases h' : Integrable (fun ω ↦ u (w + inner ℝ θ' (Y ω))) P
    · rw [hval θ h.integrable, hval θ' h']
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h.isMaxOn h') _)
    · rw [not_ne_iff.1 (mt (hint θ').1 h')]
      exact le_top
  · have hθ : Integrable (fun ω ↦ u (w + inner ℝ θ (Y ω))) P :=
      (hint θ).1 (ne_top_of_le_ne_top ((hint 0).2 (by simp)) (h 0))
    refine ⟨hθ, fun θ' h' ↦ ?_⟩
    have h2 := h θ'
    rw [hval θ hθ, hval θ' h', ENNReal.ofReal_le_ofReal_iff (by
      rw [← integral_sub (integrable_const B) h']
      exact integral_nonneg (hnn θ'))] at h2
    exact (sub_le_sub_iff_left _).1 h2

/-! ### Existence

The expected loss is lower semicontinuous in the portfolio by Fatou's lemma. It is constant along
the redundant portfolios, so it is enough to minimise it over their orthogonal complement, where no
arbitrage makes the expected downside `𝔼[⟪θ, Y⟫⁻]` grow linearly in `‖θ‖`. A concave utility that
is not antitone falls at least linearly at `-∞`, so the loss grows linearly too. -/

section Existence

/-- **Fatou's lemma as lower semicontinuity.** The integral of a nonnegative function that is lower
semicontinuous in a parameter from a first-countable space is lower semicontinuous in it. -/
lemma _root_.MeasureTheory.lowerSemicontinuous_lintegral {X α : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {mα : MeasurableSpace α} {μ : Measure α} {f : X → α → ENNReal}
    (hm : ∀ x, AEMeasurable (f x) μ) (hf : ∀ a, LowerSemicontinuous fun x ↦ f x a) :
    LowerSemicontinuous fun x ↦ ∫⁻ a, f x a ∂μ :=
  lowerSemicontinuous_iff_le_liminf.2 fun x ↦
    (lintegral_mono fun a ↦ lowerSemicontinuous_iff_le_liminf.1 (hf a) x).trans
      (lintegral_liminf_le' hm)

/-- A concave function on the line that is not antitone and is bounded above by `B` lies below a
line of positive slope that starts at the height `B`. -/
lemma _root_.ConcaveOn.exists_le_add_mul_sub {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u)
    (hanti : ¬ Antitone u) {B : ℝ} (hB : ∀ x, u x ≤ B) :
    ∃ s > 0, ∃ a, ∀ x, u x ≤ B + s * (x - a) := by
  obtain ⟨a, b, hab, hlt⟩ : ∃ a b, a ≤ b ∧ u a < u b := by
    simpa only [Antitone, not_forall, not_le, exists_prop] using hanti
  have hab' : a < b := hab.lt_of_ne fun h ↦ (h ▸ hlt).ne rfl
  refine ⟨(u b - u a) / (b - a), div_pos (sub_pos.2 hlt) (sub_pos.2 hab'), a, fun x ↦ ?_⟩
  have hs : 0 < (u b - u a) / (b - a) := div_pos (sub_pos.2 hlt) (sub_pos.2 hab')
  rcases lt_or_ge x a with hx | hx
  · have h := hu.slope_anti_adjacent (mem_univ x) (mem_univ b) hx hab'
    rw [le_div_iff₀ (sub_pos.2 hx)] at h
    linarith [hB a]
  · exact (hB x).trans (le_add_of_nonneg_right (mul_nonneg hs.le (sub_nonneg.2 hx)))

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Without arbitrage, the expected downside grows linearly.** There is an `m > 0` with
`m ‖θ‖ ≤ 𝔼[⟪θ, Y⟫⁻]` for every portfolio `θ` orthogonal to the redundant ones. The downside is lower
semicontinuous, positively homogeneous and nonzero on the unit sphere of that complement, which is
compact. It may be infinite. -/
lemma exists_mul_norm_le_lintegral_neg_inner (hY : AEMeasurable Y P) (hNA : NoArbitrage P Y) :
    ∃ m : ENNReal, m ≠ 0 ∧ ∀ θ ∈ (gainsKernel P Y)ᗮ,
      m * ENNReal.ofReal ‖θ‖ ≤ ∫⁻ ω, ENNReal.ofReal (-inner ℝ θ (Y ω)) ∂P := by
  obtain ⟨h, hh⟩ : ∃ h : F → ENNReal, h = fun θ ↦ ∫⁻ ω, ENNReal.ofReal (-inner ℝ θ (Y ω)) ∂P :=
    ⟨_, rfl⟩
  have hm (θ : F) : AEMeasurable (fun ω ↦ ENNReal.ofReal (-inner ℝ θ (Y ω))) P :=
    (aemeasurable_const.inner hY).neg.ennreal_ofReal
  have hlsc : LowerSemicontinuous h := by
    rw [hh]
    exact lowerSemicontinuous_lintegral hm fun ω ↦ Continuous.lowerSemicontinuous
      (ENNReal.continuous_ofReal.comp (continuous_id.inner continuous_const).neg)
  have hpos (θ : F) (hθ : θ ∈ (gainsKernel P Y)ᗮ) (h0 : θ ≠ 0) : h θ ≠ 0 := by
    intro hzero
    rw [hh] at hzero
    have hnn : 0 ≤ᵐ[P] fun ω ↦ inner ℝ θ (Y ω) := by
      filter_upwards [(lintegral_eq_zero_iff' (hm θ)).1 hzero] with ω hω
      simpa using hω
    exact h0 (inner_self_eq_zero.1
      ((gainsKernel P Y).inner_right_of_mem_orthogonal ((mem_gainsKernel P Y).2 (hNA θ hnn)) hθ))
  have hhom (r : ℝ) (hr : 0 ≤ r) (θ : F) : h (r • θ) = ENNReal.ofReal r * h θ := by
    rw [hh]
    simp only [real_inner_smul_left, ← mul_neg, ENNReal.ofReal_mul hr]
    exact lintegral_const_mul'' _ (hm θ)
  have hK : IsCompact (((gainsKernel P Y)ᗮ : Set F) ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).inter_left (Submodule.isClosed_of_finiteDimensional _)
  have hunit (θ : F) (hθ : θ ∈ (gainsKernel P Y)ᗮ) (h0 : θ ≠ 0) :
      ‖θ‖⁻¹ • θ ∈ ((gainsKernel P Y)ᗮ : Set F) ∩ Metric.sphere 0 1 :=
    ⟨Submodule.smul_mem _ _ hθ, by simp [norm_smul, h0]⟩
  rcases (((gainsKernel P Y)ᗮ : Set F) ∩ Metric.sphere 0 1).eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_ne_zero, fun θ hθ ↦ ?_⟩
    have h0 : θ = 0 := by_contra fun h0 ↦ (hS ▸ hunit θ hθ h0 : _ ∈ (∅ : Set F))
    simp [h0]
  · obtain ⟨e, ⟨heN, heS⟩, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn hS hK
    have he0 : e ≠ 0 := fun h0 ↦ by simp [h0] at heS
    refine ⟨h e, hpos e heN he0, fun θ hθ ↦ ?_⟩
    rcases eq_or_ne θ 0 with rfl | h0
    · simp
    · calc h e * ENNReal.ofReal ‖θ‖ ≤ h (‖θ‖⁻¹ • θ) * ENNReal.ofReal ‖θ‖ :=
            mul_le_mul_left (hmin (hunit θ hθ h0)) _
        _ = h θ := by
            rw [mul_comm, ← hhom _ (norm_nonneg θ), smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
        _ = _ := by rw [hh]

/-- `exists_isOptimalPortfolio` for a utility that is not antitone: the case in which losses are
what bounds a portfolio. -/
lemma exists_isOptimalPortfolio_of_not_antitone [IsFiniteMeasure P] (hY : AEMeasurable Y P)
    (hu : ConcaveOn ℝ univ u) (hanti : ¬ Antitone u) (hbdd : BddAbove (range u))
    (hNA : NoArbitrage P Y) (w : ℝ) :
    ∃ θ ∈ (gainsKernel P Y)ᗮ, IsOptimalPortfolio P Y u w θ := by
  obtain ⟨B, hB'⟩ := hbdd
  have hB (x : ℝ) : u x ≤ B := hB' (mem_range_self x)
  have hcont : Continuous u := continuousOn_univ.1 (hu.continuousOn isOpen_univ)
  have hWm (θ : F) : AEMeasurable (fun ω ↦ w + inner ℝ θ (Y ω)) P :=
    aemeasurable_const.add (aemeasurable_const.inner hY)
  obtain ⟨L, hL⟩ : ∃ L : F → ENNReal,
      L = fun θ ↦ ∫⁻ ω, ENNReal.ofReal (B - u (w + inner ℝ θ (Y ω))) ∂P := ⟨_, rfl⟩
  have hlsc : LowerSemicontinuous L := by
    rw [hL]
    exact lowerSemicontinuous_lintegral
      (fun θ ↦ (aemeasurable_const.sub (hcont.measurable.comp_aemeasurable (hWm θ))).ennreal_ofReal)
      fun ω ↦ (ENNReal.continuous_ofReal.comp (by fun_prop :
        Continuous fun θ : F ↦ B - u (w + inner ℝ θ (Y ω)))).lowerSemicontinuous
  have hinv (θ θ' : F) (h : θ' - θ ∈ gainsKernel P Y) : L θ' = L θ := by
    rw [hL]
    refine lintegral_congr_ae ?_
    filter_upwards [inner_ae_eq_of_sub_mem_gainsKernel h] with ω hω
    rw [hω]
  have hL0 : L 0 ≠ ⊤ := by
    rw [hL]
    simp only [inner_zero_left, add_zero, lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)
  -- losses grow linearly in the size of a portfolio orthogonal to the redundant ones
  obtain ⟨s, hs, a, hsa⟩ := hu.exists_le_add_mul_sub hanti hB
  obtain ⟨m, hm, hcoer⟩ := exists_mul_norm_le_lintegral_neg_inner hY hNA
  obtain ⟨C, hC⟩ : ∃ C, C = ENNReal.ofReal (s * |a - w|) * P univ := ⟨_, rfl⟩
  have hCtop : C ≠ ⊤ := hC ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)
  have hlin (θ : F) (hθ : θ ∈ (gainsKernel P Y)ᗮ) :
      ENNReal.ofReal s * m * ENNReal.ofReal ‖θ‖ ≤ L θ + C := by
    calc ENNReal.ofReal s * m * ENNReal.ofReal ‖θ‖
        ≤ ENNReal.ofReal s * ∫⁻ ω, ENNReal.ofReal (-inner ℝ θ (Y ω)) ∂P := by
          rw [mul_assoc]; exact mul_le_mul_right (hcoer θ hθ) _
      _ = ∫⁻ ω, ENNReal.ofReal (s * -inner ℝ θ (Y ω)) ∂P := by
          simp only [ENNReal.ofReal_mul hs.le]
          exact (lintegral_const_mul'' _ (aemeasurable_const.inner hY).neg.ennreal_ofReal).symm
      _ ≤ ∫⁻ ω, (ENNReal.ofReal (B - u (w + inner ℝ θ (Y ω))) + ENNReal.ofReal (s * |a - w|)) ∂P :=
          lintegral_mono fun ω ↦ by
            rw [← ENNReal.ofReal_add (sub_nonneg.2 (hB _)) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hsa (w + inner ℝ θ (Y ω))
            have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (a - w)) hs.le
            linarith
      _ = L θ + C := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, hL, hC]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ θ ∈ (gainsKernel P Y)ᗮ, L θ ≤ L 0 → ‖θ‖ ≤ R := by
    refine ⟨((L 0 + C) / (ENNReal.ofReal s * m)).toReal, fun θ hθ hle ↦ ?_⟩
    have hsm : ENNReal.ofReal s * m ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 hs).ne' hm
    rw [← ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hL0, hCtop⟩) hsm)]
    refine (ENNReal.le_div_iff_mul_le (.inl hsm) (.inr (ENNReal.add_ne_top.2 ⟨hL0, hCtop⟩))).2 ?_
    rw [mul_comm]
    exact (hlin θ hθ).trans (add_le_add_left hle C)
  -- a minimiser over a large ball of the complement is a minimiser everywhere
  have hK : IsCompact (((gainsKernel P Y)ᗮ : Set F) ∩ Metric.closedBall 0 |R|) :=
    (isCompact_closedBall 0 _).inter_left (Submodule.isClosed_of_finiteDimensional _)
  have h0K : (0 : F) ∈ ((gainsKernel P Y)ᗮ : Set F) ∩ Metric.closedBall 0 |R| :=
    ⟨Submodule.zero_mem _, Metric.mem_closedBall_self (abs_nonneg R)⟩
  obtain ⟨θ₀, hθ₀, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn ⟨0, h0K⟩ hK
  refine ⟨θ₀, hθ₀.1, (isOptimalPortfolio_iff_lintegral hB fun θ ↦
    (hcont.measurable.comp_aemeasurable (hWm θ)).aestronglyMeasurable).2 fun θ ↦ ?_⟩
  suffices h : L θ₀ ≤ L θ by simpa only [hL] using h
  obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.1
    ((Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := gainsKernel P Y)).symm ▸
      Submodule.mem_top : θ ∈ gainsKernel P Y ⊔ (gainsKernel P Y)ᗮ)
  rw [hinv z (n + z) (by simpa using hn)]
  rcases le_total (L z) (L 0) with hle | hle
  · exact hmin ⟨hz, by simpa using (hR z hz hle).trans (le_abs_self R)⟩
  · exact (hmin h0K).trans hle

/-- **Without arbitrage there is an optimal portfolio**, and one orthogonal to the redundant
portfolios, for every concave function `u` bounded above, from any capital `w` and for any a.e.
measurable `Y`. Monotonicity is not needed: an antitone `u` is a non-antitone one after a change of
sign of `Y` and `w`, unless it is constant. -/
theorem exists_isOptimalPortfolio [IsFiniteMeasure P] (hY : AEMeasurable Y P)
    (hu : ConcaveOn ℝ univ u) (hbdd : BddAbove (range u)) (hNA : NoArbitrage P Y) (w : ℝ) :
    ∃ θ ∈ (gainsKernel P Y)ᗮ, IsOptimalPortfolio P Y u w θ := by
  by_cases hanti : Antitone u
  swap
  · exact exists_isOptimalPortfolio_of_not_antitone hY hu hanti hbdd hNA w
  by_cases hanti' : Antitone fun x ↦ u (-x)
  · have hconst (x : ℝ) : u x = u 0 := by
      rcases le_total 0 x with hx | hx
      · exact (hanti hx).antisymm (by simpa using hanti' (neg_le_neg hx))
      · exact le_antisymm (by simpa using hanti' (neg_nonneg.2 hx)) (hanti hx)
    refine ⟨0, Submodule.zero_mem _, ?_, fun θ' _ ↦ ?_⟩
    · simp only [hconst (w + _), integrable_const]
    · simp only [mem_ofPred_eq, hconst (w + _), le_refl]
  · have hker : gainsKernel P (-Y) = gainsKernel P Y := by
      ext θ
      simp only [mem_gainsKernel, Pi.neg_apply, inner_neg_right, EventuallyEq, Pi.zero_apply,
        neg_eq_zero]
    obtain ⟨θ, hθ, h⟩ := exists_isOptimalPortfolio_of_not_antitone (P := P) (Y := -Y)
      (u := fun x ↦ u (-x)) hY.neg (hu.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)) hanti'
      (hbdd.mono (range_comp_subset_range Neg.neg u)) (fun θ hθ ↦ by
        have := hNA (-θ) (by simpa only [Pi.neg_apply, inner_neg_right, inner_neg_left] using hθ)
        simpa only [Pi.neg_apply, inner_neg_right, inner_neg_left] using this) (-w)
    refine ⟨θ, hker ▸ hθ, ?_, ?_⟩
    · simpa only [Pi.neg_apply, inner_neg_right, neg_add, neg_neg] using h.integrable
    · simpa only [Pi.neg_apply, inner_neg_right, neg_add, neg_neg] using h.isMaxOn

end Existence

/-! ### An optimal portfolio excludes arbitrage and is unique up to redundancy -/

section Uniqueness

/-- A monotone, strictly concave function on the line is strictly increasing. -/
lemma _root_.StrictConcaveOn.strictMono_of_monotone {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ univ u)
    (hmono : Monotone u) : StrictMono u := by
  intro x y hxy
  refine (hmono hxy.le).lt_of_ne fun h ↦ ?_
  have hmid := hu.2 (mem_univ x) (mem_univ y) hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hle : u (1 / 2 * x + 1 / 2 * y) ≤ u y := hmono (by linarith)
  linarith

variable [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]

/-- **An optimal portfolio excludes arbitrage**, for a strictly increasing utility bounded above:
adding an arbitrage to `θ` would raise the expected utility. -/
theorem IsOptimalPortfolio.noArbitrage [IsFiniteMeasure P] (h : IsOptimalPortfolio P Y u w θ)
    (hY : AEMeasurable Y P) (hmono : StrictMono u) (hbdd : BddAbove (range u)) :
    NoArbitrage P Y := by
  intro η hη
  obtain ⟨B, hB⟩ := hbdd
  have hle : (fun ω ↦ u (w + inner ℝ θ (Y ω))) ≤ᵐ[P] fun ω ↦ u (w + inner ℝ (θ + η) (Y ω)) := by
    filter_upwards [hη] with ω hω
    rw [Pi.zero_apply] at hω
    exact hmono.monotone (by rw [inner_add_left]; linarith)
  have hint : Integrable (fun ω ↦ u (w + inner ℝ (θ + η) (Y ω))) P :=
    integrable_of_le_of_le (hmono.monotone.measurable.comp_aemeasurable
        (aemeasurable_const.add (aemeasurable_const.inner hY))).aestronglyMeasurable
      hle (ae_of_all _ fun ω ↦ hB (mem_range_self _)) h.integrable (integrable_const B)
  have heq := (integral_eq_iff_of_ae_le h.integrable hint hle).1
    ((integral_mono_ae h.integrable hint hle).antisymm (h.isMaxOn hint))
  filter_upwards [heq] with ω hω
  have := hmono.injective hω
  rw [inner_add_left] at this
  rw [Pi.zero_apply]
  linarith

/-- **The optimal portfolios are a coset of the redundant ones.** For a strictly concave utility
bounded above and an optimal `θ`, a portfolio `θ'` is optimal if and only if `⟪θ' - θ, Y⟫ = 0`
almost surely. So the optimal wealth is unique, with redundant assets or without. -/
theorem IsOptimalPortfolio.iff_sub_mem_gainsKernel [IsFiniteMeasure P]
    (h : IsOptimalPortfolio P Y u w θ) (hY : AEMeasurable Y P) (hu : StrictConcaveOn ℝ univ u)
    (hbdd : BddAbove (range u)) :
    IsOptimalPortfolio P Y u w θ' ↔ θ' - θ ∈ gainsKernel P Y := by
  refine ⟨fun h' ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hbdd
    have hcont : Continuous u := continuousOn_univ.1 (hu.concaveOn.continuousOn isOpen_univ)
    have hmid (ω : Ω) : w + inner ℝ ((1 / 2 : ℝ) • θ + (1 / 2 : ℝ) • θ') (Y ω) =
        (1 / 2 : ℝ) • (w + inner ℝ θ (Y ω)) + (1 / 2 : ℝ) • (w + inner ℝ θ' (Y ω)) := by
      simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
      ring
    have havg := (h.integrable.const_mul (1 / 2)).add (h'.integrable.const_mul (1 / 2))
    have hle : ∀ ω, 1 / 2 * u (w + inner ℝ θ (Y ω)) + 1 / 2 * u (w + inner ℝ θ' (Y ω)) ≤
        u (w + inner ℝ ((1 / 2 : ℝ) • θ + (1 / 2 : ℝ) • θ') (Y ω)) := fun ω ↦ by
      rw [hmid]
      exact hu.concaveOn.2 (mem_univ _) (mem_univ _) (by norm_num) (by norm_num) (by norm_num)
    have hint : Integrable
        (fun ω ↦ u (w + inner ℝ ((1 / 2 : ℝ) • θ + (1 / 2 : ℝ) • θ') (Y ω))) P :=
      integrable_of_le_of_le (hcont.measurable.comp_aemeasurable
          (aemeasurable_const.add (aemeasurable_const.inner hY))).aestronglyMeasurable
        (ae_of_all _ hle) (ae_of_all _ fun ω ↦ hB (mem_range_self _)) havg (integrable_const B)
    have hval : ∫ ω, u (w + inner ℝ ((1 / 2 : ℝ) • θ + (1 / 2 : ℝ) • θ') (Y ω)) ∂P ≤
        ∫ ω, (1 / 2 * u (w + inner ℝ θ (Y ω)) + 1 / 2 * u (w + inner ℝ θ' (Y ω))) ∂P := by
      rw [integral_add (h.integrable.const_mul _) (h'.integrable.const_mul _),
        integral_const_mul, integral_const_mul]
      have h1 := h.isMaxOn hint
      have h2 := h'.isMaxOn hint
      simp only [mem_ofPred_eq] at h1 h2
      linarith
    have heq := (integral_eq_iff_of_ae_le havg hint (ae_of_all _ hle)).1
      ((integral_mono havg hint hle).antisymm hval)
    rw [mem_gainsKernel]
    filter_upwards [heq] with ω hω
    by_contra hne
    have hlt := hu.2 (mem_univ (w + inner ℝ θ (Y ω))) (mem_univ (w + inner ℝ θ' (Y ω)))
      (fun h ↦ hne (by rw [inner_sub_left, Pi.zero_apply]; linarith))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [← hmid] at hlt
    exact hlt.ne hω
  · have hW : (fun ω ↦ u (w + inner ℝ θ' (Y ω))) =ᵐ[P] fun ω ↦ u (w + inner ℝ θ (Y ω)) := by
      filter_upwards [inner_ae_eq_of_sub_mem_gainsKernel hsub] with ω hω
      rw [hω]
    refine ⟨h.integrable.congr hW.symm, fun η hη ↦ ?_⟩
    exact (h.isMaxOn hη).trans_eq (integral_congr_ae hW).symm

end Uniqueness

/-! ### Marginal utility at the optimal wealth

The difference quotients of the expected utility from `θ` towards `θ'` are at most zero, and they
are bounded below by the full step to `θ'`, which is integrable. Fatou's lemma passes to the limit
without differentiating under the integral, and gives the integrability of the limit as well. -/

section FirstOrder

variable [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]

/-- **First-order condition towards a portfolio.** At an optimal `θ`, for a concave, monotone and
differentiable utility and any `θ'` with finite expected utility, `u'(w + ⟪θ, Y⟫) ⟪θ' - θ, Y⟫` is
integrable and its expectation is at most zero. -/
theorem IsOptimalPortfolio.integrable_deriv_mul_inner (h : IsOptimalPortfolio P Y u w θ)
    (hY : AEMeasurable Y P) (hu : ConcaveOn ℝ univ u) (hmono : Monotone u)
    (hd : Differentiable ℝ u) (h' : Integrable (fun ω ↦ u (w + inner ℝ θ' (Y ω))) P) :
    Integrable (fun ω ↦ deriv u (w + inner ℝ θ (Y ω)) * inner ℝ (θ' - θ) (Y ω)) P ∧
      ∫ ω, deriv u (w + inner ℝ θ (Y ω)) * inner ℝ (θ' - θ) (Y ω) ∂P ≤ 0 := by
  obtain ⟨X, hX⟩ : ∃ X : Ω → ℝ, ∀ ω, X ω = w + inner ℝ θ (Y ω) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, ∀ ω, Z ω = inner ℝ (θ' - θ) (Y ω) := ⟨_, fun _ ↦ rfl⟩
  have hXm : AEMeasurable X P := by
    rw [funext hX]; exact aemeasurable_const.add (aemeasurable_const.inner hY)
  have hZm : AEMeasurable Z P := by rw [funext hZ]; exact aemeasurable_const.inner hY
  have hline (t : ℝ) (ω : Ω) : w + inner ℝ (θ + t • (θ' - θ)) (Y ω) = X ω + t * Z ω := by
    rw [hX, hZ, inner_add_left, real_inner_smul_left, add_assoc]
  have hXZ (ω : Ω) : w + inner ℝ θ' (Y ω) = X ω + Z ω := by
    rw [hX, hZ, inner_sub_left]; ring
  have h0 : Integrable (fun ω ↦ u (X ω)) P := by simpa only [hX] using h.integrable
  have h1 : Integrable (fun ω ↦ u (X ω + Z ω)) P := by simpa only [hXZ] using h'
  simp only [← hX, ← hZ]
  have hlow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ω : Ω) :
      (1 - t) * u (X ω) + t * u (X ω + Z ω) ≤ u (X ω + t * Z ω) := by
    have := hu.2 (mem_univ (X ω)) (mem_univ (X ω + Z ω)) (sub_nonneg.2 ht1) ht0 (by ring)
    simp only [smul_eq_mul] at this
    exact this.trans_eq (by ring_nf)
  have hup {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ω : Ω) :
      u (X ω + t * Z ω) ≤ |u (X ω)| + |u (X ω + Z ω)| := by
    rcases le_total 0 (Z ω) with hz | hz
    · exact (hmono (by nlinarith)).trans ((le_abs_self _).trans
        (le_add_of_nonneg_left (abs_nonneg _)))
    · exact (hmono (by nlinarith [mul_nonneg ht0 (neg_nonneg.2 hz)])).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
  have hint {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Integrable (fun ω ↦ u (X ω + t * Z ω)) P :=
    integrable_of_le_of_le (hmono.measurable.comp_aemeasurable
        (hXm.add (hZm.const_mul t))).aestronglyMeasurable
      (ae_of_all _ (hlow ht0 ht1)) (ae_of_all _ (hup ht0 ht1))
      ((h0.const_mul _).add (h1.const_mul _)) (h0.abs.add h1.abs)
  -- the difference quotients along `θ + t (θ' - θ)`, `t = 1 / (n + 1)`
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ht0 (n : ℕ) : 0 < t n := by rw [ht]; positivity
  have ht1 (n : ℕ) : t n ≤ 1 := by
    rw [ht]; exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have htlim : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ht ▸ tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n ↦ (ht0 n).ne'⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Ω → ℝ, ∀ n ω, D n ω = (t n)⁻¹ * (u (X ω + t n * Z ω) - u (X ω)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hDint (n : ℕ) : Integrable (D n) P := by
    rw [funext (hD n)]
    exact ((hint (ht0 n).le (ht1 n)).sub h0).const_mul _
  have hDle (n : ℕ) : ∫ ω, D n ω ∂P ≤ 0 := by
    simp only [hD]
    rw [integral_const_mul, integral_sub (hint (ht0 n).le (ht1 n)) h0]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (ht0 n).le) (sub_nonpos.2 ?_)
    have := h.isMaxOn (show θ + t n • (θ' - θ) ∈ _ by
      simpa only [mem_ofPred_eq, hline] using hint (ht0 n).le (ht1 n))
    simpa only [mem_ofPred_eq, hline, ← hX] using this
  have hDge (n : ℕ) (ω : Ω) : u (X ω + Z ω) - u (X ω) ≤ D n ω := by
    rw [hD, le_inv_mul_iff₀ (ht0 n)]
    linarith [hlow (ht0 n).le (ht1 n) ω]
  have hDlim (ω : Ω) : Tendsto (fun n ↦ D n ω) atTop (𝓝 (deriv u (X ω) * Z ω)) := by
    have hder : HasDerivAt (fun s : ℝ ↦ u (X ω + s * Z ω)) (deriv u (X ω) * Z ω) 0 := by
      have hin : HasDerivAt (fun s : ℝ ↦ X ω + s * Z ω) (Z ω) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (Z ω)).const_add (X ω)
      exact ((hd (X ω)).hasDerivAt).comp_of_eq (x := 0) hin (by simp)
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hder).comp htlim
    simpa only [Function.comp_def, zero_add, zero_mul, add_zero, smul_eq_mul, ← hD] using this
  -- Fatou's lemma for the quotients minus the first of them
  have hG : Integrable (fun ω ↦ u (X ω + Z ω) - u (X ω)) P := h1.sub h0
  have hGm : AEStronglyMeasurable (fun ω ↦ deriv u (X ω) * Z ω) P :=
    (((measurable_deriv u).comp_aemeasurable hXm).mul hZm).aestronglyMeasurable
  have hGnn (ω : Ω) : 0 ≤ deriv u (X ω) * Z ω - (u (X ω + Z ω) - u (X ω)) :=
    sub_nonneg.2 (ge_of_tendsto' (hDlim ω) fun n ↦ hDge n ω)
  have hfatou : ∫⁻ ω, ENNReal.ofReal (deriv u (X ω) * Z ω - (u (X ω + Z ω) - u (X ω))) ∂P ≤
      ENNReal.ofReal (-∫ ω, (u (X ω + Z ω) - u (X ω)) ∂P) := by
    calc _ = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (D n ω - (u (X ω + Z ω) - u (X ω)))) atTop ∂P :=
          lintegral_congr fun ω ↦ (ENNReal.tendsto_ofReal
            ((hDlim ω).sub_const _)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (D n ω - (u (X ω + Z ω) - u (X ω))) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦
            ((hDint n).sub hG).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (-∫ ω, (u (X ω + Z ω) - u (X ω)) ∂P)) atTop := by
          refine liminf_le_liminf (.of_forall fun n ↦ ?_)
          refine (ofReal_integral_eq_lintegral_ofReal ((hDint n).sub hG)
            (ae_of_all _ fun ω ↦ sub_nonneg.2 (hDge n ω))).symm.trans_le
              (ENNReal.ofReal_le_ofReal ?_)
          rw [integral_sub' (hDint n) hG]
          linarith [hDle n]
      _ = _ := liminf_const _
  have hgap : Integrable (fun ω ↦ deriv u (X ω) * Z ω - (u (X ω + Z ω) - u (X ω))) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hGm.sub hG.aestronglyMeasurable)
      (ae_of_all _ hGnn)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  have hI : Integrable (fun ω ↦ deriv u (X ω) * Z ω) P :=
    (hgap.add hG).congr (ae_of_all _ fun ω ↦ by simp)
  refine ⟨hI, ?_⟩
  have hGle : ∫ ω, (u (X ω + Z ω) - u (X ω)) ∂P ≤ 0 := by
    rw [integral_sub h1 h0]
    have := h.isMaxOn h'
    simp only [mem_ofPred_eq, hXZ, ← hX] at this
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hgap (ae_of_all _ hGnn),
    ENNReal.ofReal_le_ofReal_iff (neg_nonneg.2 hGle), integral_sub hI hG] at hfatou
  linarith

/-- **Optimality as a variational inequality.** For a concave, monotone and differentiable utility,
`θ` is optimal if and only if it has finite expected utility and, for every portfolio `θ'` with
finite expected utility, `u'(w + ⟪θ, Y⟫) ⟪θ' - θ, Y⟫` is integrable with expectation at most zero.
This holds whether or not marginal utility is integrable against `Y`. -/
theorem isOptimalPortfolio_iff_integral_deriv_mul_inner_nonpos (hY : AEMeasurable Y P)
    (hu : ConcaveOn ℝ univ u) (hmono : Monotone u) (hd : Differentiable ℝ u) :
    IsOptimalPortfolio P Y u w θ ↔ Integrable (fun ω ↦ u (w + inner ℝ θ (Y ω))) P ∧
      ∀ θ' : F, Integrable (fun ω ↦ u (w + inner ℝ θ' (Y ω))) P →
        Integrable (fun ω ↦ deriv u (w + inner ℝ θ (Y ω)) * inner ℝ (θ' - θ) (Y ω)) P ∧
          ∫ ω, deriv u (w + inner ℝ θ (Y ω)) * inner ℝ (θ' - θ) (Y ω) ∂P ≤ 0 := by
  refine ⟨fun h ↦ ⟨h.integrable, fun θ' h' ↦ h.integrable_deriv_mul_inner hY hu hmono hd h'⟩,
    fun ⟨hθ, h⟩ ↦ ⟨hθ, fun θ' h' ↦ ?_⟩⟩
  obtain ⟨hI, hle⟩ := h θ' h'
  calc ∫ ω, u (w + inner ℝ θ' (Y ω)) ∂P
      ≤ ∫ ω, (u (w + inner ℝ θ (Y ω)) +
          deriv u (w + inner ℝ θ (Y ω)) * inner ℝ (θ' - θ) (Y ω)) ∂P :=
        integral_mono h' (hθ.add hI) fun ω ↦ by
          have := hu.le_add_deriv_mul_sub (mem_univ (w + inner ℝ θ (Y ω)))
            (mem_univ (w + inner ℝ θ' (Y ω))) (hd _)
          rwa [show w + inner ℝ θ' (Y ω) - (w + inner ℝ θ (Y ω)) = inner ℝ (θ' - θ) (Y ω) by
            rw [inner_sub_left]; ring] at this
    _ ≤ ∫ ω, u (w + inner ℝ θ (Y ω)) ∂P := by
        rw [integral_add hθ hI]
        linarith

/-- If marginal utility at the wealth `w + ⟪θ, Y⟫` is integrable against `Y`, it is integrable:
where the wealth is above `w - 1` it is at most `u'(w - 1)`, and below `w - 1` the norm of `Y` is
bounded away from zero. -/
lemma integrable_deriv_of_integrable_deriv_smul [IsFiniteMeasure P] (hY : AEMeasurable Y P)
    (hu : ConcaveOn ℝ univ u) (hmono : Monotone u) (hd : Differentiable ℝ u)
    (h : Integrable (fun ω ↦ deriv u (w + inner ℝ θ (Y ω)) • Y ω) P) :
    Integrable (fun ω ↦ deriv u (w + inner ℝ θ (Y ω))) P := by
  refine Integrable.mono' ((integrable_const (deriv u (w - 1))).add (h.norm.const_mul ‖θ‖))
    ((measurable_deriv u).comp_aemeasurable
      (aemeasurable_const.add (aemeasurable_const.inner hY))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hnn (x : ℝ) : 0 ≤ deriv u x := hmono.deriv_nonneg
  rw [Real.norm_of_nonneg (hnn _), Pi.add_apply, norm_smul, Real.norm_of_nonneg (hnn _)]
  rcases le_total (w - 1) (w + inner ℝ θ (Y ω)) with hle | hle
  · have := hu.antitoneOn_deriv (fun x _ ↦ hd x) (mem_univ (w - 1)) (mem_univ _) hle
    have h2 := hnn (w + inner ℝ θ (Y ω))
    have : 0 ≤ ‖θ‖ * (deriv u (w + inner ℝ θ (Y ω)) * ‖Y ω‖) := by positivity
    linarith
  · have h1 : 1 ≤ ‖θ‖ * ‖Y ω‖ := by
      linarith [(neg_le_abs (inner ℝ θ (Y ω))).trans (abs_real_inner_le_norm θ (Y ω))]
    have := mul_le_mul_of_nonneg_left h1 (hnn (w + inner ℝ θ (Y ω)))
    linarith [hnn (w - 1), this, mul_left_comm ‖θ‖ (deriv u (w + inner ℝ θ (Y ω))) ‖Y ω‖]

/-- **First-order condition.** If `θ` is optimal and every portfolio near `θ` has finite expected
utility, then `𝔼[u'(w + ⟪θ, Y⟫) Y] = 0` and the integrand is integrable, for a concave, monotone and
differentiable utility. The integrability is a conclusion. If it fails at an optimal `θ`, there are
portfolios arbitrarily near `θ` whose utility is not integrable. -/
theorem IsOptimalPortfolio.integral_deriv_smul_eq_zero [FiniteDimensional ℝ F]
    (h : IsOptimalPortfolio P Y u w θ) (hY : AEMeasurable Y P) (hu : ConcaveOn ℝ univ u)
    (hmono : Monotone u) (hd : Differentiable ℝ u)
    (hfin : ∀ᶠ θ' in 𝓝 θ, Integrable (fun ω ↦ u (w + inner ℝ θ' (Y ω))) P) :
    Integrable (fun ω ↦ deriv u (w + inner ℝ θ (Y ω)) • Y ω) P ∧
      ∫ ω, deriv u (w + inner ℝ θ (Y ω)) • Y ω ∂P = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : Ω → ℝ, z = fun ω ↦ deriv u (w + inner ℝ θ (Y ω)) := ⟨_, rfl⟩
  -- both `θ + t • η` and `θ - t • η` have finite expected utility for a small `t > 0`
  have hdir (η : F) : Integrable (fun ω ↦ z ω * inner ℝ η (Y ω)) P ∧
      ∫ ω, z ω * inner ℝ η (Y ω) ∂P = 0 := by
    have hlim (η : F) : Tendsto (fun t : ℝ ↦ θ + t • η) (𝓝 0) (𝓝 θ) := by
      simpa using ((continuous_id.smul continuous_const).const_add θ).tendsto (0 : ℝ)
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (((((hlim η).eventually hfin).and
      ((hlim (-η)).eventually hfin)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have ht : 0 < t := ht
    have key (η : F) (hη : Integrable (fun ω ↦ u (w + inner ℝ (θ + t • η) (Y ω))) P) :
        Integrable (fun ω ↦ z ω * inner ℝ η (Y ω)) P ∧ ∫ ω, z ω * inner ℝ η (Y ω) ∂P ≤ 0 := by
      obtain ⟨hI, hle⟩ := h.integrable_deriv_mul_inner hY hu hmono hd hη
      have heq : (fun ω ↦ deriv u (w + inner ℝ θ (Y ω)) * inner ℝ (θ + t • η - θ) (Y ω)) =
          fun ω ↦ t * (z ω * inner ℝ η (Y ω)) := by
        funext ω
        rw [hz, add_sub_cancel_left, real_inner_smul_left]
        ring
      rw [heq] at hI hle
      rw [integral_const_mul] at hle
      exact ⟨(integrable_const_mul_iff ht.ne'.isUnit _).1 hI,
        nonpos_of_mul_nonpos_right hle ht⟩
    obtain ⟨hI, hle⟩ := key η h1
    have hge := (key (-η) h2).2
    simp only [inner_neg_left, mul_neg, integral_neg] at hge
    exact ⟨hI, le_antisymm hle (by linarith)⟩
  have hI : Integrable (fun ω ↦ z ω • Y ω) P := by
    have : (fun ω ↦ z ω • Y ω) = fun ω ↦ ∑ i, (z ω * inner ℝ (stdOrthonormalBasis ℝ F i) (Y ω)) •
        stdOrthonormalBasis ℝ F i := by
      funext ω
      conv_lhs => rw [← (stdOrthonormalBasis ℝ F).sum_repr' (Y ω), Finset.smul_sum]
      simp only [smul_smul]
    rw [this]
    exact integrable_finsetSum _ fun i _ ↦ (hdir _).1.smul_const _
  subst hz
  refine ⟨hI, ext_inner_left ℝ fun η ↦ ?_⟩
  rw [inner_zero_right, ← integral_inner hI η]
  simp only [real_inner_smul_right]
  exact (hdir η).2

/-- A concave, strictly increasing and differentiable function on the line has a positive
derivative. -/
lemma _root_.ConcaveOn.deriv_pos_of_strictMono {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u)
    (hmono : StrictMono u) (hd : Differentiable ℝ u) (x : ℝ) : 0 < deriv u x := by
  have h := hu.le_add_deriv_mul_sub (mem_univ x) (mem_univ (x + 1)) (hd x)
  have := hmono (lt_add_one x)
  linarith [add_sub_cancel_left x 1 ▸ h]

/-- **Marginal utility that prices the assets certifies the optimum.** If `θ` has finite expected
utility and `u'(w + ⟪θ, Y⟫)`, normalised, is the density of an equivalent martingale measure, then
`θ` is optimal, for a concave, strictly increasing and differentiable utility. No other portfolio
need have finite expected utility. -/
theorem isOptimalPortfolio_of_isCentringMeasure [CompleteSpace F] [NeZero P]
    (hY : AEMeasurable Y P) (hu : ConcaveOn ℝ univ u) (hmono : StrictMono u)
    (hd : Differentiable ℝ u) (hθ : Integrable (fun ω ↦ u (w + inner ℝ θ (Y ω))) P)
    (hQ : IsCentringMeasure P Y (P.withDensity fun ω ↦ ENNReal.ofReal
      (deriv u (w + inner ℝ θ (Y ω)) / ∫ x, deriv u (w + inner ℝ θ (Y x)) ∂P))) :
    IsOptimalPortfolio P Y u w θ := by
  obtain ⟨-, hI, h0⟩ := (isCentringMeasure_withDensity_div_integral_iff
    fun ω ↦ hu.deriv_pos_of_strictMono hmono hd _).1 hQ
  refine (isOptimalPortfolio_iff_integral_deriv_mul_inner_nonpos hY hu hmono.monotone hd).2
    ⟨hθ, fun θ' _ ↦ ?_⟩
  have := integral_inner (𝕜 := ℝ) hI (θ' - θ)
  rw [h0, inner_zero_right] at this
  simp only [real_inner_smul_right] at this
  exact ⟨by simpa only [real_inner_smul_right] using hI.const_inner (𝕜 := ℝ) (θ' - θ), this.le⟩

/-- **Marginal utility at the optimal wealth is a pricing density.** Let `u` be concave, strictly
increasing and differentiable, and let every portfolio near `θ` have finite expected utility. Then
`θ` is optimal if and only if

  `dQ/dP = u'(w + ⟪θ, Y⟫) / 𝔼[u'(w + ⟪θ, Y⟫)]`

defines an equivalent martingale measure `Q`. The utility need not be bounded above: under the
hypothesis no portfolio has expected utility `+∞`, so optimality has its usual meaning. Finite
expected utility near `θ` is used only from left to right, where it cannot be replaced by
integrability of `u'(w + ⟪θ, Y⟫) Y` (see the module docstring). -/
theorem isOptimalPortfolio_iff_isCentringMeasure [FiniteDimensional ℝ F] [IsFiniteMeasure P]
    [NeZero P] (hY : AEMeasurable Y P) (hu : ConcaveOn ℝ univ u) (hmono : StrictMono u)
    (hd : Differentiable ℝ u)
    (hfin : ∀ᶠ θ' in 𝓝 θ, Integrable (fun ω ↦ u (w + inner ℝ θ' (Y ω))) P) :
    IsOptimalPortfolio P Y u w θ ↔
      IsCentringMeasure P Y (P.withDensity fun ω ↦ ENNReal.ofReal
        (deriv u (w + inner ℝ θ (Y ω)) / ∫ x, deriv u (w + inner ℝ θ (Y x)) ∂P)) := by
  refine ⟨fun h ↦ ?_, isOptimalPortfolio_of_isCentringMeasure hY hu hmono hd hfin.self_of_nhds⟩
  obtain ⟨hI, h0⟩ := h.integral_deriv_smul_eq_zero hY hu hmono.monotone hd hfin
  exact (isCentringMeasure_withDensity_div_integral_iff
    fun ω ↦ hu.deriv_pos_of_strictMono hmono hd _).2
      ⟨integrable_deriv_of_integrable_deriv_smul hY hu hmono.monotone hd hI, hI, h0⟩

end FirstOrder

/-! ### Optimal portfolios and arbitrage -/

section Main

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsFiniteMeasure P]

/-- **An optimal portfolio exists if and only if there is no arbitrage**, for a concave, strictly
increasing utility bounded above, from any capital `w`. Assets may be redundant and `Y` need not be
integrable. -/
theorem exists_isOptimalPortfolio_iff_noArbitrage (hY : AEMeasurable Y P)
    (hu : ConcaveOn ℝ univ u) (hmono : StrictMono u) (hbdd : BddAbove (range u)) (w : ℝ) :
    (∃ θ, IsOptimalPortfolio P Y u w θ) ↔ NoArbitrage P Y :=
  ⟨fun ⟨_, h⟩ ↦ h.noArbitrage hY hmono hbdd, fun hNA ↦
    (exists_isOptimalPortfolio hY hu hbdd hNA w).imp fun _ h ↦ h.2⟩

/-- **There is exactly one optimal portfolio if and only if there is no arbitrage and no asset is
redundant**, for a strictly concave, monotone utility bounded above. -/
theorem existsUnique_isOptimalPortfolio_iff (hY : AEMeasurable Y P)
    (hu : StrictConcaveOn ℝ univ u) (hmono : Monotone u) (hbdd : BddAbove (range u)) (w : ℝ) :
    (∃! θ, IsOptimalPortfolio P Y u w θ) ↔ NoArbitrage P Y ∧ gainsKernel P Y = ⊥ := by
  rw [← exists_isOptimalPortfolio_iff_noArbitrage hY hu.concaveOn (hu.strictMono_of_monotone hmono)
    hbdd w]
  refine ⟨fun ⟨θ, h, huniq⟩ ↦ ⟨⟨θ, h⟩, (Submodule.eq_bot_iff _).2 fun n hn ↦ ?_⟩,
    fun ⟨⟨θ, h⟩, hbot⟩ ↦ ⟨θ, h, fun θ' h' ↦ ?_⟩⟩
  · simpa using huniq (θ + n) ((h.iff_sub_mem_gainsKernel hY hu hbdd).2 (by simpa using hn))
  · simpa [hbot, sub_eq_zero] using (h.iff_sub_mem_gainsKernel hY hu hbdd).1 h'

end Main

/-! ### Exponential utility -/

section Exponential

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [IsFiniteMeasure P] {γ : ℝ}

/-- The exponential utility `x ↦ -e^{-γx}` with risk aversion `γ > 0` is strictly concave. -/
lemma strictConcaveOn_neg_exp_neg_mul (hγ : 0 < γ) :
    StrictConcaveOn ℝ univ fun x ↦ -Real.exp (-(γ * x)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have := strictConvexOn_exp.2 (mem_univ (-(γ * x))) (mem_univ (-(γ * y)))
    (fun h ↦ hxy (mul_left_cancel₀ hγ.ne' (neg_injective h))) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  rw [show -(γ * (a * x + b * y)) = a * -(γ * x) + b * -(γ * y) by ring]
  linarith

/-- The exponential utility with risk aversion `γ > 0` is strictly increasing. -/
lemma strictMono_neg_exp_neg_mul (hγ : 0 < γ) : StrictMono fun x ↦ -Real.exp (-(γ * x)) :=
  fun _ _ h ↦ neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left h hγ)))

/-- The marginal utility of `x ↦ -e^{-γx}` is `γ e^{-γx}`. -/
lemma hasDerivAt_neg_exp_neg_mul (γ x : ℝ) :
    HasDerivAt (fun x ↦ -Real.exp (-(γ * x))) (γ * Real.exp (-(γ * x))) x := by
  have h : HasDerivAt (fun x ↦ -(γ * x)) (-γ) x := by
    simpa using ((hasDerivAt_id' x).const_mul γ).fun_neg
  exact h.exp.fun_neg.congr_deriv (by ring)

/-- The exponential utility is bounded above, by `0`. -/
lemma bddAbove_range_neg_exp_neg_mul (γ : ℝ) :
    BddAbove (range fun x ↦ -Real.exp (-(γ * x))) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact neg_nonpos.2 (Real.exp_pos _).le⟩

/-- **Exponential utility prices by an exponential tilt.** For the utility `-e^{-γx}`, `γ > 0`, and
a portfolio `θ` near which `e^{-γ⟪θ', Y⟫}` is integrable, `θ` is optimal if and only if the tilt of
`P` by `-γ⟪θ, Y⟫` is an equivalent martingale measure. The capital `w` plays no part. -/
theorem isOptimalPortfolio_neg_exp_iff_isCentringMeasure_tilted [NeZero P]
    (hY : AEMeasurable Y P) (hγ : 0 < γ)
    (hfin : ∀ᶠ θ' in 𝓝 θ, Integrable (fun ω ↦ Real.exp (-(γ * inner ℝ θ' (Y ω)))) P) :
    IsOptimalPortfolio P Y (fun x ↦ -Real.exp (-(γ * x))) w θ ↔
      IsCentringMeasure P Y (P.tilted fun ω ↦ -(γ * inner ℝ θ (Y ω))) := by
  have hsplit (x : ℝ) : Real.exp (-(γ * (w + x))) = Real.exp (-(γ * w)) * Real.exp (-(γ * x)) := by
    rw [← Real.exp_add]; ring_nf
  have hderiv : deriv (fun x ↦ -Real.exp (-(γ * x))) = fun x ↦ γ * Real.exp (-(γ * x)) :=
    funext fun x ↦ (hasDerivAt_neg_exp_neg_mul γ x).deriv
  rw [isOptimalPortfolio_iff_isCentringMeasure hY (strictConcaveOn_neg_exp_neg_mul hγ).concaveOn
    (strictMono_neg_exp_neg_mul hγ) (fun x ↦ (hasDerivAt_neg_exp_neg_mul γ x).differentiableAt)
    (hfin.mono fun θ' h ↦ by
      simpa only [hsplit, ← neg_mul (Real.exp _)] using h.const_mul (-Real.exp (-(γ * w)))),
    Measure.tilted]
  simp only [hderiv, hsplit, ← mul_assoc, integral_const_mul]
  simp only [mul_div_mul_left _ _ (mul_pos hγ (Real.exp_pos (-(γ * w)))).ne']

/-- **The Esscher measure exists if and only if there is no arbitrage**, when `Y` has all
exponential moments: some exponential tilt of `P` by `⟪θ, Y⟫`, for a vector `θ`, is an equivalent
martingale measure. The vector is `-1` times an optimal portfolio of the utility `-e^{-x}`. -/
theorem exists_isCentringMeasure_tilted_iff_noArbitrage [NeZero P] (hY : AEMeasurable Y P)
    (hexp : ∀ θ : F, Integrable (fun ω ↦ Real.exp (inner ℝ θ (Y ω))) P) :
    (∃ θ : F, IsCentringMeasure P Y (P.tilted fun ω ↦ inner ℝ θ (Y ω))) ↔ NoArbitrage P Y := by
  have hiff (θ : F) : IsOptimalPortfolio P Y (fun x ↦ -Real.exp (-(1 * x))) 0 θ ↔
      IsCentringMeasure P Y (P.tilted fun ω ↦ inner ℝ (-θ) (Y ω)) := by
    rw [isOptimalPortfolio_neg_exp_iff_isCentringMeasure_tilted hY one_pos
      (.of_forall fun θ' ↦ by simpa only [one_mul, inner_neg_left] using hexp (-θ'))]
    simp only [one_mul, inner_neg_left]
  rw [← exists_isOptimalPortfolio_iff_noArbitrage hY
    (strictConcaveOn_neg_exp_neg_mul one_pos).concaveOn (strictMono_neg_exp_neg_mul one_pos)
    (bddAbove_range_neg_exp_neg_mul 1) 0]
  exact ⟨fun ⟨θ, h⟩ ↦ ⟨-θ, (hiff _).2 (by rwa [neg_neg])⟩, fun ⟨θ, h⟩ ↦ ⟨-θ, (hiff θ).1 h⟩⟩

end Exponential

end MathFinLib.OnePeriodVector
