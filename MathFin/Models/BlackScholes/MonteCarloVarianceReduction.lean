/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Models.BlackScholes.Market
public import MathFin.Models.BlackScholes.MonteCarloPricer
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.StrongLaw

/-!
# Monte Carlo variance reduction: control variates and antithetic payoffs

The two classical variance-reduction schemes, stated and proved against the same
standard-normal ensemble machinery as `MathFin/Models/BlackScholes/MonteCarloPricer.lean`.
The control variate exploits a payoff whose mean is known: a scaled centered draw of
the control is subtracted from the sampled payoff. The antithetic payoff exploits the
reflection symmetry of the standard normal: it averages the payoff against its
reflection in the draw.

* **Control variates.** The adjusted payoff
  `cvAdjustedPayoff β θ f h z = f z − β·h z + β·θ`, with `θ` the known mean of the control
  `h`, has the same mean as `f`. Its sample mean over a pairwise-independent
  standard-normal ensemble converges almost surely to `𝔼[f ∘ Z 0]`
  (`cv_consistency`, `cv_consistency_iid`); the Black–Scholes put sampled with the
  discounted terminal as control therefore converges to `bsP` itself
  (`bs_cv_consistency`). The per-draw variance of the adjusted payoff, a statement
  about a single draw with no independence hypothesis, is the quadratic
  `Var[f∘Z] − 2β·cov[f∘Z, h∘Z] + β²·Var[h∘Z]` (`cv_variance`), minimized at the
  regression coefficient `β* = cov[f∘Z, h∘Z]/Var[h∘Z]` (`cv_variance_minimal`),
  where it is `Var[f∘Z]·(1 − ρ²)` with `ρ² = cov[f∘Z, h∘Z]²/(Var[f∘Z]·Var[h∘Z])`
  (`cv_variance_min`, `cv_variance_optimal_one_minus_rho_sq`).
* **Antithetic payoffs.** The per-draw average
  `antitheticPayoff h z = (h z + h (−z))/2` uses one draw for both halves of a pair, so
  the two halves are dependent; consistency survives because the pair averages over
  distinct draws are pairwise independent (`antithetic_consistency`, with mean
  `𝔼[h ∘ Z 0]` by the symmetry of the standard normal, `antithetic_mean_eq`). Its
  variance is `Var[h∘Z]/2 + cov[h∘Z, h∘(−Z)]/2` (`antithetic_variance`), and the
  covariance is nonpositive whenever `h` is monotone (`covariance_monotone_nonpos`,
  proved on a single draw by symmetrizing against an independent copy manufactured
  on the product of the space with itself), so a monotone payoff's antithetic
  variance is at most half the crude one (`antithetic_variance_le`): at equal
  function-evaluation count, since a pair averages two evaluations of the payoff, as
  two crude draws do. The discounted put payoff is antitone in its draw
  (`antitone_payoff`, private), which discharges the monotone hypothesis for the put:
  its antithetic variance is at most half the crude variance with no hypotheses
  beyond the Black–Scholes instance itself (`bs_antithetic_variance_le`), and its
  antithetic estimator converges to `bsP`
  (`bs_antithetic_consistency`, `bs_antithetic_consistency_canonical`).

Scope: variance statements are per-draw (the sample-mean scaling `1/n` is not
taken), and "at most half" compares equal function-evaluation counts, per Owen's
accounting. The control-variate quadratic algebra is the library's hedged-variance
quadratic — `FuturesHedge.variance_hedged` and its minimum and argmin
(`MathFin/Choice/Portfolio/FuturesHedge.lean`) — for a centered control: the adjusted
payoff adds the variance-invariant constant `β·θ` to `f − β·h` and composes with the
draw. A `Models`-to-`Choice` import is not a declared layer edge, so the family is
restated here on the probability side instead of instantiating the sibling; the
correlation form `cv_variance_optimal_one_minus_rho_sq` is the one algebraic fact the
sibling does not carry. The variance theorems are stated for a single draw; the ensemble
theorems hypothesize their draws exactly as
`MathFin/Models/BlackScholes/MonteCarloPricer.lean` does, with the canonical-ensemble
instances discharging them. Monotonicity, not convexity, is the hypothesis for the
antithetic reduction: convexity alone does not force `cov[f∘Z, f∘(−Z)] ≤ 0`.

## Main definitions

* `cvAdjustedPayoff`: the control-variate adjusted payoff
  `f z − β·h z + β·θ` as a function of the draw.
* `cvEstimator`: the sample mean of adjusted payoffs over `n` draws.
* `antitheticPayoff`: the antithetic pair average `(h z + h (−z))/2` as a function of
  the draw.
* `antitheticEstimator`: the sample mean of antithetic payoffs over `n` draws.

## Main results

* `cv_consistency`, `cv_consistency_iid` — the control-variate estimator converges a.s.
  to `𝔼[f ∘ Z 0]` under pairwise independence (Etemadi) and full independence;
* `integral_cvAdjustedPayoff_eq` — the adjusted payoff has the crude mean;
* `identDistrib_comp_gaussian` — a measurable function of the draw is identically
  distributed across the ensemble;
* `bs_cv_consistency`, `bs_cv_consistency_canonical` — the put sampled with the
  discounted terminal as control converges to `bsP K r σ S₀ T`;
* `bs_cv_variance_hypotheses` — every hypothesis of the variance theorems holds
  for the put-terminal pair;
* `cv_variance` — the per-draw variance `Var[f∘Z] − 2β·cov[f∘Z, h∘Z] + β²·Var[h∘Z]`;
* `cv_variance_min`, `cv_variance_optimal_one_minus_rho_sq` — at the optimal regression
  coefficient the variance is `Var[f∘Z] − cov²/Var[h∘Z] = Var[f∘Z]·(1 − ρ²)`;
  `cv_variance_minimal` — that coefficient minimizes the variance over all `β`;
* `antithetic_mean_eq`, `antithetic_consistency` — the antithetic estimator has the same
  mean as the crude one and converges a.s. to it;
* `identDistrib_neg_comp` — a measurable function of the reflected draw is
  distributed like the function of the draw itself;
* `antithetic_variance` — the antithetic variance
  `Var[h∘Z]/2 + cov[h∘Z, h∘(−Z)]/2`;
* `covariance_monotone_nonpos` — `cov[h∘Z, h∘(−Z)] ≤ 0` for monotone `h`, by
  symmetrization on the product space; `covariance_antitone_nonpos`
  — the antitone form;
* `antithetic_variance_le` — for monotone `h`, at most half the crude variance;
  `antithetic_variance_le_antitone` — the antitone form;
* `gaussian_tails_pos` — both tails of a standard-normal draw carry positive mass;
* `bs_antithetic_consistency`, `bs_antithetic_consistency_canonical`,
  `bs_antithetic_variance_le` — the Black–Scholes put instances;
* `bs_payoff_variance_pos`, `bs_terminal_variance_pos` — the put payoff's and the
  discounted terminal's variances are strictly positive;
* `bsP_eq_marketPrice_put` — the closed `Φ`-form the estimators converge to is the
  Black-Scholes market's own price of the European put under the constant-Girsanov
  pricing measure (`MathFin.Market.price` on the trunk).

## References

* [A. B. Owen, *Monte Carlo theory, methods and examples*][OwenMC], §8.2, §8.9
* [P. Glasserman, *Monte Carlo Methods in Financial Engineering*][Glasserman2003], §4.1, §4.2
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 21

## Tags

Monte Carlo, variance reduction, control variate, antithetic variates, estimator
consistency, MSC 65C05, MSC 91G60, JEL C63
-/

@[expose] public section

namespace MathFin.MonteCarlo

open MeasureTheory ProbabilityTheory Real MathFin Filter Function
open scoped NNReal ENNReal Topology

/-! ### The control-variate adjusted payoff and estimator -/

/-- The control-variate adjusted payoff as a function of the draw:
`f z − β·h z + β·θ`, where `θ` is the known mean of the control `h` (Owen's
regression-estimator integrand, eq. 8.29 in his §8.9). -/
noncomputable def cvAdjustedPayoff (β θ : ℝ) (f h : ℝ → ℝ) (z : ℝ) : ℝ :=
  f z - β * h z + β * θ

/-- The control-variate estimator: the sample mean of adjusted payoffs over `n`
draws. -/
noncomputable def cvEstimator (β θ : ℝ) (f h : ℝ → ℝ) {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, cvAdjustedPayoff β θ f h (Z i ω)) / (n : ℝ)

/-! ### The mean and variance of the adjusted payoff, for a single draw

The variance family is a statement about one draw: no ensemble, no independence. -/

section ControlVariateDraw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {f h : ℝ → ℝ} {β θ : ℝ}

/-- The mean of the adjusted payoff is the mean of `f`: the known-mean control
contributes nothing. -/
theorem integral_cvAdjustedPayoff_eq (hf : Integrable (fun ω ↦ f (Z ω)) μ)
    (hh : Integrable (fun ω ↦ h (Z ω)) μ) (hθ : ∫ ω, h (Z ω) ∂μ = θ) :
    ∫ ω, cvAdjustedPayoff β θ f h (Z ω) ∂μ = ∫ ω, f (Z ω) ∂μ := by
  unfold cvAdjustedPayoff
  have hsub : Integrable (fun ω ↦ f (Z ω) - β * h (Z ω)) μ := hf.sub (hh.const_mul β)
  rw [integral_add hsub (integrable_const (β * θ)), integral_sub hf (hh.const_mul β),
    integral_const_mul, hθ]
  simp

/-- **Variance of the control-variate payoff** (Owen §8.9, his variance of the
regression estimator without the `1/n`): for payoffs in `L²`,

  `Var[f − β·h + βθ] = Var[f] − 2β·cov[f, h] + β²·Var[h]`.

The algebra is the library's hedged-variance quadratic
(`FuturesHedge.variance_hedged`) for a centered control — see the module scope. -/
theorem cv_variance (hf : MemLp (fun ω ↦ f (Z ω)) 2 μ)
    (hh : MemLp (fun ω ↦ h (Z ω)) 2 μ) :
    Var[fun ω ↦ cvAdjustedPayoff β θ f h (Z ω); μ]
      = Var[fun ω ↦ f (Z ω); μ]
        - 2 * β * cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ]
        + β ^ 2 * Var[fun ω ↦ h (Z ω); μ] := by
  unfold cvAdjustedPayoff
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ f (Z ω) - β * h (Z ω)) μ := (hf.sub (hh.const_mul β)).aestronglyMeasurable
  rw [variance_add_const hmeas (β * θ), variance_fun_sub hf (hh.const_mul β),
    covariance_const_mul_right, variance_const_mul]
  ring

/-- **The variance at the optimal coefficient** (Owen §8.9): at the regression
coefficient `β* = cov[f∘Z, h∘Z]/Var[h∘Z]` (defined wherever `Var[h∘Z] > 0`), the
variance drops to `Var[f] − cov[f∘Z, h∘Z]²/Var[h∘Z]`. -/
theorem cv_variance_min (hf : MemLp (fun ω ↦ f (Z ω)) 2 μ)
    (hh : MemLp (fun ω ↦ h (Z ω)) 2 μ)
    (hVh : 0 < Var[fun ω ↦ h (Z ω); μ]) :
    Var[fun ω ↦
        cvAdjustedPayoff
          (cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ] / Var[fun ω ↦ h (Z ω); μ])
          θ f h (Z ω); μ]
      = Var[fun ω ↦ f (Z ω); μ]
        - cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ] ^ 2
          / Var[fun ω ↦ h (Z ω); μ] := by
  rw [cv_variance hf hh]
  field_simp
  ring

/-- **The variance at the optimal coefficient, correlation form** (Owen §8.9, his
`Var(µ̂_βopt) = σ²(1 − ρ²)` without the `1/n`): `Var[f∘Z]·(1 − ρ²)`, where the
squared correlation is spelled `ρ² = cov[f∘Z, h∘Z]²/(Var[f∘Z]·Var[h∘Z])` (Mathlib
has no correlation object; the ratio is the squared correlation). -/
theorem cv_variance_optimal_one_minus_rho_sq (hf : MemLp (fun ω ↦ f (Z ω)) 2 μ)
    (hh : MemLp (fun ω ↦ h (Z ω)) 2 μ)
    (hVf : 0 < Var[fun ω ↦ f (Z ω); μ]) (hVh : 0 < Var[fun ω ↦ h (Z ω); μ]) :
    Var[fun ω ↦
        cvAdjustedPayoff
          (cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ] / Var[fun ω ↦ h (Z ω); μ])
          θ f h (Z ω); μ]
      = Var[fun ω ↦ f (Z ω); μ]
        * (1 - cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ] ^ 2
          / (Var[fun ω ↦ f (Z ω); μ] * Var[fun ω ↦ h (Z ω); μ])) := by
  rw [cv_variance_min hf hh hVh]
  field_simp

/-- **Minimality**: the regression coefficient minimizes the variance of the
control-variate payoff over all coefficients — the quadratic's difference from
its value at `β*` is `Var[h∘Z]·(β − β*)²`. -/
theorem cv_variance_minimal (hf : MemLp (fun ω ↦ f (Z ω)) 2 μ)
    (hh : MemLp (fun ω ↦ h (Z ω)) 2 μ)
    (hVh : 0 < Var[fun ω ↦ h (Z ω); μ]) (β : ℝ) :
    Var[fun ω ↦ cvAdjustedPayoff β θ f h (Z ω); μ]
      ≥ Var[fun ω ↦
          cvAdjustedPayoff
            (cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ] / Var[fun ω ↦ h (Z ω); μ])
            θ f h (Z ω); μ] := by
  have hquad : Var[fun ω ↦ cvAdjustedPayoff β θ f h (Z ω); μ]
      = Var[fun ω ↦ f (Z ω); μ]
        - 2 * β * cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ]
        + β ^ 2 * Var[fun ω ↦ h (Z ω); μ] := cv_variance hf hh
  have hmin : Var[fun ω ↦
      cvAdjustedPayoff
        (cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ] / Var[fun ω ↦ h (Z ω); μ])
        θ f h (Z ω); μ]
      = Var[fun ω ↦ f (Z ω); μ]
        - cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ] ^ 2
          / Var[fun ω ↦ h (Z ω); μ] := cv_variance_min hf hh hVh
  rw [hquad, hmin]
  have hV : 0 ≤ Var[fun ω ↦ h (Z ω); μ] := variance_nonneg _ _
  have hsq : 0 ≤ (β - cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ]
        / Var[fun ω ↦ h (Z ω); μ]) ^ 2 := sq_nonneg _
  have hkey : Var[fun ω ↦ f (Z ω); μ]
        - 2 * β * cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ]
          + β ^ 2 * Var[fun ω ↦ h (Z ω); μ]
        - (Var[fun ω ↦ f (Z ω); μ]
          - cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ] ^ 2
            / Var[fun ω ↦ h (Z ω); μ])
      = Var[fun ω ↦ h (Z ω); μ]
        * (β - cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ]
              / Var[fun ω ↦ h (Z ω); μ]) ^ 2 := by
    field_simp
    ring
  have hpos : 0 ≤ Var[fun ω ↦ h (Z ω); μ]
        * (β - cov[fun ω ↦ f (Z ω), fun ω ↦ h (Z ω); μ]
              / Var[fun ω ↦ h (Z ω); μ]) ^ 2 := mul_nonneg hV hsq
  linarith [hkey, hpos]

end ControlVariateDraw

section ControlVariate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → ℝ} {f h g : ℝ → ℝ} {β θ : ℝ}

/-- The adjusted payoff is measurable whenever both payoffs are. -/
private lemma measurable_cvAdjustedPayoff (hf : Measurable f) (hh : Measurable h) :
    Measurable (cvAdjustedPayoff β θ f h) := by
  unfold cvAdjustedPayoff
  fun_prop

omit [IsProbabilityMeasure μ] in
/-- Any measurable function of the draw is identically distributed across the
ensemble: same law per draw, same sampled function. -/
theorem identDistrib_comp_gaussian (hg : Measurable g)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ) (i : ℕ) :
    IdentDistrib (fun ω ↦ g (Z i ω)) (fun ω ↦ g (Z 0 ω)) μ μ :=
  HasLaw.identDistrib
    (HasLaw.comp (Y := g)
      (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
      (hlaw i))
    (HasLaw.comp (Y := g)
      (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
      (hlaw 0))

/-- Integrability transfers along the ensemble through the adjusted payoff. -/
private lemma integrable_cvAdjustedPayoff (hf : Integrable (fun ω ↦ f (Z 0 ω)) μ)
    (hh : Integrable (fun ω ↦ h (Z 0 ω)) μ) (i : ℕ)
    (hid : IdentDistrib (fun ω ↦ f (Z i ω)) (fun ω ↦ f (Z 0 ω)) μ μ)
    (hid' : IdentDistrib (fun ω ↦ h (Z i ω)) (fun ω ↦ h (Z 0 ω)) μ μ) :
    Integrable (fun ω ↦ cvAdjustedPayoff β θ f h (Z i ω)) μ := by
  have hfi := hid.symm.integrable_snd hf
  have hhi := (hid'.symm.integrable_snd hh).const_mul β
  have h1 : Integrable (fun ω ↦ f (Z i ω) - β * h (Z i ω)) μ := hfi.sub hhi
  exact h1.add (integrable_const (β * θ))

/-- **Monte Carlo consistency of the control-variate estimator.**

Under only pairwise independence of the standard-normal ensemble (Etemadi's strong
law), the sample mean of the adjusted payoffs converges almost surely to `𝔼[f ∘ Z 0]`:
the known-mean control subtracts out. -/
theorem cv_consistency (hf : Measurable f) (hh : Measurable h)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z))
    (hfint : Integrable (fun ω ↦ f (Z 0 ω)) μ)
    (hhint : Integrable (fun ω ↦ h (Z 0 ω)) μ)
    (hθ : ∫ ω, h (Z 0 ω) ∂μ = θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cvEstimator β θ f h Z n ω) atTop
      (𝓝 (∫ ω, f (Z 0 ω) ∂μ)) := by
  have hmeas : Measurable (cvAdjustedPayoff β θ f h) := measurable_cvAdjustedPayoff hf hh
  have htrans : ∀ i : ℕ,
      IdentDistrib (fun ω ↦ cvAdjustedPayoff β θ f h (Z i ω))
        (fun ω ↦ cvAdjustedPayoff β θ f h (Z 0 ω)) μ μ :=
    fun i ↦ identDistrib_comp_gaussian hmeas hlaw i
  have hint : Integrable (fun ω ↦ cvAdjustedPayoff β θ f h (Z 0 ω)) μ :=
    integrable_cvAdjustedPayoff hfint hhint 0
      (identDistrib_comp_gaussian hf hlaw 0) (identDistrib_comp_gaussian hh hlaw 0)
  have hslln := strong_law_ae_real
    (X := fun i ↦ fun ω ↦ cvAdjustedPayoff β θ f h (Z i ω))
    hint (fun i j hij ↦ (hindep hij).comp hmeas hmeas) (fun i ↦ htrans i)
  filter_upwards [hslln] with ω hω
  rw [← integral_cvAdjustedPayoff_eq (Z := Z 0) hfint hhint hθ]
  exact hω.congr fun _ ↦ rfl

/-- The full-independence specialization. -/
theorem cv_consistency_iid (hf : Measurable f) (hh : Measurable h)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ) (hindep : iIndepFun Z μ)
    (hfint : Integrable (fun ω ↦ f (Z 0 ω)) μ)
    (hhint : Integrable (fun ω ↦ h (Z 0 ω)) μ)
    (hθ : ∫ ω, h (Z 0 ω) ∂μ = θ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cvEstimator β θ f h Z n ω) atTop
      (𝓝 (∫ ω, f (Z 0 ω) ∂μ)) := by
  refine cv_consistency hf hh hlaw ?_ hfint hhint hθ
  intro i j hij
  exact hindep.indepFun hij

end ControlVariate

/-! ### Antithetic payoffs -/

/-- The antithetic pair average of a payoff: `(h z + h (−z))/2`, one draw serving
both halves of the pair. -/
noncomputable def antitheticPayoff (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  (h z + h (-z)) / 2

/-- The antithetic estimator: the sample mean of antithetic payoffs over `n`
draws. -/
noncomputable def antitheticEstimator (h : ℝ → ℝ) {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, antitheticPayoff h (Z i ω)) / (n : ℝ)

section Antithetic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z Z' : Ω → ℝ} {g : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- A measurable function of the reflected draw is distributed like the function
of the draw itself: the standard normal is invariant under negation
(`gaussianReal_neg` at `μ = 0`). -/
theorem identDistrib_neg_comp (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ) :
    IdentDistrib (fun ω ↦ g (-Z ω)) (fun ω ↦ g (Z ω)) μ μ := by
  have hneg : HasLaw (fun ω ↦ -Z ω) (gaussianReal 0 1) μ := by
    have h := gaussianReal_neg hlaw
    rw [show (-0 : ℝ) = 0 from by norm_num] at h
    exact h
  exact HasLaw.identDistrib
    (HasLaw.comp (Y := g)
      (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
      hneg)
    (HasLaw.comp (Y := g)
      (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
      hlaw)

omit [IsProbabilityMeasure μ] in
/-- **The antithetic pair has the crude mean**: the reflected draw has the same
law, so averaging a pair has the mean of one half alone. -/
theorem antithetic_mean_eq (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ)
    (hint : Integrable (fun ω ↦ g (Z ω)) μ) :
    ∫ ω, antitheticPayoff g (Z ω) ∂μ = ∫ ω, g (Z ω) ∂μ := by
  have hid := identDistrib_neg_comp hg hlaw
  have hintneg := hid.symm.integrable_snd hint
  unfold antitheticPayoff
  rw [show (fun ω ↦ (g (Z ω) + g (-Z ω)) / 2)
        = fun ω ↦ (1 / 2) * (g (Z ω) + g (-Z ω)) from by funext ω; ring,
    integral_const_mul, integral_add hint hintneg, hid.integral_eq]
  ring

/-- **Variance of the antithetic payoff** (Owen §8.2: his eq. 8.3 evaluated at one
pair, `n = 2` evaluations, with the covariance spelled out): half the crude
variance plus half the reflection covariance,

  `Var[(g∘Z + g∘(−Z))/2] = Var[g∘Z]/2 + cov[g∘Z, g∘(−Z)]/2`. -/
theorem antithetic_variance (hg : Measurable g) (hlaw : HasLaw Z (gaussianReal 0 1) μ)
    (hm : MemLp (fun ω ↦ g (Z ω)) 2 μ) :
    Var[fun ω ↦ antitheticPayoff g (Z ω); μ]
      = Var[fun ω ↦ g (Z ω); μ] / 2
        + cov[fun ω ↦ g (Z ω), fun ω ↦ g (-Z ω); μ] / 2 := by
  have hmneg : MemLp (fun ω ↦ g (-Z ω)) 2 μ :=
    (identDistrib_neg_comp hg hlaw).symm.memLp_snd hm
  unfold antitheticPayoff
  rw [show (fun ω ↦ (g (Z ω) + g (-Z ω)) / 2)
        = fun ω ↦ (1 / 2) * (g (Z ω) + g (-Z ω)) from by funext ω; ring,
    variance_const_mul (1 / 2), variance_fun_add hm hmneg,
    (identDistrib_neg_comp hg hlaw).variance_eq]
  field_simp
  ring

/-- **Monotone payoffs antithetically anti-correlate**: for monotone `g` and a
standard-normal draw `Z`, the reflection covariance is nonpositive. The proof
symmetrizes against a second independent draw, manufactured on the product of the
space with itself, so the statement involves one draw only. -/
theorem covariance_monotone_nonpos (hmono : Monotone g) (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ)
    (hm : MemLp (fun ω ↦ g (Z ω)) 2 μ) :
    cov[fun ω ↦ g (Z ω), fun ω ↦ g (-Z ω); μ] ≤ 0 := by
  -- the strongly measurable version of the draw carries the same law
  have hWmeas : Measurable (hlaw.aemeasurable.mk Z) := hlaw.aemeasurable.measurable_mk
  have hWae : hlaw.aemeasurable.mk Z =ᵐ[μ] Z := hlaw.aemeasurable.ae_eq_mk.symm
  have hWlaw : HasLaw (hlaw.aemeasurable.mk Z) (gaussianReal 0 1) μ :=
    ⟨hWmeas.aemeasurable, (Measure.map_congr hWae).trans hlaw.map_eq⟩
  have hUlaw : HasLaw (fun p : Ω × Ω ↦ hlaw.aemeasurable.mk Z p.1)
      (gaussianReal 0 1) (μ.prod μ) := by
    refine ⟨(hWmeas.comp measurable_fst).aemeasurable, ?_⟩
    have h1 : (μ.prod μ).map (fun p : Ω × Ω ↦ hlaw.aemeasurable.mk Z p.1)
        = μ.map (hlaw.aemeasurable.mk Z) := by
      rw [show (μ.prod μ).map (fun p : Ω × Ω ↦ hlaw.aemeasurable.mk Z p.1)
            = ((μ.prod μ).map (Prod.fst : Ω × Ω → Ω)).map (hlaw.aemeasurable.mk Z)
          from (Measure.map_map hWmeas measurable_fst).symm,
        Measure.map_fst_prod, measure_univ, one_smul]
    rw [h1, Measure.map_congr hWae, hlaw.map_eq]
  have hVlaw : HasLaw (fun p : Ω × Ω ↦ hlaw.aemeasurable.mk Z p.2)
      (gaussianReal 0 1) (μ.prod μ) := by
    refine ⟨(hWmeas.comp measurable_snd).aemeasurable, ?_⟩
    have h2 : (μ.prod μ).map (fun p : Ω × Ω ↦ hlaw.aemeasurable.mk Z p.2)
        = μ.map (hlaw.aemeasurable.mk Z) := by
      rw [show (μ.prod μ).map (fun p : Ω × Ω ↦ hlaw.aemeasurable.mk Z p.2)
            = ((μ.prod μ).map (Prod.snd : Ω × Ω → Ω)).map (hlaw.aemeasurable.mk Z)
          from (Measure.map_map hWmeas measurable_snd).symm,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [h2, Measure.map_congr hWae, hlaw.map_eq]
  have hUind : IndepFun (fun p : Ω × Ω ↦ hlaw.aemeasurable.mk Z p.1)
      (fun p : Ω × Ω ↦ hlaw.aemeasurable.mk Z p.2) (μ.prod μ) :=
    indepFun_prod hWmeas hWmeas
  have hmneg : MemLp (fun ω ↦ g (-Z ω)) 2 μ :=
    (identDistrib_neg_comp hg hlaw).symm.memLp_snd hm
  have hidU : IdentDistrib
      (fun p : Ω × Ω ↦ g (hlaw.aemeasurable.mk Z p.1)) (fun ω ↦ g (Z ω)) (μ.prod μ) μ :=
    HasLaw.identDistrib
      (HasLaw.comp (Y := g)
        (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
        hUlaw)
      (HasLaw.comp (Y := g)
        (⟨hg.aemeasurable, rfl⟩ : HasLaw g ((gaussianReal 0 1).map g) (gaussianReal 0 1))
        hlaw)
  have hidUneg : IdentDistrib
      (fun p : Ω × Ω ↦ g (-(hlaw.aemeasurable.mk Z p.1))) (fun ω ↦ g (-Z ω)) (μ.prod μ) μ :=
    HasLaw.identDistrib
      (HasLaw.comp (Y := fun z : ℝ ↦ g (-z))
        (⟨(hg.comp measurable_id.neg).aemeasurable, rfl⟩ :
          HasLaw (fun z : ℝ ↦ g (-z))
            ((gaussianReal 0 1).map (fun z : ℝ ↦ g (-z))) (gaussianReal 0 1))
        hUlaw)
      (HasLaw.comp (Y := fun z : ℝ ↦ g (-z))
        (⟨(hg.comp measurable_id.neg).aemeasurable, rfl⟩ :
          HasLaw (fun z : ℝ ↦ g (-z))
            ((gaussianReal 0 1).map (fun z : ℝ ↦ g (-z))) (gaussianReal 0 1))
        hlaw)
  have hmemU : MemLp (fun p : Ω × Ω ↦ g (hlaw.aemeasurable.mk Z p.1)) 2 (μ.prod μ) :=
    hidU.symm.memLp_snd hm
  have hmemUneg : MemLp (fun p : Ω × Ω ↦ g (-(hlaw.aemeasurable.mk Z p.1))) 2 (μ.prod μ) :=
    hidUneg.symm.memLp_snd hmneg
  have hcore : ∀ X Y : Ω × Ω → ℝ, HasLaw X (gaussianReal 0 1) (μ.prod μ) →
      HasLaw Y (gaussianReal 0 1) (μ.prod μ) → IndepFun X Y (μ.prod μ) →
      MemLp (fun p ↦ g (X p)) 2 (μ.prod μ) →
      cov[fun p ↦ g (X p), fun p ↦ g (-X p); μ.prod μ] ≤ 0 := by
    intro X Y hlawX hlawY hindepXY hmX
    have hidZZ' : IdentDistrib X Y (μ.prod μ) (μ.prod μ) :=
      HasLaw.identDistrib hlawX hlawY
    have hid : IdentDistrib (fun p ↦ g (X p)) (fun p ↦ g (Y p)) (μ.prod μ) (μ.prod μ) :=
      hidZZ'.comp hg
    have hidneg : IdentDistrib (fun p ↦ g (-X p)) (fun p ↦ g (X p)) (μ.prod μ) (μ.prod μ) :=
      identDistrib_neg_comp hg hlawX
    have hidneg' : IdentDistrib (fun p ↦ g (-Y p)) (fun p ↦ g (X p)) (μ.prod μ) (μ.prod μ) :=
      (identDistrib_neg_comp hg hlawY).trans hid.symm
    have hmneg : MemLp (fun p ↦ g (-X p)) 2 (μ.prod μ) := hidneg.symm.memLp_snd hmX
    have hmneg' : MemLp (fun p ↦ g (-Y p)) 2 (μ.prod μ) := hidneg'.symm.memLp_snd hmX
    have hpr : Integrable (fun p ↦ g (X p) * g (-X p)) (μ.prod μ) :=
      hmX.integrable_mul hmneg
    have hc1 : Integrable (fun p ↦ g (Y p) * g (-Y p)) (μ.prod μ) :=
      (hid.memLp_snd hmX).integrable_mul hmneg'
    have hc2 : Integrable (fun p ↦ g (X p) * g (-Y p)) (μ.prod μ) :=
      hmX.integrable_mul hmneg'
    have hc3 : Integrable (fun p ↦ g (Y p) * g (-X p)) (μ.prod μ) :=
      (hid.memLp_snd hmX).integrable_mul hmneg
    have hindep1 : (fun p ↦ g (X p)) ⟂ᵢ[μ.prod μ] (fun p ↦ g (-Y p)) :=
      hindepXY.comp hg (hg.comp measurable_id.neg)
    have hindep2 : (fun p ↦ g (Y p)) ⟂ᵢ[μ.prod μ] (fun p ↦ g (-X p)) :=
      hindepXY.symm.comp hg (hg.comp measurable_id.neg)
    have hdiag : ∫ p, g (Y p) * g (-Y p) ∂(μ.prod μ)
        = ∫ p, g (X p) * g (-X p) ∂(μ.prod μ) := by
      have hdpair : IdentDistrib (fun p ↦ g (Y p) * g (-Y p))
          (fun p ↦ g (X p) * g (-X p)) (μ.prod μ) (μ.prod μ) :=
        hidZZ'.symm.comp (show Measurable (fun z : ℝ ↦ g z * g (-z)) by fun_prop)
      exact hdpair.integral_eq
    have hcross : ∫ p, g (X p) * g (-Y p) ∂(μ.prod μ)
        = (∫ p, g (X p) ∂(μ.prod μ)) * (∫ p, g (X p) ∂(μ.prod μ)) := by
      have h := hindep1.integral_mul_eq_mul_integral hmX.aestronglyMeasurable
        hmneg'.aestronglyMeasurable
      rw [hidneg'.integral_eq] at h
      exact h
    have hcross2 : ∫ p, g (Y p) * g (-X p) ∂(μ.prod μ)
        = (∫ p, g (X p) ∂(μ.prod μ)) * (∫ p, g (X p) ∂(μ.prod μ)) := by
      have h := hindep2.integral_mul_eq_mul_integral
        (hid.memLp_snd hmX).aestronglyMeasurable hmneg.aestronglyMeasurable
      rw [← hid.integral_eq, hidneg.integral_eq] at h
      exact h
    have hkey : cov[fun p ↦ g (X p), fun p ↦ g (-X p); μ.prod μ]
        = (1 / 2) * ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ) := by
      rw [covariance_eq_sub hmX hmneg]
      change ∫ p, g (X p) * g (-X p) ∂(μ.prod μ)
          - (∫ p, g (X p) ∂(μ.prod μ)) * (∫ p, g (-X p) ∂(μ.prod μ))
        = (1 / 2) * ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ)
      have hexpand : ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ)
          = 2 * (∫ p, g (X p) * g (-X p) ∂(μ.prod μ)
            - (∫ p, g (X p) ∂(μ.prod μ)) * (∫ p, g (-X p) ∂(μ.prod μ))) := by
        have hI1 : Integrable
            (fun p ↦ g (X p) * g (-X p) + g (Y p) * g (-Y p)) (μ.prod μ) := hpr.add hc1
        have hI2 : Integrable
            (fun p ↦ g (X p) * g (-Y p) + g (Y p) * g (-X p)) (μ.prod μ) := hc2.add hc3
        have step1 : ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ)
            = ∫ p, (g (X p) * g (-X p) + g (Y p) * g (-Y p)
                - (g (X p) * g (-Y p) + g (Y p) * g (-X p))) ∂(μ.prod μ) :=
          integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
        have step2 : ∫ p, (g (X p) * g (-X p) + g (Y p) * g (-Y p)
                - (g (X p) * g (-Y p) + g (Y p) * g (-X p))) ∂(μ.prod μ)
            = ∫ p, g (X p) * g (-X p) ∂(μ.prod μ) + ∫ p, g (Y p) * g (-Y p) ∂(μ.prod μ)
              - (∫ p, g (X p) * g (-Y p) ∂(μ.prod μ)
                + ∫ p, g (Y p) * g (-X p) ∂(μ.prod μ)) := by
          rw [integral_sub hI1 hI2, integral_add hpr hc1, integral_add hc2 hc3]
        rw [step1, step2, hcross, hcross2, hdiag, hidneg.integral_eq]
        ring
      rw [hexpand]
      ring
    have hpt : ∀ p : Ω × Ω,
        (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ≤ 0 := by
      intro p
      rcases le_total (Y p) (X p) with hle | hle
      · have e2 : -X p ≤ -Y p := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hmono hle])
          (by linarith [hmono e2])
      · have e2 : -Y p ≤ -X p := by linarith
        rw [mul_comm]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hmono e2])
          (by linarith [hmono hle])
    have hinteg_nonpos :
        ∫ p, (g (X p) - g (Y p)) * (g (-X p) - g (-Y p)) ∂(μ.prod μ) ≤ 0 := by
      have hneg : 0 ≤ ∫ p,
          -((g (X p) - g (Y p)) * (g (-X p) - g (-Y p))) ∂(μ.prod μ) :=
        integral_nonneg fun p ↦ neg_nonneg.2 (hpt p)
      rw [integral_neg] at hneg
      linarith
    rw [hkey]
    linarith
  have hcov := hcore (fun p ↦ hlaw.aemeasurable.mk Z p.1)
    (fun p ↦ hlaw.aemeasurable.mk Z p.2) hUlaw hVlaw hUind hmemU
  have hintfst : ∀ k : ℝ → ℝ, AEStronglyMeasurable k (gaussianReal 0 1) →
      ∫ p : Ω × Ω, k (hlaw.aemeasurable.mk Z p.1) ∂(μ.prod μ)
        = ∫ ω, k (hlaw.aemeasurable.mk Z ω) ∂μ := fun k hk ↦
    (hUlaw.integral_comp hk).trans (hWlaw.integral_comp hk).symm
  have hprod : ∫ p : Ω × Ω,
        (fun z : ℝ ↦ g z * g (-z)) (hlaw.aemeasurable.mk Z p.1) ∂(μ.prod μ)
      = ∫ ω, g (Z ω) * g (-Z ω) ∂μ := by
    rw [hintfst (fun z : ℝ ↦ g z * g (-z))
      ((hg.mul (hg.comp measurable_id.neg)).aestronglyMeasurable)]
    exact integral_congr_ae
      (hWae.mono fun ω hω ↦ congrArg (fun z : ℝ ↦ g z * g (-z)) hω)
  have hgsingle : ∫ p : Ω × Ω,
        (fun z : ℝ ↦ g z) (hlaw.aemeasurable.mk Z p.1) ∂(μ.prod μ)
      = ∫ ω, g (Z ω) ∂μ := by
    rw [hintfst (fun z : ℝ ↦ g z) hg.aestronglyMeasurable]
    exact integral_congr_ae (hWae.mono fun ω hω ↦ congrArg g hω)
  have hgneg : ∫ p : Ω × Ω,
        (fun z : ℝ ↦ g (-z)) (hlaw.aemeasurable.mk Z p.1) ∂(μ.prod μ)
      = ∫ ω, g (-Z ω) ∂μ := by
    rw [hintfst (fun z : ℝ ↦ g (-z))
      (hg.comp measurable_id.neg).aestronglyMeasurable]
    exact integral_congr_ae
      (hWae.mono fun ω hω ↦ congrArg (fun z : ℝ ↦ g (-z)) hω)
  have hkey : cov[fun p : Ω × Ω ↦ g (hlaw.aemeasurable.mk Z p.1),
      fun p : Ω × Ω ↦ g (-(hlaw.aemeasurable.mk Z p.1)); μ.prod μ]
      = cov[fun ω ↦ g (Z ω), fun ω ↦ g (-Z ω); μ] := by
    rw [covariance_eq_sub hmemU hmemUneg, covariance_eq_sub hm hmneg]
    change ∫ (p : Ω × Ω),
        (fun z : ℝ ↦ g z * g (-z)) (hlaw.aemeasurable.mk Z p.1) ∂(μ.prod μ)
      - (∫ (p : Ω × Ω), (fun z : ℝ ↦ g z) (hlaw.aemeasurable.mk Z p.1) ∂(μ.prod μ))
        * (∫ (p : Ω × Ω), (fun z : ℝ ↦ g (-z)) (hlaw.aemeasurable.mk Z p.1)
            ∂(μ.prod μ))
      = (∫ (ω : Ω), (fun z : ℝ ↦ g z * g (-z)) (Z ω) ∂μ)
        - (∫ (ω : Ω), (fun z : ℝ ↦ g z) (Z ω) ∂μ)
          * (∫ (ω : Ω), (fun z : ℝ ↦ g (-z)) (Z ω) ∂μ)
    rw [hprod, hgsingle, hgneg]
  rw [← hkey]
  exact hcov

/-- Antitone payoffs anti-correlate with their reflections: the antitone case of
`covariance_monotone_nonpos`, by negating the payoff. -/
theorem covariance_antitone_nonpos (hanti : Antitone g) (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ)
    (hm : MemLp (fun ω ↦ g (Z ω)) 2 μ) :
    cov[fun ω ↦ g (Z ω), fun ω ↦ g (-Z ω); μ] ≤ 0 := by
  have hmono : Monotone (fun z : ℝ ↦ -g z) := fun a b hab ↦ by linarith [hanti hab]
  have h := covariance_monotone_nonpos hmono (by fun_prop) hlaw hm.neg
  rw [covariance_fun_neg_left, covariance_fun_neg_right] at h
  linarith

/-- **Variance reduction for monotone payoffs**: a monotone payoff's antithetic
variance is at most half the crude variance — at equal function-evaluation count,
one pair averaging two evaluations against two crude draws (Owen's accounting). -/
theorem antithetic_variance_le (hmono : Monotone g) (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ)
    (hm : MemLp (fun ω ↦ g (Z ω)) 2 μ) :
    Var[fun ω ↦ antitheticPayoff g (Z ω); μ]
      ≤ Var[fun ω ↦ g (Z ω); μ] / 2 := by
  rw [antithetic_variance hg hlaw hm]
  have hcov := covariance_monotone_nonpos hmono hg hlaw hm
  linarith

/-- **Variance reduction for antitone payoffs**: the antitone form. A European
put's discounted payoff is antitone in its standard-normal draw, so this is the
case the Black-Scholes put lives in. -/
theorem antithetic_variance_le_antitone (hanti : Antitone g) (hg : Measurable g)
    (hlaw : HasLaw Z (gaussianReal 0 1) μ)
    (hm : MemLp (fun ω ↦ g (Z ω)) 2 μ) :
    Var[fun ω ↦ antitheticPayoff g (Z ω); μ]
      ≤ Var[fun ω ↦ g (Z ω); μ] / 2 := by
  rw [antithetic_variance hg hlaw hm]
  have hcov := covariance_antitone_nonpos hanti hg hlaw hm
  linarith

end Antithetic

/-! ### The antithetic estimator over an ensemble -/

section AntitheticEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : ℕ → Ω → ℝ} {g : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- **Antithetic consistency**: the sample mean of antithetic payoffs converges
almost surely to the crude mean. The two halves of each pair share their draw, so
the sampled values are not independent; the pair averages over distinct draws are,
and Etemadi's strong law applies to them. -/
theorem antithetic_consistency (hg : Measurable g)
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : _root_.Pairwise ((· ⟂ᵢ[μ] ·) on Z))
    (hint : Integrable (fun ω ↦ g (Z 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ antitheticEstimator g Z n ω) atTop
      (𝓝 (∫ ω, g (Z 0 ω) ∂μ)) := by
  have hmeas : Measurable (antitheticPayoff g) := by
    unfold antitheticPayoff
    fun_prop
  have hintneg := (identDistrib_neg_comp hg (hlaw 0)).symm.integrable_snd hint
  have hintpair : Integrable (fun ω ↦ antitheticPayoff g (Z 0 ω)) μ := by
    unfold antitheticPayoff
    exact hint.add hintneg |>.div_const 2
  have hslln := strong_law_ae_real
    (X := fun i ↦ fun ω ↦ antitheticPayoff g (Z i ω))
    hintpair (fun i j hij ↦ (hindep hij).comp hmeas hmeas)
    (fun i ↦ identDistrib_comp_gaussian hmeas hlaw i)
  filter_upwards [hslln] with ω hω
  rw [← antithetic_mean_eq hg (hlaw 0) hint]
  exact hω

end AntitheticEnsemble

/-! ### The Black-Scholes put: the payoffs the scheme is used on -/

section BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : ℕ → Ω → ℝ} {S_0 K r σ T : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The discounted terminal is measurable as a function of the draw. -/
private lemma measurable_discountedTerminal :
    Measurable (fun z : ℝ ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) := by
  unfold bsTerminal
  fun_prop

omit [IsProbabilityMeasure μ] in
/-- The discounted put payoff is antitone in the draw: the terminal is increasing
in the draw (for `σ√T ≥ 0` on a nonnegative spot), so `K − S_T` and its positive
part decrease. -/
private lemma antitone_payoff (r : ℝ) {S_0 K σ T : ℝ} (hS_0 : 0 ≤ S_0) (hσ : 0 ≤ σ) :
    Antitone (payoff S_0 K r σ T) := by
  intro a b hab
  have hν : 0 ≤ σ * Real.sqrt T := mul_nonneg hσ (Real.sqrt_nonneg T)
  have hterm : bsTerminal S_0 r σ T a ≤ bsTerminal S_0 r σ T b := by
    unfold bsTerminal
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hS_0
    exact add_le_add_right (mul_le_mul_of_nonneg_left hab hν) ((r - σ ^ 2 / 2) * T)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact max_le_max (by linarith) le_rfl

/-- **The control-variate estimator for the put converges to the put price**: with
the discounted terminal as control (`𝔼[e^{−rT}·S_T] = S₀`, the discounted forward,
by `integral_discountedTerminal_eq`), the adjusted sample mean converges almost
surely to `bsP K r σ S₀ T`. This is `cv_consistency_iid` itself: the payoff part
is `consistency_iid`, the control contributes its known mean and subtracts out. -/
theorem bs_cv_consistency (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) (β : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ cvEstimator β S_0 (payoff S_0 K r σ T)
        (fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) Z n ω)
      atTop (𝓝 (bsP K r σ S_0 T)) := by
  have hpayoffmeas : Measurable (payoff S_0 K r σ T) := by
    unfold payoff bsTerminal
    fun_prop
  have hmean : ∫ ω, payoff S_0 K r σ T (Z 0 ω) ∂μ = bsP K r σ S_0 T := by
    simpa only [bsP, neg_mul] using mean_eq_bsPut (Z := Z 0) h
  have hcons := cv_consistency_iid (f := payoff S_0 K r σ T)
    (h := fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) (θ := S_0) (β := β)
    hpayoffmeas measurable_discountedTerminal hlaw hindep
    (integrable_payoff h) (integrable_discountedTerminal h)
    (integral_discountedTerminal_eq h)
  filter_upwards [hcons] with ω hω
  rwa [hmean] at hω

/-- **The antithetic estimator for the put converges to the put price**: the pair
average has the crude mean (the reflected draw has the same law), and Etemadi's
strong law applies to the i.i.d. pair averages. -/
theorem bs_antithetic_consistency (h : BSCallHyp μ S_0 K r σ T (Z 0))
    (hlaw : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) μ)
    (hindep : iIndepFun Z μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ antitheticEstimator (payoff S_0 K r σ T) Z n ω) atTop
      (𝓝 (bsP K r σ S_0 T)) := by
  have hpayoffmeas : Measurable (payoff S_0 K r σ T) := by
    unfold payoff bsTerminal
    fun_prop
  have hcons := antithetic_consistency hpayoffmeas hlaw
    (fun i j hij ↦ hindep.indepFun hij) (integrable_payoff h)
  have hmean : ∫ ω, payoff S_0 K r σ T (Z 0 ω) ∂μ = bsP K r σ S_0 T := by
    simpa only [bsP, neg_mul] using mean_eq_bsPut (Z := Z 0) h
  filter_upwards [hcons] with ω hω
  rw [← hmean]
  exact hω

/-- **Antithetic variance reduction for the put**: the discounted put payoff is
antitone in the draw (`antitone_payoff`), so its antithetic variance is at most
half the crude variance — a statement about the draw of the instance itself, with
no ensemble and no independence hypothesis. -/
theorem bs_antithetic_variance_le (h : BSCallHyp μ S_0 K r σ T (Z 0)) :
    Var[fun ω ↦ antitheticPayoff (payoff S_0 K r σ T) (Z 0 ω); μ]
      ≤ Var[fun ω ↦ payoff S_0 K r σ T (Z 0 ω); μ] / 2 := by
  obtain ⟨⟨hS_0, hσ, hT, hZ⟩, hK⟩ := h
  exact antithetic_variance_le_antitone (antitone_payoff r hS_0.le hσ.le)
    (by unfold payoff bsTerminal; fun_prop) hZ
    (memLp2_payoff ⟨⟨hS_0, hσ, hT, hZ⟩, hK⟩)

/-- **Control-variate consistency for the put, on the canonical ensemble**: no
ensemble hypotheses, `S₀, K, σ, T > 0` only. -/
theorem bs_cv_consistency_canonical (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) (β : ℝ) :
    ∀ᵐ ω ∂canonicalEnsemble, Tendsto
      (fun n ↦ cvEstimator β S_0 (payoff S_0 K r σ T)
        (fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) (fun i ω ↦ ω i) n ω)
      atTop (𝓝 (bsP K r σ S_0 T)) :=
  bs_cv_consistency ⟨⟨hS_0, hσ, hT, hasLaw_canonical 0⟩, hK⟩ hasLaw_canonical
    iIndepFun_canonical β

/-- **Antithetic consistency for the put, on the canonical ensemble.** -/
theorem bs_antithetic_consistency_canonical (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) :
    ∀ᵐ ω ∂canonicalEnsemble, Tendsto
      (fun n ↦ antitheticEstimator (payoff S_0 K r σ T) (fun i ω ↦ ω i) n ω) atTop
      (𝓝 (bsP K r σ S_0 T)) :=
  bs_antithetic_consistency ⟨⟨hS_0, hσ, hT, hasLaw_canonical 0⟩, hK⟩ hasLaw_canonical
    iIndepFun_canonical

/-! ### The variance-positivity instances for the put and the terminal

Like the variance family, these are statements about one draw. -/

end BlackScholes

section Positivity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : Ω → ℝ} {S_0 K r σ T : ℝ}

omit [IsProbabilityMeasure μ] in
/-- Both tails of a standard normal draw carry positive mass. -/
theorem gaussian_tails_pos {W : Ω → ℝ} (hlaw : HasLaw W (gaussianReal 0 1) μ)
    (a b : ℝ) :
    0 < μ {ω | W ω < a} ∧ 0 < μ {ω | b < W ω} := by
  constructor
  · have hIic : (gaussianReal 0 1) (Set.Iic (a - 1))
        = ENNReal.ofReal (Phi (a - 1)) := by
      rw [Phi_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hpos : 0 < ENNReal.ofReal (Phi (a - 1)) := ENNReal.ofReal_pos.2 (Phi_pos _)
    calc 0 < ENNReal.ofReal (Phi (a - 1)) := hpos
      _ = (gaussianReal 0 1) (Set.Iic (a - 1)) := hIic.symm
      _ ≤ (gaussianReal 0 1) (Set.Iio a) :=
            measure_mono (by
              intro x hx
              simp only [Set.mem_Iio, Set.mem_Iic] at hx ⊢
              linarith)
      _ = μ {ω | W ω < a} := (hlaw.measure_eq measurableSet_Iio).symm
  · have hIoi : ENNReal.ofReal (Phi (-b)) = (gaussianReal 0 1) (Set.Ioi b) := by
      rw [← gaussianReal_Ioi_toReal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hpos : 0 < ENNReal.ofReal (Phi (-b)) := ENNReal.ofReal_pos.2 (Phi_pos _)
    calc 0 < ENNReal.ofReal (Phi (-b)) := hpos
      _ = (gaussianReal 0 1) (Set.Ioi b) := hIoi
      _ = μ {ω | b < W ω} := (hlaw.measure_eq measurableSet_Ioi).symm

omit [IsProbabilityMeasure μ] in
/-- The discounted terminal is increasing in the draw. -/
private lemma monotone_discountedTerminal {S_0 σ T r : ℝ} (hS_0 : 0 ≤ S_0) (hσ : 0 ≤ σ) :
    Monotone (fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) := by
  intro a b hab
  have hν : 0 ≤ σ * Real.sqrt T := mul_nonneg hσ (Real.sqrt_nonneg T)
  change Real.exp (-r * T) * (S_0 * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * a))
      ≤ Real.exp (-r * T) * (S_0 * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * b))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (add_le_add_right (mul_le_mul_of_nonneg_left hab hν) ((r - σ ^ 2 / 2) * T)))
      hS_0)
    (Real.exp_pos _).le

omit [IsProbabilityMeasure μ] in
/-- The discounted terminal is strictly increasing where the draw moves a full
unit. -/
private lemma discountedTerminal_lt_one {S_0 σ T r : ℝ} (hS_0 : 0 < S_0) (hσ : 0 < σ)
    (hT : 0 < T) :
    Real.exp (-r * T) * bsTerminal S_0 r σ T 0
      < Real.exp (-r * T) * bsTerminal S_0 r σ T 1 := by
  have hν : 0 < σ * Real.sqrt T := mul_pos hσ (Real.sqrt_pos.mpr hT)
  change Real.exp (-r * T) * (S_0 * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * 0))
      < Real.exp (-r * T) * (S_0 * Real.exp ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * 1))
  refine mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hS_0) (Real.exp_pos _)
  linarith

/-- **The discounted terminal is not degenerate**: its variance under the
standard-normal draw is positive, so the optimal control-variate coefficient for
it is well defined. -/
theorem bs_terminal_variance_pos (hS_0 : 0 < S_0) (hσ : 0 < σ) (hT : 0 < T)
    (hZ : HasLaw Z (gaussianReal 0 1) μ) :
    0 < Var[fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z ω); μ] := by
  have hmem : MemLp (fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z ω)) 2 μ :=
    (memLp_two_bsTerminal hZ S_0 r σ T).const_mul (Real.exp (-r * T))
  have hne : Var[fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z ω); μ] ≠ 0 := by
    intro h0
    set f : ℝ → ℝ := fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z with hf
    set c := μ[fun ω ↦ f (Z ω)] with hc
    have hae : (fun ω ↦ f (Z ω)) =ᵐ[μ] fun _ ↦ c :=
      ae_eq_integral_of_variance_eq_zero hmem h0
    have hnull : μ {ω | f (Z ω) ≠ c} = 0 := by
      rw [← ae_iff]
      exact hae
    have hext : ∀ P : Ω → Prop, 0 < μ {ω | P ω} → ∃ ω, P ω ∧ f (Z ω) = c := by
      intro P hpos
      refine Classical.byContradiction fun hno ↦ hpos.ne ?_
      have hle : μ {ω | P ω} ≤ μ {ω | f (Z ω) ≠ c} :=
        measure_mono (by
          intro ω hω
          by_cases hQ : f (Z ω) = c
          · exact absurd (⟨ω, hω, hQ⟩ : ∃ ω', P ω' ∧ f (Z ω') = c) hno
          · exact hQ)
      rw [hnull] at hle
      exact (le_antisymm (b := (0 : ℝ≥0∞)) hle zero_le).symm
    obtain ⟨hp1, hp2⟩ := gaussian_tails_pos (W := Z) hZ 0 1
    obtain ⟨ω₁, hω₁, hc1⟩ := hext (fun ω ↦ Z ω < 0) hp1
    obtain ⟨ω₂, hω₂, hc2⟩ := hext (fun ω ↦ 1 < Z ω) hp2
    have hmono : Monotone (fun z ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T z) :=
      monotone_discountedTerminal hS_0.le hσ.le
    have e1 : f (Z ω₁) ≤ f 0 := hmono (le_of_lt hω₁)
    have e2 : f 1 ≤ f (Z ω₂) := hmono (le_of_lt hω₂)
    rw [hc1] at e1
    rw [hc2] at e2
    linarith [discountedTerminal_lt_one (r := r) hS_0 hσ hT]
  exact lt_iff_le_and_ne.2
    ⟨variance_nonneg _ _, Ne.symm hne⟩

/-- **The put payoff is not degenerate**: its variance under the standard-normal
draw is positive. The strike-defining points: the draw where the terminal is
`K/2` (payoff `e^{-rT}·K/2`) and the draw where it is `K` (payoff zero). -/
theorem bs_payoff_variance_pos (hS_0 : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) (hT : 0 < T)
    (hZ : HasLaw Z (gaussianReal 0 1) μ) :
    0 < Var[fun ω ↦ payoff S_0 K r σ T (Z ω); μ] := by
  have hν0 : 0 < σ * Real.sqrt T := mul_pos hσ (Real.sqrt_pos.mpr hT)
  set a : ℝ := (Real.log (K / (2 * S_0)) - (r - σ ^ 2 / 2) * T) / (σ * Real.sqrt T)
  set b : ℝ := (Real.log (K / S_0) - (r - σ ^ 2 / 2) * T) / (σ * Real.sqrt T)
  have hexpa : Real.exp ((r - σ ^ 2 / 2) * T
        + (Real.log (K / (2 * S_0)) - (r - σ ^ 2 / 2) * T))
      = Real.exp (Real.log (K / (2 * S_0))) := by
    congr 1
    ring
  have hSa : bsTerminal S_0 r σ T a = K / 2 := by
    unfold bsTerminal a
    rw [mul_div_cancel₀ _ hν0.ne', hexpa, Real.exp_log (by positivity)]
    field_simp
  have hexpb : Real.exp ((r - σ ^ 2 / 2) * T
        + (Real.log (K / S_0) - (r - σ ^ 2 / 2) * T))
      = Real.exp (Real.log (K / S_0)) := by
    congr 1
    ring
  have hSb : bsTerminal S_0 r σ T b = K := by
    unfold bsTerminal b
    rw [mul_div_cancel₀ _ hν0.ne', hexpb, Real.exp_log (by positivity)]
    field_simp
  have hK2 : (2 : ℝ) * (K / 2) = K := by ring
  have hpayoffa : payoff S_0 K r σ T a = Real.exp (-r * T) * (K / 2) := by
    unfold payoff
    rw [hSa, max_eq_left (by linarith [hK2])]
    ring
  have hpayoffb : payoff S_0 K r σ T b = 0 := by
    unfold payoff
    rw [hSb, max_eq_right (by linarith), mul_zero]
  have hne : Var[fun ω ↦ payoff S_0 K r σ T (Z ω); μ] ≠ 0 := by
    intro h0
    have hmem : MemLp (fun ω ↦ payoff S_0 K r σ T (Z ω)) 2 μ :=
      memLp2_payoff ⟨⟨hS_0, hσ, hT, hZ⟩, hK⟩
    have hae : (fun ω ↦ payoff S_0 K r σ T (Z ω)) =ᵐ[μ]
        fun _ ↦ μ[fun ω ↦ payoff S_0 K r σ T (Z ω)] :=
      ae_eq_integral_of_variance_eq_zero hmem h0
    have hnull : μ {ω | payoff S_0 K r σ T (Z ω)
        ≠ μ[fun ω ↦ payoff S_0 K r σ T (Z ω)]} = 0 := by
      rw [← ae_iff]
      exact hae
    set q : Ω → Prop := fun ω ↦ payoff S_0 K r σ T (Z ω)
        ≠ μ[fun ω ↦ payoff S_0 K r σ T (Z ω)]
    have hext : ∀ P : Ω → Prop, 0 < μ {ω | P ω} → ∃ ω, P ω ∧ ¬q ω := by
      intro P hpos
      refine Classical.byContradiction fun hno ↦ hpos.ne ?_
      have hle : μ {ω | P ω} ≤ μ {ω | q ω} :=
        measure_mono (by
          intro ω hω
          by_cases hQ : q ω
          · exact hQ
          · exact absurd (⟨ω, hω, hQ⟩ : ∃ ω', P ω' ∧ ¬q ω') hno)
      rw [hnull] at hle
      exact (le_antisymm (b := (0 : ℝ≥0∞)) hle zero_le).symm
    obtain ⟨hp1, hp2⟩ := gaussian_tails_pos (W := Z) hZ a b
    obtain ⟨ω₁, hω₁, hc1⟩ := hext (fun ω ↦ Z ω < a) hp1
    obtain ⟨ω₂, hω₂, hc2⟩ := hext (fun ω ↦ b < Z ω) hp2
    have hanti : Antitone (payoff S_0 K r σ T) :=
      antitone_payoff r hS_0.le hσ.le
    have e1 : payoff S_0 K r σ T a ≤ payoff S_0 K r σ T (Z ω₁) :=
      hanti (le_of_lt hω₁)
    have e2 : payoff S_0 K r σ T (Z ω₂) ≤ payoff S_0 K r σ T b :=
      hanti (le_of_lt hω₂)
    rw [hpayoffa] at e1
    rw [hpayoffb] at e2
    rw [not_not.mp hc1] at e1
    rw [not_not.mp hc2] at e2
    have hv : 0 < Real.exp (-r * T) * (K / 2) :=
      mul_pos (Real.exp_pos _) (by positivity)
    linarith
  exact lt_iff_le_and_ne.2
    ⟨variance_nonneg _ _, Ne.symm hne⟩

end Positivity

section BlackScholes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : ℕ → Ω → ℝ} {S_0 K r σ T : ℝ}

/-- **The variance theorems' hypotheses hold for the put with the discounted
terminal as control**: both payoffs are in `L²` and both variances are positive,
so `cv_variance_min` and `cv_variance_optimal_one_minus_rho_sq` apply to this
pair as they stand. -/
theorem bs_cv_variance_hypotheses (h : BSCallHyp μ S_0 K r σ T (Z 0)) :
    MemLp (fun ω ↦ payoff S_0 K r σ T (Z 0 ω)) 2 μ
      ∧ MemLp (fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z 0 ω)) 2 μ
      ∧ 0 < Var[fun ω ↦ payoff S_0 K r σ T (Z 0 ω); μ]
      ∧ 0 < Var[fun ω ↦ Real.exp (-r * T) * bsTerminal S_0 r σ T (Z 0 ω); μ] :=
  ⟨memLp2_payoff h, (memLp_two_bsTerminal h.Z_law S_0 r σ T).const_mul (Real.exp (-r * T)),
    bs_payoff_variance_pos h.S_0_pos h.K_pos h.σ_pos h.T_pos h.Z_law,
    bs_terminal_variance_pos h.S_0_pos h.σ_pos h.T_pos h.Z_law⟩

/-- **The limit is the market's own price of the put**: the closed `Φ`-form the
variance-reduced estimators converge to is the Black-Scholes market's price of the
European put contract under the constant-Girsanov pricing measure — the pricing
functional itself, evaluated at the put
(`Contracts.BlackScholes.price_europeanPut_constGirsanovMeasure`). -/
theorem bsP_eq_marketPrice_put {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hW : ProbabilityTheory.IsPreBrownianReal W μ) (hWmeas : ∀ t : ℝ≥0, Measurable (W t))
    {S_0 m r σ K : ℝ} {T H : ℝ≥0} (hTH : T ≤ H) (hS_0 : 0 < S_0) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) :
    (Contracts.BlackScholes.market μ hWmeas S_0 m r σ).price
        (Contracts.BlackScholes.constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (Contracts.europeanPut K T)
      = bsP K r σ S_0 T := by
  rw [Contracts.BlackScholes.price_europeanPut_constGirsanovMeasure hW hWmeas hTH
    hS_0 hK hσ hT]
  simp [bsP, neg_mul]

end BlackScholes

end MathFin.MonteCarlo
