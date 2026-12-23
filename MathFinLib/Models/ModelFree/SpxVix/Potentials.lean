/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.Calibration.Potentials
public import MathFinLib.Pricing.FTAP.Semistatic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import MathFinLib.Probability.Analysis.PrescribedMean
import MathFinLib.Probability.Martingales.MartingaleFrozen
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Probability.ConditionalExpectation

/-!
# Joint SPX/VIX calibration: Schrödinger potentials

The index is `X` at a first date and `Y` at a second date, `τ` later, and `V` is the VIX, seen
together with `X`. Rates are zero. The option smiles fix the laws `μ`, `θ`, `ν` of `X`, `V`, `Y`.
A joint law `Q` is *calibrated* if it has these marginals and

  `E_Q[Y | X, V] = X`,   `E_Q[-(2/τ) log (Y / X) | X, V] = V²`.

Among the calibrated laws one looks for the law of least entropy relative to a reference law `R`,
and for *Schrödinger potentials*: functions `f`, `g`, `h`, `Δ`, `Γ` with

  `dQ/dR = exp (f(X) + g(V) + h(Y) + Δ(X, V) (Y - X) + Γ(X, V) (-(2/τ) log (Y / X) - V²))`.

They are a semistatic portfolio: options on the index at both dates and on the VIX, and at the first
date a position in the index and one in the log contract. This entropy problem is Guyon's approach
to the joint calibration. The question whether the potentials exist and can be used as a hedge, for
smiles with a continuum of strikes, is posed by Nutz and Wiesel.

The two conditional means are one condition in the plane: with `ℓ y = -(2/τ) log y` they say that
`T(Y) = (Y, ℓ Y)` has conditional mean `S(X, V) = (X, ℓ X + V²)`. So the results are those of
`Pricing/Calibration/Potentials.lean` for this problem.

*A test on the three smiles.* Let `X` and `Y` have the same mean and let the mean of `V²` be the
price of the variance swap; both are necessary for calibration. Two bounded functions `ψ₁`, `ψ₂` of
the later index level are *calibrating weights* if they pass a list of moment conditions for the law
of `Y` and if a density that is linear in `X`, `log X` and `V²` stays positive
(`IsCalibratingWeight`). This density then defines a calibrated law that is equivalent to `μ ⊗ θ ⊗
ν`. If `μ ⊗ θ ⊗ ν` has finite entropy relative to `R`, the law of least entropy exists and has
potentials, `f`, `g` and `h` are integrable, and so is the whole gain from `Δ` and `Γ`. Every law of
`Y` that is not carried by two points has such weights, and they serve all laws of `X` and `V` with
the right means and a small enough spread.

*Without a small spread.* If a calibrated law is known in another way, the hypothesis that
`S(X, V)` stays away from the boundary of the *body*, the interior of the convex hull of the support
of `T(Y)`, follows from bounds on the smiles, because the curve `T` is strictly convex and `S(x, v)`
lies `v²` above it. Let `S(X, V)` be in the body almost surely.

* For `v` strictly between the ends of the support of `θ`, `S(x, v)` is strictly between two points
  of the closed hull on a vertical line, and the hull has points on both sides of this line.
* At the lower end, `S(x, v)` can only be on the boundary if `x` is in a gap `(c, d)` of the support
  of the law of `Y` and `S(x, v)` is on the chord from `T(c)` to `T(d)`. By strict convexity this
  happens for at most two `x` in each gap.
* At the upper end, the chord between `S(a, v)` and `S(b, v)` passes above `S(x, v)`, for
  `a < x < b`.

## The preprint of Liu

The first public written account of an answer to the question of Nutz and Wiesel is Zhouding Liu's
preprint (2026), public since 21 December 2026. The Lean proof here, by axknxla, is later and
independent. The preprint states the following.

* Lemma 2.1 gives measurable potentials if some calibrated law of finite entropy is equivalent to
  `μ ⊗ θ ⊗ ν`, for every `R` equivalent to this product. In `potentials_tfae` it is enough that `R`
  has the null sets of some product measure.

In all other theorems `R` has a density between two positive constants with respect to
`μ ⊗ θ ⊗ ν`, up to integrable factors of the marginals (section 8.1), and `X` stays in a compact
interval of positive numbers.

* Theorem 1.1 is a test on compact smiles. With `ψ(y) = Σ⁻¹ (T(y) - b)`, where `b` and `Σ` are the
  mean and the covariance of `T(Y)`, its density is the one of `IsCalibratingWeight`, and its
  condition (1.5) gives the lower bound. The potentials are then bounded.
* Theorem 3.1 has an exact criterion on the smiles if `S(X, V)` stays in the interior of the body:
  strict inequalities for convex functions. `Y` may be unbounded, `f`, `g`, `Δ`, `Γ` are bounded,
  and the gain from `Δ` and the gain from `Γ` are integrable one by one.
* Theorems 4.1, 5.1 and 6.1 let `V` approach zero. `Y` has a density between two positive constants
  on a compact interval, and `X` a bounded density on a compact part of its interior. The two gains
  are then integrable one by one, under every calibrated law of finite entropy, exactly if `1/V` has
  a mean. `Δ` and `Γ` are integrable under the law of least entropy exactly if `1/V²` has a mean.

The theorems on integrability here ask less of `R`: the null sets of a product measure, and a finite
entropy of `μ ⊗ θ ⊗ ν` relative to `R`. And `integrable_potentials` does not ask that `S(X, V)`
stays in a compact subset of the interior of the body; its own hypotheses are listed below. The
conclusions here are weaker: `f`, `g`, `h` are integrable and not claimed to be bounded.

## What is and what is not proved

All results are for a reference law `R` with the null sets of a product measure.

* `IsCalibratingWeight.integrable_potentials` has conditions on the three smiles only, and the
  condition that `μ ⊗ θ ⊗ ν` has finite entropy relative to `R`. The test is only sufficient. It
  holds only if `X` stays in a compact interval of positive numbers and `V` is bounded. How large
  the spread of `X` and `V` may be depends on the law of `Y`, and no number is given.
* `potentials_tfae`: potentials exist exactly if some calibrated law of finite entropy charges every
  event that `μ ⊗ θ ⊗ ν` charges. This is not a condition on the smiles. The step from such a law to
  potentials is the content; the converse is immediate.
* `integrable_potentials` assumes this necessary condition, and in addition that the laws of `X` and
  `V` have no atoms and live on compact intervals of positive numbers, that `Y` exceeds with
  positive probability a level that `X` does not exceed, and that `μ ⊗ θ ⊗ ν` has finite entropy
  relative to `R`.

The integrability is that of `f`, `g`, `h` and of the whole gain from `Δ` and `Γ`, not that of the
two parts of this gain, for which Theorem 6.1 of Liu has a criterion. The module
`Models/ModelFree/SpxVix/Counterexamples.lean` shows that there may be no such calibrated law for
smiles with densities on compact intervals, and that `h` can fail to be integrable if `X` is
unbounded.

## Main definitions

* `SpxVix.IsSmile`: the standing assumptions on the three laws.
* `SpxVix.calibratedLaws`, `SpxVix.dynamicGain`, `SpxVix.payoff`, `SpxVix.IsPotential`,
  `SpxVix.dualValues`: calibrated laws, gains, portfolios, potentials and the dual problem in the
  variables of SPX and VIX.
* `SpxVix.IsCalibratingWeight`: the test on the three smiles.
* `SpxVix.problem`: the SPX/VIX problem as a `CalibrationProblem` in the plane.
* `SpxVix.dates`, `SpxVix.index`: the information and the index at the two dates, as a filtration
  and a process.

## Main results

* `SpxVix.existsUnique_isMinEntropy`: the calibrated law of least entropy.
* `SpxVix.potentials_tfae`, `SpxVix.IsPotential.unique`: when potentials exist, and that they are
  unique up to a trade in cash, index and log contract.
* `SpxVix.IsCalibratingWeight.integrable_potentials`: if the three smiles pass the test, the law of
  least entropy exists and has potentials, the static potentials are integrable, the dynamic gain
  has conditional mean zero, and the potentials solve the dual problem.
* `SpxVix.exists_isCalibratingWeight`: smiles of `X` and `V` with the right means and a small spread
  pass the test.
* `SpxVix.integrable_potentials`: the same conclusions if a calibrated law is given that charges all
  that `μ ⊗ θ ⊗ ν` charges.
* `SpxVix.IsCalibratingWeight.exists_mem_calibratedLaws`: such a law from the test.
* `SpxVix.forward_and_varianceSwap_of_mem`, `SpxVix.IsCalibratingWeight.exists_ae_mem_Icc`: the
  means are necessary for calibration, and what else the test implies.
* `SpxVix.calibratedLaws_eq`, `SpxVix.isPotential_iff`, `SpxVix.dualValues_eq`,
  `SpxVix.isCalibratingWeight_iff`: the problem in the plane has the same calibrated laws,
  potentials, dual values and calibrating weights.
* `SpxVix.isInteriorX_and_isInteriorV`, `SpxVix.exists_ae_le_and_measure_Ioi_pos`: the hypotheses of
  the general integrability theorem from bounds on the smiles.
* `SpxVix.integral_log_lt_log_integral`: the log contract has a positive price above the forward.
* `SpxVix.mem_calibratedLaws_iff_of_equiv`: the calibrated laws that are equivalent to a law `P`, in
  terms of `calibratedMartingaleMeasures`.
* `SpxVix.ae_eq_integral_of_prod_mem_calibratedLaws`: the product of the marginals is not calibrated
  if `X` is random.

## Relative entropy

`klDiv Q R` of Mathlib, with values in `[0, ∞]`. For probability measures it is `∫ log (dQ/dR) dQ`
if `Q ≪ R` and this integral exists as a finite number, and `∞` otherwise.

## References

* [M. Nutz and J. Wiesel, *On the martingale Schrödinger bridge between two
  distributions*][NutzWiesel2024]
* [Z. Liu, *Integrable potentials for joint SPX and VIX calibration*][Liu2026SpxVix],
  preprint
* [J. Guyon, *The joint S&P 500/VIX smile calibration puzzle solved*][Guyon2020]
* [J. Guyon, *Dispersion-constrained martingale Schrödinger problems and the exact joint S&P 500/VIX
  smile calibration puzzle*][Guyon2024]
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger bridges and optimal semistatic
  portfolios*][NutzWieselZhao2023]
* [I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*][Csiszar1975], for the law of least entropy
* [Chen, Xu and Zhang, arXiv 2611.08743][ChenXuZhang2026], Lemma A.3 and Proposition 3.6: potentials
  for a martingale with two marginals
* [Carlier, Malamut and Sylvestre, arXiv 2511.16211][CarlierMalamutSylvestre2026]: dual attainment
  for moment constraints and compact supports

## Tags

SPX, VIX, joint calibration, Schrödinger potentials, log contract, dispersion constraint,
semistatic hedging, MSC 91G20, MSC 94A17, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal

namespace MathFinLib.SpxVix

/-! ### The problem in the variables of SPX and VIX -/

section Setting

/-- The index at the first date. -/
def X (ω : (ℝ × ℝ) × ℝ) : ℝ := ω.1.1

/-- The VIX at the first date. -/
def V (ω : (ℝ × ℝ) × ℝ) : ℝ := ω.1.2

/-- The index at the second date. -/
def Y (ω : (ℝ × ℝ) × ℝ) : ℝ := ω.2

/-- What is known at the first date: the σ-algebra generated by `(X, V)`. -/
@[instance_reducible]
def info : MeasurableSpace ((ℝ × ℝ) × ℝ) := MeasurableSpace.comap Prod.fst inferInstance

/-- The standing assumptions on the three smiles: index levels are positive, the VIX is not
negative, `X`, `log X`, `V²`, `Y` and `log Y` have a mean, and no two points carry the law of
`Y`. -/
structure IsSmile (μ θ ν : Measure ℝ) : Prop where
  pos_X : ∀ᵐ x ∂μ, 0 < x
  nonneg_V : ∀ᵐ v ∂θ, 0 ≤ v
  pos_Y : ∀ᵐ y ∂ν, 0 < y
  integrable_X : Integrable (fun x ↦ x) μ
  integrable_log_X : Integrable Real.log μ
  integrable_sq_V : Integrable (fun v ↦ v ^ 2) θ
  integrable_Y : Integrable (fun y ↦ y) ν
  integrable_log_Y : Integrable Real.log ν
  three_points : ∀ y₁ y₂ : ℝ, ν {y₁, y₂} < 1

variable (τ : ℝ) (μ θ ν : Measure ℝ)

/-- The laws of `(X, V, Y)` that are calibrated to the smiles `μ`, `θ`, `ν` and satisfy
`E[Y | X, V] = X` and `E[-(2/τ) log (Y / X) | X, V] = V²`. Mathlib gives the value `0` to the
conditional mean of a function that is not integrable; under `IsSmile` both functions are. The model
is `τ > 0` with positive index levels. Outside of it the formula has a value and no meaning:
`2 / τ` is `0` for `τ = 0`, and `Real.log y` is `log |y|` for `y < 0` and `0` for `y = 0`. -/
noncomputable def calibratedLaws : Set (Measure ((ℝ × ℝ) × ℝ)) :=
  {Q | IsCoupling μ θ ν Q ∧ Q[Y | info] =ᵐ[Q] X ∧
    Q[fun ω ↦ -(2 / τ) * Real.log (Y ω / X ω) | info] =ᵐ[Q] fun ω ↦ V ω ^ 2}

/-- The gain of `Δ(X, V)` units of the index and `Γ(X, V)` log contracts that are held from the
first date to the second. -/
noncomputable def dynamicGain (Δ Γ : ℝ × ℝ → ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  Δ (X ω, V ω) * (Y ω - X ω) +
    Γ (X ω, V ω) * (-(2 / τ) * Real.log (Y ω / X ω) - V ω ^ 2)

/-- The payoff of the semistatic portfolio `(f, g, h, Δ, Γ)`. -/
noncomputable def payoff (f g h : ℝ → ℝ) (Δ Γ : ℝ × ℝ → ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  f (X ω) + g (V ω) + h (Y ω) + dynamicGain τ Δ Γ ω

/-- `(f, g, h, Δ, Γ)` are *Schrödinger potentials* of `Q` relative to `R`: measurable functions with
`dQ/dR = exp (f(X) + g(V) + h(Y) + Δ(X, V) (Y - X) + Γ(X, V) (-(2/τ) log (Y / X) - V²))`,
almost surely for `μ ⊗ θ ⊗ ν`. See `CalibrationProblem.IsPotential`. -/
structure IsPotential (R Q : Measure ((ℝ × ℝ) × ℝ)) (f g h : ℝ → ℝ) (Δ Γ : ℝ × ℝ → ℝ) :
    Prop where
  measurable_f : Measurable f
  measurable_g : Measurable g
  measurable_h : Measurable h
  measurable_Δ : Measurable Δ
  measurable_Γ : Measurable Γ
  rnDeriv_eq : Q.rnDeriv R =ᵐ[(μ.prod θ).prod ν] fun ω ↦
    ENNReal.ofReal (Real.exp (payoff τ f g h Δ Γ ω))

/-- The values of the dual problem: `∫ f dμ + ∫ g dθ + ∫ h dν - log ∫ exp (payoff) dR` for
integrable static payoffs and holdings `Δ`, `Γ` whose total gain is integrable under `Q`. Nutz and
Wiesel ask for an integrable gain under every calibrated law of finite entropy, so this set is
larger and its largest value a stronger statement. -/
noncomputable def dualValues (R Q : Measure ((ℝ × ℝ) × ℝ)) : Set ℝ :=
  {c | ∃ (f g h : ℝ → ℝ) (Δ Γ : ℝ × ℝ → ℝ), Measurable Δ ∧ Measurable Γ ∧
    Integrable f μ ∧ Integrable g θ ∧ Integrable h ν ∧ Integrable (dynamicGain τ Δ Γ) Q ∧
    Integrable (fun ω ↦ Real.exp (payoff τ f g h Δ Γ ω)) R ∧
    c = ∫ x, f x ∂μ + ∫ v, g v ∂θ + ∫ y, h y ∂ν
      - Real.log (∫ ω, Real.exp (payoff τ f g h Δ Γ ω) ∂R)}

/-- `ψ₁`, `ψ₂` are *calibrating weights* of the smiles `μ`, `θ`, `ν`, with margin `δ > 0`. With
`m₁` and `m₂` for the means of `Y` and of `-(2/τ) log Y` this says:

* `X` and `Y` have the same mean, and the mean of `V²` is the price of the variance swap,
  `-(2/τ) (E[log Y] - E[log X])`;
* `ψ₁(Y)` and `ψ₂(Y)` are bounded, with mean zero; the products of `ψ₁(Y)` with `Y` and with
  `-(2/τ) log Y` have the means `1` and `0`, those of `ψ₂(Y)` the means `0` and `1`;
* `1 + (x - m₁) ψ₁(y) + (-(2/τ) log x + v² - m₂) ψ₂(y) ≥ δ` for almost all `x`, `v`, `y`, taken
  independently of each other.

All of these are conditions on the three laws, and none asks for a joint law. The density in the
last line defines a calibrated law, see `CalibrationProblem.weightedLaw`. The first condition is
necessary for calibration (`forward_and_varianceSwap_of_mem`). The others are sufficient and not
necessary: for `τ > 0` they hold only if `X` stays in a compact interval of positive numbers and `V`
is bounded (`IsCalibratingWeight.exists_ae_mem_Icc`). For `τ = 0` the conditions cannot hold, so the
theorems that assume them need no hypothesis on `τ`.

This is the general form of the test in Theorem 1.1 of Liu (2026). There the smiles are compact and
`(ψ₁, ψ₂) = Σ⁻¹ (T(Y) - b)`, where `T(Y) = (Y, -(2/τ) log Y)` has the mean `b` and the covariance
`Σ`. The density is the same, and condition (1.5) there gives the lower bound. -/
structure IsCalibratingWeight (ψ₁ ψ₂ : ℝ → ℝ) (δ : ℝ) : Prop where
  forward : ∫ x, x ∂μ = ∫ y, y ∂ν
  varianceSwap : ∫ v, v ^ 2 ∂θ = -(2 / τ) * (∫ y, Real.log y ∂ν - ∫ x, Real.log x ∂μ)
  measurable_ψ₁ : Measurable ψ₁
  measurable_ψ₂ : Measurable ψ₂
  bounded_ψ₁ : ∃ K, ∀ y, |ψ₁ y| ≤ K
  bounded_ψ₂ : ∃ K, ∀ y, |ψ₂ y| ≤ K
  integral_ψ₁ : ∫ y, ψ₁ y ∂ν = 0
  integral_ψ₂ : ∫ y, ψ₂ y ∂ν = 0
  integral_ψ₁_mul : ∫ y, ψ₁ y * y ∂ν = 1
  integral_ψ₂_mul : ∫ y, ψ₂ y * y ∂ν = 0
  integral_ψ₁_mul_log : ∫ y, ψ₁ y * Real.log y ∂ν = 0
  integral_ψ₂_mul_log : ∫ y, ψ₂ y * (-(2 / τ) * Real.log y) ∂ν = 1
  pos : 0 < δ
  le_density : ∀ᵐ ω ∂(μ.prod θ).prod ν, δ ≤ 1 + (X ω - ∫ y, y ∂ν) * ψ₁ (Y ω) +
    (-(2 / τ) * Real.log (X ω) + V ω ^ 2 - -(2 / τ) * ∫ y, Real.log y ∂ν) * ψ₂ (Y ω)

/-- The curve `T(y) = (y, -(2/τ) log y)`, for `τ > 0` and `y > 0`. Lean also gives it values
elsewhere, with `log |y|` for `y < 0`, `log 0 = 0` and `2 / 0 = 0`; `IsSmile` excludes `y ≤ 0`. -/
noncomputable def curve (y : ℝ) : ℝ × ℝ := (y, -(2 / τ) * Real.log y)

@[fun_prop]
theorem measurable_curve : Measurable (curve τ) := by unfold curve; fun_prop

variable {μ θ ν}

/-- The SPX/VIX problem as a calibration problem in the plane: `T(Y) = (Y, -(2/τ) log Y)` has
conditional mean `S(X, V) = (X, -(2/τ) log X + V²)`. -/
noncomputable def problem [IsProbabilityMeasure μ] [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] (hm : IsSmile μ θ ν) : CalibrationProblem ℝ ℝ ℝ (ℝ × ℝ) where
  μ := μ
  θ := θ
  ν := ν
  s₁ := curve τ
  s₂ v := (0, v ^ 2)
  T := curve τ
  measurable_s₁ := by fun_prop
  measurable_s₂ := by fun_prop
  measurable_T := by fun_prop
  integrable_s₁ := hm.integrable_X.prodMk (hm.integrable_log_X.const_mul _)
  integrable_s₂ := (integrable_zero _ _ _).prodMk hm.integrable_sq_V
  integrable_T := hm.integrable_Y.prodMk (hm.integrable_log_Y.const_mul _)

section Problem

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
  (hm : IsSmile μ θ ν)

@[simp] theorem problem_μ : (problem τ hm).μ = μ := rfl

@[simp] theorem problem_θ : (problem τ hm).θ = θ := rfl

@[simp] theorem problem_ν : (problem τ hm).ν = ν := rfl

@[simp] theorem problem_s₁ : (problem τ hm).s₁ = curve τ := rfl

@[simp] theorem problem_s₂ (v : ℝ) : (problem τ hm).s₂ v = (0, v ^ 2) := rfl

@[simp] theorem problem_T : (problem τ hm).T = curve τ := rfl

end Problem

/-- The conditional mean `S(x, v) = (x, -(2/τ) log x + v²)` of `(Y, -(2/τ) log Y)`. -/
noncomputable def meanPoint (τ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := curve τ z.1 + (0, z.2 ^ 2)

@[fun_prop]
theorem measurable_meanPoint (τ : ℝ) : Measurable (meanPoint τ) := by
  unfold meanPoint curve; fun_prop

end Setting

/-! ### The calibrated martingale measures of the library -/

section Dates

variable {τ : ℝ} {μ θ ν : Measure ℝ}

/-- The information at the two dates as a filtration: `(X, V)` at date `0`, everything later. -/
def dates : Filtration ℕ (inferInstance : MeasurableSpace ((ℝ × ℝ) × ℝ)) where
  seq n := if n = 0 then info else inferInstance
  mono' a b hab := by
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact measurable_fst.comap_le
    · exact absurd (Nat.le_zero.1 (hb ▸ hab)) ha
    · exact le_rfl
  le' n := by
    split_ifs
    · exact measurable_fst.comap_le
    · exact le_rfl

/-- The index at the two dates as a process: `X` at date `0` and `Y` later. -/
def index (n : ℕ) : (ℝ × ℝ) × ℝ → ℝ := if n = 0 then X else Y

/-- **Calibrated laws and calibrated martingale measures.** Among the laws with the null sets of
`P`, those calibrated to the smiles of SPX and VIX are the measures that
`calibratedMartingaleMeasures` contains for the index and the law `ν` and that also give `X` and `V`
their laws and satisfy the condition on the log contract. The equivalence to `P` is part of the
definition of `calibratedMartingaleMeasures`. It is not part of `calibratedLaws`, because the law of
least entropy need not have it. -/
theorem mem_calibratedLaws_iff_of_equiv [IsProbabilityMeasure ν] (hm : IsSmile μ θ ν)
    {P Q : Measure ((ℝ × ℝ) × ℝ)} (hQP : Q ≪ P) (hPQ : P ≪ Q) :
    Q ∈ calibratedLaws τ μ θ ν ↔ Q ∈ calibratedMartingaleMeasures dates P index ν ∧
      Q.map X = μ ∧ Q.map V = θ ∧
      Q[fun ω ↦ -(2 / τ) * Real.log (Y ω / X ω) | info] =ᵐ[Q] fun ω ↦ V ω ^ 2 := by
  refine ⟨fun ⟨hQ, hY, hV⟩ ↦ ?_, fun ⟨⟨hE, hY⟩, hX, hV, hVIX⟩ ↦
    ⟨⟨hX, hV, hY⟩, hE.condExp_eq zero_le_one le_rfl, hVIX⟩⟩
  have := hQ.isProbabilityMeasure
  have hXi : Integrable X Q := hQ.integrable_X hm.integrable_X
  have hYi : Integrable Y Q := hQ.integrable_Y hm.integrable_Y
  have hXm : StronglyMeasurable[info] X :=
    (measurable_fst.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hYm : StronglyMeasurable Y := measurable_snd.stronglyMeasurable
  refine ⟨⟨⟨⟨inferInstance, hQP, hPQ⟩, martingale_min_iff.2 ⟨fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun s t hst ht ↦ ?_⟩⟩, hQ.map_Y⟩, hQ.map_X, hQ.map_V, hV⟩ <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl
  · exact hXm
  · exact hYm
  · exact hXi
  · exact hYi
  · obtain rfl := Nat.le_zero.1 hst
    exact (condExp_of_stronglyMeasurable measurable_fst.comap_le hXm hXi).symm.eventuallyEq
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hst with rfl | rfl
    · exact hY.symm
    · exact (condExp_of_stronglyMeasurable le_rfl hYm hYi).symm.eventuallyEq

end Dates

/-- If a law under which `X`, `V` and `Y` are independent is calibrated, the index does not move at
the first date: `X` is almost surely the mean of `Y`. -/
theorem ae_eq_integral_of_prod_mem_calibratedLaws {τ : ℝ} {μ θ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    (h : (μ.prod θ).prod ν ∈ calibratedLaws τ μ θ ν) : ∀ᵐ x ∂μ, x = ∫ y, y ∂ν := by
  have hind : Indep (MeasurableSpace.comap Y inferInstance) info ((μ.prod θ).prod ν) :=
    (indepFun_prod (μ := μ.prod θ) (ν := ν) (X := id) (Y := id) measurable_id measurable_id).symm
  have hcond := condExp_indep_eq measurable_snd.comap_le measurable_fst.comap_le
    (comap_measurable Y).stronglyMeasurable hind
  have hQ := isCoupling_prod μ θ ν
  rw [← hQ.map_X]
  refine (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 ?_
  filter_upwards [h.2.1, hcond] with ω h₁ h₂
  exact h₁.symm.trans (h₂.trans (hQ.integral_Y (k := fun y ↦ y) aestronglyMeasurable_id))

/-! ### The problem in the plane -/

section Smiles

/-- Two real functions `Δ`, `Γ` as one function with values in the functionals on the plane. For a
dynamic position these are the holdings in the index and in the log contract at `z = (x, v)`. -/
noncomputable def holding {α : Type*} (Δ Γ : α → ℝ) (z : α) : ℝ × ℝ →L[ℝ] ℝ :=
  Δ z • ContinuousLinearMap.fst ℝ ℝ ℝ + Γ z • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem holding_apply {α : Type*} (Δ Γ : α → ℝ) (z : α) (w : ℝ × ℝ) :
    holding Δ Γ z w = Δ z * w.1 + Γ z * w.2 := by simp [holding]

/-- `holding Δ Γ` is measurable exactly if `Δ` and `Γ` are. -/
theorem measurable_holding_iff {α : Type*} [MeasurableSpace α] {Δ Γ : α → ℝ} :
    Measurable (holding Δ Γ) ↔ Measurable Δ ∧ Measurable Γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.1.smul_const _).add (h.2.smul_const _)⟩
  have hev (w : ℝ × ℝ) : Measurable fun z ↦ holding Δ Γ z w :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.measurable.comp h
  exact ⟨by simpa [holding] using hev (1, 0), by simpa [holding] using hev (0, 1)⟩

/-- Every measurable function with values in the functionals on the plane is of this form. -/
theorem exists_eq_holding {α : Type*} [MeasurableSpace α] {p : α → ℝ × ℝ →L[ℝ] ℝ}
    (hp : Measurable p) :
    ∃ Δ Γ : α → ℝ, Measurable Δ ∧ Measurable Γ ∧ p = holding Δ Γ := by
  refine ⟨fun z ↦ p z (1, 0), fun z ↦ p z (0, 1),
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).continuous.measurable.comp hp,
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.measurable.comp hp,
    funext fun z ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  have h : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, holding_apply, smul_eq_mul, smul_eq_mul]
  ring

variable {τ : ℝ} {μ θ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure θ]
  [IsProbabilityMeasure ν] {Q R : Measure ((ℝ × ℝ) × ℝ)}

/-- The height of the curve is a strictly convex function of the index level. -/
theorem strictConvexOn_neg_mul_log (hτ : 0 < τ) :
    StrictConvexOn ℝ (Ioi 0) fun y ↦ -(2 / τ) * Real.log y := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h₁ := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have h₂ : 0 < 2 / τ := by positivity
  simp only [smul_eq_mul] at h₁ ⊢
  nlinarith

/-- The curve `(y, -(2/τ) log y)` meets each line in at most two points, so the law of `T(Y)` is not
carried by a line. -/
theorem nondegenerate_problem (hτ : 0 < τ) (hm : IsSmile μ θ ν) :
    (problem τ hm).Nondegenerate := by
  refine affine_eq_zero_of_strictConvexOn (u := fun y ↦ y) (strictConvexOn_neg_mul_log hτ)
    hm.pos_Y fun a b h ↦ ?_
  have h₁ : ν {a, b} = 1 := (mem_ae_iff_prob_eq_one (toFinite _).measurableSet).1 h
  exact (hm.three_points a b).ne h₁

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] [IsProbabilityMeasure ν] in
/-- Under a coupling the index levels are positive. -/
theorem ae_pos (hm : IsSmile μ θ ν) (hQ : IsCoupling μ θ ν Q) :
    ∀ᵐ ω ∂Q, 0 < X ω ∧ 0 < Y ω := by
  filter_upwards [hQ.measurePreserving_X.quasiMeasurePreserving.ae hm.pos_X,
    hQ.measurePreserving_Y.quasiMeasurePreserving.ae hm.pos_Y] with ω h₁ h₂ using ⟨h₁, h₂⟩

/-- `T(Y) - S(X, V)` in the variables of SPX and VIX. -/
theorem T_sub_S_ae_eq (hm : IsSmile μ θ ν) (hQ : IsCoupling μ θ ν Q) :
    (fun ω ↦ (problem τ hm).T ω.2 - (problem τ hm).S ω.1) =ᵐ[Q]
      fun ω ↦ (Y ω - X ω, -(2 / τ) * Real.log (Y ω / X ω) - V ω ^ 2) := by
  filter_upwards [ae_pos hm hQ] with ω hω
  rw [Real.log_div hω.2.ne' hω.1.ne']
  simp only [CalibrationProblem.S, problem_T, problem_s₁, problem_s₂, curve, X, Y, V,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, Prod.mk.injEq, true_and]
  ring

/-- The two ways to write the dynamic gain agree where `X` and `Y` are positive. -/
theorem dynamicGain_ae_eq (hm : IsSmile μ θ ν) (hQ : IsCoupling μ θ ν Q) (Δ Γ : ℝ × ℝ → ℝ) :
    dynamicGain τ Δ Γ =ᵐ[Q] (problem τ hm).gain (holding Δ Γ) := by
  filter_upwards [T_sub_S_ae_eq (τ := τ) hm hQ] with ω hω
  rw [CalibrationProblem.gain, hω, holding_apply]
  rfl

theorem payoff_ae_eq (hm : IsSmile μ θ ν) (hQ : IsCoupling μ θ ν Q) (f g h : ℝ → ℝ)
    (Δ Γ : ℝ × ℝ → ℝ) :
    payoff τ f g h Δ Γ =ᵐ[Q] (problem τ hm).payoff f g h (holding Δ Γ) := by
  filter_upwards [dynamicGain_ae_eq (τ := τ) hm hQ Δ Γ] with ω hω
  rw [payoff, hω]
  rfl

/-- The two notions of potentials agree. -/
theorem isPotential_iff (hm : IsSmile μ θ ν) {f g h : ℝ → ℝ} {Δ Γ : ℝ × ℝ → ℝ} :
    IsPotential τ μ θ ν R Q f g h Δ Γ ↔ (problem τ hm).IsPotential R Q f g h (holding Δ Γ) := by
  have he := payoff_ae_eq (τ := τ) hm (isCoupling_prod μ θ ν) f g h Δ Γ
  constructor
  · intro H
    refine ⟨H.measurable_f, H.measurable_g, H.measurable_h,
      measurable_holding_iff.2 ⟨H.measurable_Δ, H.measurable_Γ⟩, ?_⟩
    filter_upwards [H.rnDeriv_eq, he] with ω h₁ h₂
    rw [h₁, h₂]
  · intro H
    obtain ⟨hΔ, hΓ⟩ := measurable_holding_iff.1 H.measurable_p
    refine ⟨H.measurable_f, H.measurable_g, H.measurable_h, hΔ, hΓ, ?_⟩
    filter_upwards [H.rnDeriv_eq, he] with ω h₁ h₂
    rw [h₁, h₂]

/-- The two dual problems agree. -/
theorem dualValues_eq (hm : IsSmile μ θ ν) (hQ : IsCoupling μ θ ν Q)
    (hRP : R ≪ (μ.prod θ).prod ν) :
    dualValues τ μ θ ν R Q = (problem τ hm).dualValues R Q := by
  have hexp (f g h : ℝ → ℝ) (Δ Γ : ℝ × ℝ → ℝ) :
      (fun ω ↦ Real.exp (payoff τ f g h Δ Γ ω)) =ᵐ[R]
        fun ω ↦ Real.exp ((problem τ hm).payoff f g h (holding Δ Γ) ω) := by
    filter_upwards [hRP.ae_le (payoff_ae_eq hm (isCoupling_prod μ θ ν) f g h Δ Γ)] with ω hω
    rw [hω]
  ext c
  constructor
  · rintro ⟨f, g, h, Δ, Γ, hΔ, hΓ, hf, hg, hh, hi, he, rfl⟩
    refine ⟨f, g, h, holding Δ Γ, measurable_holding_iff.2 ⟨hΔ, hΓ⟩, hf, hg, hh,
      hi.congr (dynamicGain_ae_eq hm hQ Δ Γ), he.congr (hexp f g h Δ Γ), ?_⟩
    rw [integral_congr_ae (hexp f g h Δ Γ)]
    rfl
  · rintro ⟨f, g, h, p, hp, hf, hg, hh, hi, he, rfl⟩
    obtain ⟨Δ, Γ, hΔ, hΓ, rfl⟩ := exists_eq_holding hp
    refine ⟨f, g, h, Δ, Γ, hΔ, hΓ, hf, hg, hh, hi.congr (dynamicGain_ae_eq hm hQ Δ Γ).symm,
      he.congr (hexp f g h Δ Γ).symm, ?_⟩
    rw [integral_congr_ae (hexp f g h Δ Γ)]
    rfl

/-- The two conditional means of `Y` and of `-(2/τ) log (Y / X)` are one conditional mean in the
plane. -/
theorem calibratedLaws_eq (hm : IsSmile μ θ ν) :
    calibratedLaws τ μ θ ν = (problem τ hm).laws := by
  ext Q
  refine and_congr_right fun hQ ↦ ?_
  have := hQ.isProbabilityMeasure
  have hle : info ≤ (inferInstance : MeasurableSpace ((ℝ × ℝ) × ℝ)) := measurable_fst.comap_le
  have hX : Integrable X Q := hQ.integrable_X hm.integrable_X
  have hY : Integrable Y Q := hQ.integrable_Y hm.integrable_Y
  have hV : Integrable (fun ω ↦ V ω ^ 2) Q := hQ.integrable_V hm.integrable_sq_V
  have hL : Integrable (fun ω ↦ -(2 / τ) * Real.log (Y ω / X ω)) Q := by
    refine (((hQ.integrable_Y hm.integrable_log_Y).sub
      (hQ.integrable_X hm.integrable_log_X)).const_mul (-(2 / τ))).congr ?_
    filter_upwards [ae_pos hm hQ] with ω hω
    rw [Real.log_div hω.2.ne' hω.1.ne']
    rfl
  have hXm : StronglyMeasurable[info] X :=
    (measurable_fst.comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hVm : StronglyMeasurable[info] fun ω ↦ V ω ^ 2 :=
    ((measurable_snd.comp (comap_measurable Prod.fst)).pow_const 2).stronglyMeasurable
  -- a conditional mean is determined by the means on the events of `info`
  have key {φ ψ : (ℝ × ℝ) × ℝ → ℝ} (hφ : Integrable φ Q) (hψ : Integrable ψ Q)
      (hψm : StronglyMeasurable[info] ψ) : Q[φ | info] =ᵐ[Q] ψ ↔
        ∀ A : Set (ℝ × ℝ), MeasurableSet A → ∫ ω in Prod.fst ⁻¹' A, (φ ω - ψ ω) ∂Q = 0 := by
    constructor
    · intro h A hA
      have hA' : MeasurableSet[info] (Prod.fst ⁻¹' A : Set ((ℝ × ℝ) × ℝ)) := ⟨A, hA, rfl⟩
      rw [integral_sub hφ.integrableOn hψ.integrableOn, ← setIntegral_condExp hle hφ hA',
        setIntegral_congr_ae (hle _ hA') (h.mono fun ω hω _ ↦ hω), sub_self]
    · intro h
      refine (ae_eq_condExp_of_forall_setIntegral_eq hle hφ (fun _ _ _ ↦ hψ.integrableOn) ?_
        hψm.aestronglyMeasurable).symm
      rintro _ ⟨A, hA, rfl⟩ -
      have h₁ := h A hA
      rw [integral_sub hφ.integrableOn hψ.integrableOn, sub_eq_zero] at h₁
      exact h₁.symm
  rw [key hY hX hXm, key hL hV hVm, ← forall₂_and]
  refine forall₂_congr fun A hA ↦ ?_
  have h₁ : IntegrableOn (fun ω ↦ Y ω - X ω) (Prod.fst ⁻¹' A) Q := (hY.sub hX).integrableOn
  have h₂ : IntegrableOn (fun ω ↦ -(2 / τ) * Real.log (Y ω / X ω) - V ω ^ 2) (Prod.fst ⁻¹' A) Q :=
    (hL.sub hV).integrableOn
  rw [integral_congr_ae (ae_restrict_of_ae (T_sub_S_ae_eq (τ := τ) hm hQ)), integral_pair h₁ h₂,
    Prod.mk_eq_zero]

omit [IsProbabilityMeasure ν] in
/-- The mean of the curve is taken in each coordinate. -/
theorem integral_curve (h₁ : Integrable (fun y ↦ y) ν) (h₂ : Integrable Real.log ν) :
    ∫ y, curve τ y ∂ν = (∫ y, y ∂ν, -(2 / τ) * ∫ y, Real.log y ∂ν) :=
  (integral_pair h₁ (h₂.const_mul _)).trans (by rw [integral_const_mul])

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- `T(Y)` and `S(X, V)` have the same mean exactly if `X` and `Y` have the same mean and the mean
of `V²` is the price of the variance swap. -/
theorem integral_curve_eq_add_iff (hm : IsSmile μ θ ν) :
    ∫ y, curve τ y ∂ν = ∫ x, curve τ x ∂μ + ∫ v, ((0 : ℝ), v ^ 2) ∂θ ↔
      ∫ x, x ∂μ = ∫ y, y ∂ν ∧
        ∫ v, v ^ 2 ∂θ = -(2 / τ) * (∫ y, Real.log y ∂ν - ∫ x, Real.log x ∂μ) := by
  have h : ∫ v, ((0 : ℝ), v ^ 2) ∂θ = (0, ∫ v, v ^ 2 ∂θ) :=
    (integral_pair (integrable_const 0) hm.integrable_sq_V).trans (by simp)
  rw [integral_curve hm.integrable_Y hm.integrable_log_Y,
    integral_curve hm.integrable_X hm.integrable_log_X, h, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  refine and_congr eq_comm ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination -h

/-- The two notions of calibrating weights agree. -/
theorem isCalibratingWeight_iff (hm : IsSmile μ θ ν) {ψ₁ ψ₂ : ℝ → ℝ} {δ : ℝ} :
    IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ δ ↔
      (problem τ hm).IsCalibratingWeight (holding ψ₁ ψ₂) δ := by
  have hmean := integral_curve (τ := τ) hm.integrable_Y hm.integrable_log_Y
  -- the inequality
  have hD (ω : (ℝ × ℝ) × ℝ) : 1 + holding ψ₁ ψ₂ ω.2 ((problem τ hm).S ω.1 - ∫ y, curve τ y ∂ν) =
      1 + (X ω - ∫ y, y ∂ν) * ψ₁ (Y ω) +
        (-(2 / τ) * Real.log (X ω) + V ω ^ 2 - -(2 / τ) * ∫ y, Real.log y ∂ν) * ψ₂ (Y ω) := by
    rw [hmean, holding_apply]
    simp only [CalibrationProblem.S, problem_s₁, problem_s₂, curve, X, Y, V, Prod.mk_add_mk,
      Prod.mk_sub_mk, add_zero]
    ring
  -- the integrals
  have hI (h₁ : Measurable ψ₁) (h₂ : Measurable ψ₂) (hb₁ : ∃ K, ∀ y, |ψ₁ y| ≤ K)
      (hb₂ : ∃ K, ∀ y, |ψ₂ y| ≤ K) (e : ℝ × ℝ) :
      ∫ y, holding ψ₁ ψ₂ y e ∂ν = e.1 * ∫ y, ψ₁ y ∂ν + e.2 * ∫ y, ψ₂ y ∂ν ∧
      ∫ y, holding ψ₁ ψ₂ y e • curve τ y ∂ν =
        (e.1 * ∫ y, ψ₁ y * y ∂ν + e.2 * ∫ y, ψ₂ y * y ∂ν,
          e.1 * (-(2 / τ) * ∫ y, ψ₁ y * Real.log y ∂ν) +
            e.2 * ∫ y, ψ₂ y * (-(2 / τ) * Real.log y) ∂ν) := by
    obtain ⟨K₁, hK₁⟩ := hb₁
    obtain ⟨K₂, hK₂⟩ := hb₂
    have hi {k : ℝ → ℝ} (hk : Integrable k ν) :
        Integrable (fun y ↦ ψ₁ y * k y) ν ∧ Integrable (fun y ↦ ψ₂ y * k y) ν :=
      ⟨hk.bdd_mul h₁.aestronglyMeasurable (ae_of_all _ hK₁),
        hk.bdd_mul h₂.aestronglyMeasurable (ae_of_all _ hK₂)⟩
    have hi₁ : Integrable ψ₁ ν ∧ Integrable ψ₂ ν := by simpa using hi (integrable_const (1 : ℝ))
    have hi₂ := hi hm.integrable_Y
    have hi₃ := hi (hm.integrable_log_Y.const_mul (-(2 / τ)))
    constructor
    · simp_rw [holding_apply]
      rw [integral_add (hi₁.1.mul_const _) (hi₁.2.mul_const _), integral_mul_const,
        integral_mul_const, mul_comm, mul_comm (∫ y, ψ₂ y ∂ν)]
    · have h : (fun y ↦ holding ψ₁ ψ₂ y e • curve τ y) = fun y ↦
          (e.1 * (ψ₁ y * y) + e.2 * (ψ₂ y * y),
            e.1 * (ψ₁ y * (-(2 / τ) * Real.log y)) + e.2 * (ψ₂ y * (-(2 / τ) * Real.log y))) := by
        ext y <;> simp only [holding_apply, curve, Prod.smul_mk, smul_eq_mul] <;> ring
      have h₃ : ∫ y, (e.1 * (ψ₁ y * y) + e.2 * (ψ₂ y * y)) ∂ν =
          e.1 * ∫ y, ψ₁ y * y ∂ν + e.2 * ∫ y, ψ₂ y * y ∂ν := by
        rw [integral_add (hi₂.1.const_mul _) (hi₂.2.const_mul _), integral_const_mul,
          integral_const_mul]
      have h₄ : ∫ y, (e.1 * (ψ₁ y * (-(2 / τ) * Real.log y)) +
          e.2 * (ψ₂ y * (-(2 / τ) * Real.log y))) ∂ν =
          e.1 * (-(2 / τ) * ∫ y, ψ₁ y * Real.log y ∂ν) +
            e.2 * ∫ y, ψ₂ y * (-(2 / τ) * Real.log y) ∂ν := by
        rw [integral_add (hi₃.1.const_mul _) (hi₃.2.const_mul _), integral_const_mul,
          integral_const_mul, ← integral_const_mul (-(2 / τ))]
        simp_rw [mul_left_comm (ψ₁ _)]
      rw [h]
      exact (integral_pair ((hi₂.1.const_mul _).add (hi₂.2.const_mul _))
        ((hi₃.1.const_mul _).add (hi₃.2.const_mul _))).trans (Prod.ext h₃ h₄)
  constructor
  · intro H
    obtain ⟨K₁, hK₁⟩ := H.bounded_ψ₁
    obtain ⟨K₂, hK₂⟩ := H.bounded_ψ₂
    have hI' := hI H.measurable_ψ₁ H.measurable_ψ₂ H.bounded_ψ₁ H.bounded_ψ₂
    refine ⟨(integral_curve_eq_add_iff hm).2 ⟨H.forward, H.varianceSwap⟩,
      measurable_holding_iff.2 ⟨H.measurable_ψ₁, H.measurable_ψ₂⟩, ⟨K₁ + K₂, fun y ↦ ?_⟩,
      fun e ↦ (hI' e).1.trans (by rw [H.integral_ψ₁, H.integral_ψ₂]; ring),
      fun e ↦ (hI' e).2.trans (by
        rw [H.integral_ψ₁_mul, H.integral_ψ₂_mul, H.integral_ψ₁_mul_log, H.integral_ψ₂_mul_log]
        ext <;> ring), H.pos, H.le_density.mono fun ω hω ↦ hω.trans_eq (hD ω).symm⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, ContinuousLinearMap.norm_fst, mul_one]
      exact hK₁ y
    · rw [norm_smul, ContinuousLinearMap.norm_snd, mul_one]
      exact hK₂ y
  · intro H
    obtain ⟨h₁, h₂⟩ := measurable_holding_iff.1 H.measurable
    obtain ⟨K, hK⟩ := H.bounded
    have hb₁ : ∃ K, ∀ y, |ψ₁ y| ≤ K := ⟨K, fun y ↦ by
      simpa [holding_apply] using (holding ψ₁ ψ₂ y).le_of_opNorm_le (hK y) (1, 0)⟩
    have hb₂ : ∃ K, ∀ y, |ψ₂ y| ≤ K := ⟨K, fun y ↦ by
      simpa [holding_apply] using (holding ψ₁ ψ₂ y).le_of_opNorm_le (hK y) (0, 1)⟩
    have hI' := hI h₁ h₂ hb₁ hb₂
    have h₃ := (hI' (1, 0)).1.symm.trans (H.integral_eq_zero (1, 0))
    have h₄ := (hI' (0, 1)).1.symm.trans (H.integral_eq_zero (0, 1))
    have h₅ := (hI' (1, 0)).2.symm.trans (H.integral_smul (1, 0))
    have h₆ := (hI' (0, 1)).2.symm.trans (H.integral_smul (0, 1))
    simp only [Prod.mk.injEq, one_mul, zero_mul, add_zero, zero_add] at h₃ h₄ h₅ h₆
    have hτ : -(2 / τ) ≠ 0 := fun h ↦ by simpa [h] using h₆.2
    obtain ⟨h₇, h₈⟩ := (integral_curve_eq_add_iff hm).1 H.integral_T
    exact ⟨h₇, h₈, h₁, h₂, hb₁, hb₂, h₃, h₄, h₅.1, h₆.1, (mul_eq_zero.1 h₅.2).resolve_left hτ, h₆.2,
      H.pos, H.le_density.mono fun ω hω ↦ hω.trans_eq (hD ω)⟩

/-- **The forward and the variance swap.** If the three smiles have a calibrated law, `X` and `Y`
have the same mean, and the mean of `V²` is `-(2/τ) (E[log Y] - E[log X])`. -/
theorem forward_and_varianceSwap_of_mem (hm : IsSmile μ θ ν) (hQ : Q ∈ calibratedLaws τ μ θ ν) :
    ∫ x, x ∂μ = ∫ y, y ∂ν ∧
      ∫ v, v ^ 2 ∂θ = -(2 / τ) * (∫ y, Real.log y ∂ν - ∫ x, Real.log x ∂μ) :=
  (integral_curve_eq_add_iff hm).1
    (CalibrationProblem.integral_T_eq_of_mem_laws (C := problem τ hm) (calibratedLaws_eq hm ▸ hQ))

/-- For `τ > 0`, smiles have calibrating weights only if `X` stays in a compact interval of positive
numbers and `V` is bounded. -/
theorem IsCalibratingWeight.exists_ae_mem_Icc (hτ : 0 < τ) (hm : IsSmile μ θ ν) {ψ₁ ψ₂ : ℝ → ℝ}
    {δ : ℝ} (H : IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ δ) :
    ∃ a > 0, ∃ b, (∀ᵐ x ∂μ, x ∈ Icc a b) ∧ ∀ᵐ v ∂θ, v ∈ Icc 0 b := by
  obtain ⟨K, hK⟩ := ((isCalibratingWeight_iff hm).1 H).exists_norm_S_le
  set m := ∫ y, (problem τ hm).T y ∂(problem τ hm).ν
  have hτ' : 0 < 2 / τ := by positivity
  -- both coordinates of `S(X, V)` are bounded
  let a := Real.exp (-(K + m.2) / (2 / τ))
  let b := max (K + m.1) √(K + m.2 + 2 / τ * Real.log (K + m.1))
  have h : ∀ᵐ z ∂μ.prod θ, z.1 ∈ Icc a b ∧ z.2 ∈ Icc 0 b := by
    filter_upwards [hK, Measure.quasiMeasurePreserving_fst.ae hm.pos_X,
      Measure.quasiMeasurePreserving_snd.ae hm.nonneg_V] with z hz hx hv
    have h₁ := (le_abs_self _).trans ((norm_fst_le _).trans hz)
    have h₂ := (le_abs_self _).trans ((norm_snd_le _).trans hz)
    simp only [CalibrationProblem.S, problem_s₁, problem_s₂, curve, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add, add_zero] at h₁ h₂
    have h₃ : Real.log z.1 ≤ Real.log (K + m.1) := Real.log_le_log hx (by linarith)
    have h₄ := mul_le_mul_of_nonneg_left h₃ hτ'.le
    refine ⟨⟨(Real.le_log_iff_exp_le hx).1 ?_, le_max_of_le_left (by linarith)⟩, hv,
      le_max_of_le_right (Real.le_sqrt_of_sq_le (by linarith))⟩
    rw [div_le_iff₀ hτ']
    nlinarith [sq_nonneg z.2]
  refine ⟨a, Real.exp_pos _, b, (Measure.ae_ae_of_ae_prod h).mono fun x hx ↦ ?_,
    (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)).mono
      fun v hv ↦ ?_⟩
  · obtain ⟨_, h'⟩ := hx.exists
    exact h'.1
  · obtain ⟨_, h'⟩ := hv.exists
    exact h'.2

/-! ### The conditional mean stays away from the boundary of the body -/

/-- The closed convex hull of the support of `(Y, -(2/τ) log Y)`. -/
noncomputable def hull (τ : ℝ) (ν : Measure ℝ) : Set (ℝ × ℝ) :=
  closure (convexHull ℝ (ν.map (curve τ)).support)

/-- The closed convex hull is convex. -/
theorem convex_hull (τ : ℝ) (ν : Measure ℝ) : Convex ℝ (hull τ ν) := (convex_convexHull ℝ _).closure

/-- The interior of the closed convex hull is the body. -/
theorem interior_hull (hτ : 0 < τ) (hm : IsSmile μ θ ν) :
    interior (hull τ ν) = (problem τ hm).body :=
  (convex_convexHull ℝ _).interior_closure_eq_interior_of_nonempty_interior <|
    (affine_ae_eq_zero_iff_interior_convexHull_support_map
      (measurable_curve τ).aemeasurable).1 (nondegenerate_problem hτ hm)

/-- The body is part of the closed convex hull. -/
theorem body_subset_hull (hm : IsSmile μ θ ν) : (problem τ hm).body ⊆ hull τ ν :=
  interior_subset.trans subset_closure

/-- The curve is continuous at positive index levels. -/
theorem continuousAt_curve {y : ℝ} (hy : 0 < y) : ContinuousAt (curve τ) y :=
  continuousAt_id.prodMk ((Real.continuousAt_log hy.ne').const_mul _)

/-- `S` is continuous at positive index levels. -/
theorem continuousAt_meanPoint {z : ℝ × ℝ} (hz : 0 < z.1) : ContinuousAt (meanPoint τ) z :=
  ((continuousAt_curve hz).comp continuousAt_fst).add
    (continuousAt_const.prodMk (continuousAt_snd.pow 2))

/-- The coordinates of `S(x, v)`. -/
theorem meanPoint_mk (x v : ℝ) : meanPoint τ (x, v) = (x, -(2 / τ) * Real.log x + v ^ 2) := by
  simp [meanPoint, curve]

omit [IsProbabilityMeasure ν] in
/-- Points of the curve over the support of `ν` are in the hull. -/
theorem curve_mem_hull {y : ℝ} (hy : 0 < y) (hyν : y ∈ ν.support) : curve τ y ∈ hull τ ν := by
  refine subset_closure (subset_convexHull ℝ _ ((Measure.mem_support_iff_forall _).2 fun U hU ↦ ?_))
  exact ((Measure.mem_support_iff_forall _).1 hyν _ (continuousAt_curve hy hU)).trans_le
    (Measure.le_map_apply (measurable_curve τ).aemeasurable U)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] [IsProbabilityMeasure ν] in
/-- The support of `ν` meets each set of positive measure in a positive point. -/
theorem exists_pos_mem_support (hm : IsSmile μ θ ν) {s : Set ℝ} (hs : 0 < ν s) :
    ∃ y ∈ s, 0 < y ∧ y ∈ ν.support := by
  have h : 0 < ν (s ∩ Ioi 0) := by
    rwa [measure_inter_conull (t := Ioi 0) (mem_ae_iff.1 hm.pos_Y)]
  obtain ⟨y, hy, hyν⟩ := Measure.nonempty_inter_support_of_pos h
  exact ⟨y, hy.1, hy.2, hyν⟩

/-- `S(x, v)` is in the closed hull for all `x` and `v` in the supports. -/
theorem meanPoint_mem_hull (hm : IsSmile μ θ ν)
    (hS : ∀ᵐ z ∂μ.prod θ, meanPoint τ z ∈ (problem τ hm).body) {x v : ℝ} (hx : 0 < x)
    (hxμ : x ∈ μ.support) (hvθ : v ∈ θ.support) : meanPoint τ (x, v) ∈ hull τ ν := by
  by_contra h
  have hU : meanPoint τ ⁻¹' (hull τ ν)ᶜ ∈ 𝓝 (x, v) :=
    continuousAt_meanPoint hx (isClosed_closure.isOpen_compl.mem_nhds h)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
  have h0 : (μ.prod θ) (A ×ˢ B) = 0 := measure_mono_null (t := {z | meanPoint τ z ∈ _}ᶜ)
    (fun z hz hzb ↦ hAB hz (body_subset_hull hm hzb)) (mem_ae_iff.1 hS)
  rw [Measure.prod_prod, mul_eq_zero] at h0
  exact h0.elim ((Measure.mem_support_iff_forall _).1 hxμ A hA).ne'
    ((Measure.mem_support_iff_forall _).1 hvθ B hB).ne'

omit [IsProbabilityMeasure ν] in
/-- A line through the point of the curve over `x` that is nowhere below `T(Y)` excludes
`S(x, v)` from the closed hull, for `v ≠ 0`. -/
private theorem not_ae_le_line {x v : ℝ} (hv : v ≠ 0) (h : meanPoint τ (x, v) ∈ hull τ ν) (K : ℝ)
    (hK : ∀ᵐ y ∂ν, -(2 / τ) * Real.log y ≤ -(2 / τ) * Real.log x + K * (x - y)) : False := by
  have hs : Convex ℝ {z : ℝ × ℝ | z.2 + K * z.1 ≤ -(2 / τ) * Real.log x + K * x} :=
    convex_halfSpace_le (f := fun z : ℝ × ℝ ↦ z.2 + K * z.1)
      ⟨fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring,
        fun c a ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ _
  have h1 := closure_convexHull_support_subset (measurable_curve τ).aemeasurable hs
    (isClosed_le (by fun_prop) continuous_const)
    (hK.mono fun y hy ↦ by simp only [curve, mem_ofPred_eq]; linarith) h
  rw [meanPoint_mk, mem_ofPred_eq] at h1
  have h2 : 0 < v ^ 2 := by positivity
  linarith

omit [IsProbabilityMeasure ν] in
/-- The index can move down from `x` if `S(x, v)` is in the closed hull for some `v ≠ 0`. -/
theorem measure_Iio_pos (hτ : 0 < τ) {x v : ℝ} (hx : 0 < x) (hv : v ≠ 0)
    (h : meanPoint τ (x, v) ∈ hull τ ν) : 0 < ν (Iio x) := by
  have hτ' : 0 < 2 / τ := by positivity
  by_contra! h0
  refine not_ae_le_line hv h 0 ?_
  have h1 : ∀ᵐ y ∂ν, y ∉ Iio x := measure_eq_zero_iff_ae_notMem.1 (le_antisymm h0 zero_le)
  filter_upwards [h1] with y hy
  have := Real.log_le_log hx (not_lt.1 hy)
  nlinarith

omit [IsProbabilityMeasure ν] in
/-- If `Y` stays away from zero, the index can move up from `x` as soon as `S(x, v)` is in the
closed hull for some `v ≠ 0`. -/
theorem measure_Ioi_pos (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) (hεν : ∀ᵐ y ∂ν, ε ≤ y) {x v : ℝ}
    (hx : 0 < x) (hv : v ≠ 0) (h : meanPoint τ (x, v) ∈ hull τ ν) : 0 < ν (Ioi x) := by
  have hτ' : 0 < 2 / τ := by positivity
  by_contra! h0
  refine not_ae_le_line hv h (2 / τ / ε) ?_
  have h1 : ∀ᵐ y ∂ν, y ∉ Ioi x := measure_eq_zero_iff_ae_notMem.1 (le_antisymm h0 zero_le)
  filter_upwards [h1, hεν] with y hy hyε
  have hy0 : 0 < y := hε.trans_le hyε
  have hyx : y ≤ x := not_lt.1 hy
  have h2 := Real.log_le_sub_one_of_pos (div_pos hx hy0)
  rw [Real.log_div hx.ne' hy0.ne'] at h2
  have h3 : x / y - 1 ≤ (x - y) / ε := by
    rw [div_sub_one hy0.ne']
    exact div_le_div_of_nonneg_left (sub_nonneg.2 hyx) hε hyε
  have h4 : 2 / τ / ε * (x - y) = 2 / τ * ((x - y) / ε) := by ring
  rw [h4]
  nlinarith

/-- **A test for the hypothesis on the range of `Y`.** Let `X` be bounded, let `V` be positive with
positive probability, and let `S(X, V)` be in the body almost surely, as it is if some calibrated
law is equivalent to `μ ⊗ θ ⊗ ν` (`CalibrationProblem.ae_S_mem_body`). If `Y` stays away from zero,
it exceeds with positive probability a level that `X` does not exceed. -/
theorem exists_ae_le_and_measure_Ioi_pos (hτ : 0 < τ) (hm : IsSmile μ θ ν) {x₁ ε : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ≤ x₁) (hθ : 0 < θ (Ioi 0)) (hε : 0 < ε) (hεν : ∀ᵐ y ∂ν, ε ≤ y)
    (hS : ∀ᵐ z ∂μ.prod θ, meanPoint τ z ∈ (problem τ hm).body) :
    ∃ c, (∀ᵐ x ∂μ, x ≤ c) ∧ 0 < ν (Ioi c) := by
  have hμs : μ.support ⊆ Iic x₁ := Measure.support_subset_of_isClosed isClosed_Iic hμ
  have hμ0 : 0 < μ (Ioi 0) := by
    rw [(mem_ae_iff_prob_eq_one measurableSet_Ioi).1 hm.pos_X]
    exact zero_lt_one
  obtain ⟨x, hx0, hx⟩ := Measure.nonempty_inter_support_of_pos hμ0
  obtain ⟨v, hv0, hv⟩ := Measure.nonempty_inter_support_of_pos hθ
  -- the level is the largest value of `X`
  have hb : sSup μ.support ∈ μ.support :=
    Measure.isClosed_support.csSup_mem ⟨x, hx⟩ ⟨x₁, fun _ h ↦ hμs h⟩
  have hle {y : ℝ} (hy : y ∈ μ.support) : y ≤ sSup μ.support := le_csSup ⟨x₁, fun _ h ↦ hμs h⟩ hy
  have hb0 : 0 < sSup μ.support := (mem_Ioi.1 hx0).trans_le (hle hx)
  exact ⟨_, Filter.mem_of_superset Measure.support_mem_ae fun y hy ↦ hle hy,
    measure_Ioi_pos hτ hε hεν hb0 (ne_of_gt hv0) (meanPoint_mem_hull hm hS hb0 hb hv)⟩

/-- A point strictly between two points of the hull on the same vertical line is in the body, if
`Y` can move up and down from there. -/
theorem mem_body_of_vertical (hτ : 0 < τ) (hm : IsSmile μ θ ν) {x a b c : ℝ}
    (hl : 0 < ν (Iio x)) (hr : 0 < ν (Ioi x)) (ha : (x, a) ∈ hull τ ν) (hc : (x, c) ∈ hull τ ν)
    (hab : a < b) (hbc : b < c) : (x, b) ∈ (problem τ hm).body := by
  obtain ⟨l, hlx, hl0, hlν⟩ := exists_pos_mem_support hm hl
  obtain ⟨r, hrx, hr0, hrν⟩ := exists_pos_mem_support hm hr
  rw [← interior_hull hτ hm]
  exact mem_interior_of_mem_vertical (convex_hull τ ν) (curve_mem_hull hl0 hlν) hlx
    (curve_mem_hull hr0 hrν) hrx ha hc hab hbc

/-- `S(x, w)` is in the body if `w` lies strictly between two values `v`, `v'` for which `S` is in
the closed hull. -/
theorem meanPoint_mem_body_of_between (hτ : 0 < τ) (hm : IsSmile μ θ ν) {x v w v' : ℝ}
    (hl : 0 < ν (Iio x)) (hr : 0 < ν (Ioi x)) (h : meanPoint τ (x, v) ∈ hull τ ν)
    (h' : meanPoint τ (x, v') ∈ hull τ ν) (hv : 0 ≤ v) (hvw : v < w) (hwv : w < v') :
    meanPoint τ (x, w) ∈ (problem τ hm).body := by
  rw [meanPoint_mk] at h h' ⊢
  exact mem_body_of_vertical hτ hm hl hr h h' (by gcongr) (by have := hv.trans hvw.le; gcongr)

/-- Over a point of the body the index can move up and down. -/
theorem measure_pos_of_mem_body (hm : IsSmile μ θ ν) {z : ℝ × ℝ} (hz : z ∈ (problem τ hm).body) :
    0 < ν (Iio z.1) ∧ 0 < ν (Ioi z.1) := by
  constructor
  · by_contra! h0
    have h1 : ∀ᵐ y ∂ν, y ∉ Iio z.1 := measure_eq_zero_iff_ae_notMem.1 (le_antisymm h0 zero_le)
    have h2 := closure_convexHull_support_subset (measurable_curve τ).aemeasurable
      ((convex_Ici z.1).linear_preimage (LinearMap.fst ℝ ℝ ℝ))
      (isClosed_Ici.preimage continuous_fst) (h1.mono fun y hy ↦ by simpa [curve] using hy)
    have h3 := interior_mono (subset_closure.trans h2) hz
    rw [LinearMap.coe_fst, ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
      interior_Ici] at h3
    exact lt_irrefl _ h3
  · by_contra! h0
    have h1 : ∀ᵐ y ∂ν, y ∉ Ioi z.1 := measure_eq_zero_iff_ae_notMem.1 (le_antisymm h0 zero_le)
    have h2 := closure_convexHull_support_subset (measurable_curve τ).aemeasurable
      ((convex_Iic z.1).linear_preimage (LinearMap.fst ℝ ℝ ℝ))
      (isClosed_Iic.preimage continuous_fst) (h1.mono fun y hy ↦ by simpa [curve] using hy)
    have h3 := interior_mono (subset_closure.trans h2) hz
    rw [LinearMap.coe_fst, ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
      interior_Iic] at h3
    exact lt_irrefl _ h3

/-- For the smallest value `v` of the VIX, `S(x, v)` is in the body for almost every `x`. In a gap
`(c, d)` of the support of `ν` at most two points `x` fail. -/
theorem ae_meanPoint_mem_body_lower (hτ : 0 < τ) (hm : IsSmile μ θ ν) [NullSingletonClass μ]
    {v w : ℝ} (h : ∀ᵐ x ∂μ, meanPoint τ (x, v) ∈ hull τ ν)
    (hw : ∀ᵐ x ∂μ, meanPoint τ (x, w) ∈ (problem τ hm).body) (hv : 0 < v) (hvw : v < w) :
    ∀ᵐ x ∂μ, meanPoint τ (x, v) ∈ (problem τ hm).body := by
  have hℓ := strictConvexOn_neg_mul_log hτ
  set ℓ : ℝ → ℝ := fun y ↦ -(2 / τ) * Real.log y with hℓdef
  have hmk (x v : ℝ) : meanPoint τ (x, v) = (x, ℓ x + v ^ 2) := meanPoint_mk x v
  have hv2 : 0 < v ^ 2 := by positivity
  -- the points `x` that fail, among those at which all hypotheses hold
  let G : Set ℝ := {x | 0 < x ∧ meanPoint τ (x, v) ∈ hull τ ν ∧
    meanPoint τ (x, w) ∈ (problem τ hm).body ∧ meanPoint τ (x, v) ∉ (problem τ hm).body}
  have hmove {x : ℝ} (hx : x ∈ G) : 0 < ν (Iio x) ∧ 0 < ν (Ioi x) := by
    have h := measure_pos_of_mem_body hm hx.2.2.1
    rwa [hmk] at h
  -- `S(x, v)` is in the body as soon as some point of the hull is below it
  have hbelow {x a : ℝ} (hx : x ∈ G) (ha : (x, a) ∈ hull τ ν) : ℓ x + v ^ 2 ≤ a := by
    by_contra! hlt
    obtain ⟨hl, hr⟩ := hmove hx
    obtain ⟨-, -, hw', hn⟩ := hx
    have hw'' := body_subset_hull hm hw'
    rw [hmk] at hw'' hn
    exact hn (mem_body_of_vertical hτ hm hl hr ha hw'' hlt (by gcongr))
  suffices hG : μ G = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hG, hm.pos_X, h, hw] with x h1 h2 h3 h4
    by_contra h5
    exact h1 ⟨h2, h3, h4, h5⟩
  refine measure_null_of_locally_null G fun x hx ↦ ?_
  have hx0 : 0 < x := hx.1
  obtain ⟨hl, hr⟩ := hmove hx
  have hxν : x ∉ ν.support := fun hxν ↦ by linarith [hbelow hx (curve_mem_hull hx0 hxν)]
  obtain ⟨l, hlx, hl0, hlν⟩ := exists_pos_mem_support hm hl
  obtain ⟨r, hrx, hr0, hrν⟩ := exists_pos_mem_support hm hr
  obtain ⟨c, hcν, d, hdν, hlc, hxcd, hgap⟩ :=
    Measure.isClosed_support.exists_gap hxν hlν hlx hrν hrx
  have hc0 : 0 < c := hl0.trans_le hlc
  have hcd : c < d := hxcd.1.trans hxcd.2
  have hd0 : 0 < d := hc0.trans hcd
  set q : ℝ := (ℓ d - ℓ c) / (d - c) with hq
  refine ⟨G ∩ Ioo c d, inter_mem_nhdsWithin _ (Ioo_mem_nhds hxcd.1 hxcd.2), ?_⟩
  -- in the gap a point fails only if `S(x, v)` is on the chord from `T(c)` to `T(d)`
  refine measure_mono_null (fun y hy ↦ ?_)
    ((finite_of_encard_le_coe (k := 2)
      (hℓ.encard_setOf_eq_affine_le_two q (ℓ c - q * c - v ^ 2))).measure_zero μ)
  refine ⟨hy.1.1, ?_⟩
  have h1 : ℓ y + v ^ 2 ≤ ℓ c + q * (y - c) :=
    hbelow hy.1 ((convex_hull τ ν).chord_mem (curve_mem_hull hc0 hcν) (curve_mem_hull hd0 hdν)
      hy.2.1 hy.2.2)
  have hs : Convex ℝ {z : ℝ × ℝ | q * z.1 - z.2 ≤ q * c - ℓ c} :=
    convex_halfSpace_le (f := fun z : ℝ × ℝ ↦ q * z.1 - z.2)
      ⟨fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring,
        fun c a ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ _
  have h2 := closure_convexHull_support_subset (ν := ν) (measurable_curve τ).aemeasurable hs
    (isClosed_le (by fun_prop) continuous_const) (by
      filter_upwards [Measure.support_mem_ae, hm.pos_Y] with u hu hu0
      have h3 := hℓ.convexOn.chord_le_of_notMem_Ioo hc0 hd0 hu0 hcd (hgap u hu)
      change q * u - ℓ u ≤ q * c - ℓ c
      linarith) hy.1.2.1
  rw [hmk] at h2
  have h3 : q * y - (ℓ y + v ^ 2) ≤ q * c - ℓ c := h2
  linarith

/-- For the largest value `v` of the VIX, `S(x, v)` is in the body for every `x` strictly between
two points `a`, `b` of the support of `μ`: the chord between `S(a, v)` and `S(b, v)` passes above
`S(x, v)`. -/
theorem meanPoint_mem_body_upper (hτ : 0 < τ) (hm : IsSmile μ θ ν) {a x b v w : ℝ} (ha : 0 < a)
    (hax : a < x) (hxb : x < b) (h : meanPoint τ (a, v) ∈ hull τ ν)
    (h' : meanPoint τ (b, v) ∈ hull τ ν) (hw : meanPoint τ (x, w) ∈ (problem τ hm).body)
    (hw0 : 0 ≤ w) (hwv : w < v) : meanPoint τ (x, v) ∈ (problem τ hm).body := by
  have hw' := body_subset_hull hm hw
  rw [meanPoint_mk] at h h' hw' ⊢
  rw [← interior_hull hτ hm]
  refine mem_interior_of_mem_vertical (convex_hull τ ν) h hax h' hxb hw'
    ((convex_hull τ ν).chord_mem h h' hax hxb) (by gcongr) ?_
  have h1 := (strictConvexOn_neg_mul_log hτ).lt_chord (mem_Ioi.2 ha)
    (mem_Ioi.2 (ha.trans (hax.trans hxb))) hax hxb
  rw [add_sub_add_right_eq_sub]
  linarith

/-- **The hypotheses of the integrability theorem from the smiles.** Let the laws of `X` and `V`
have no atoms and live on compact intervals of positive numbers, let `Y` exceed with positive
probability a level that `X` does not exceed, and let `S(X, V)` be in the body almost surely. Then
`S(X, V)` stays away from the boundary of the body in each variable. -/
theorem isInteriorX_and_isInteriorV (hτ : 0 < τ) (hm : IsSmile μ θ ν) [NullSingletonClass μ]
    [NullSingletonClass θ] {x₀ x₁ v₀ v₁ : ℝ} (hx₀ : 0 < x₀) (hμ : ∀ᵐ x ∂μ, x ∈ Icc x₀ x₁)
    (hv₀ : 0 < v₀)
    (hθ : ∀ᵐ v ∂θ, v ∈ Icc v₀ v₁) (hE : ∃ c, (∀ᵐ x ∂μ, x ≤ c) ∧ 0 < ν (Ioi c))
    (hS : ∀ᵐ z ∂μ.prod θ, meanPoint τ z ∈ (problem τ hm).body) :
    (problem τ hm).IsInteriorX ∧ (problem τ hm).IsInteriorV := by
  have hμs : μ.support ⊆ Icc x₀ x₁ := Measure.support_subset_of_isClosed isClosed_Icc hμ
  have hθs : θ.support ⊆ Icc v₀ v₁ := Measure.support_subset_of_isClosed isClosed_Icc hθ
  have hμc : IsCompact μ.support := isCompact_Icc.of_isClosed_subset Measure.isClosed_support hμs
  have hθc : IsCompact θ.support := isCompact_Icc.of_isClosed_subset Measure.isClosed_support hθs
  obtain ⟨a, ha, ha'⟩ := hμc.exists_isLeast (Measure.nonempty_support (NeZero.ne μ))
  obtain ⟨b, hb, hb'⟩ := hμc.exists_isGreatest (Measure.nonempty_support (NeZero.ne μ))
  obtain ⟨v, hv, hv'⟩ := hθc.exists_isLeast (Measure.nonempty_support (NeZero.ne θ))
  obtain ⟨w, hw, hw'⟩ := hθc.exists_isGreatest (Measure.nonempty_support (NeZero.ne θ))
  have hpos {x : ℝ} (hx : x ∈ μ.support) : 0 < x := hx₀.trans_le (hμs hx).1
  have hv0 : 0 < v := hv₀.trans_le (hθs hv).1
  have hcont {s : Set (ℝ × ℝ)} (hs : ∀ z ∈ s, 0 < z.1) : ContinuousOn (meanPoint τ) s :=
    fun z hz ↦ (continuousAt_meanPoint (hs z hz)).continuousWithinAt
  -- both laws charge the open intervals between the ends of their supports
  have hμI : ∀ᵐ x ∂μ, x ∈ μ.support ∧ x ∈ Ioo a b := by
    filter_upwards [Measure.support_mem_ae, measure_eq_zero_iff_ae_notMem.1 (measure_singleton a),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton b)] with x h1 h2 h3
    exact ⟨h1, lt_of_le_of_ne (ha' h1) (Ne.symm h2), lt_of_le_of_ne (hb' h1) h3⟩
  have hθI : ∀ᵐ u ∂θ, u ∈ Ioo v w := by
    filter_upwards [Measure.support_mem_ae, measure_eq_zero_iff_ae_notMem.1 (measure_singleton v),
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton w)] with u h1 h2 h3
    exact ⟨lt_of_le_of_ne (hv' h1) (Ne.symm h2), lt_of_le_of_ne (hw' h1) h3⟩
  have hhull {x u : ℝ} (hx : x ∈ μ.support) (hu : u ∈ θ.support) :
      meanPoint τ (x, u) ∈ hull τ ν := meanPoint_mem_hull hm hS (hpos hx) hx hu
  obtain ⟨c, hc, hcν⟩ := hE
  have hmove {x : ℝ} (hx : x ∈ μ.support) : 0 < ν (Iio x) ∧ 0 < ν (Ioi x) :=
    ⟨measure_Iio_pos hτ (hpos hx) hv0.ne' (hhull hx hv), hcν.trans_le (measure_mono
      (Ioi_subset_Ioi (Measure.support_subset_of_isClosed isClosed_Iic hc hx)))⟩
  have hbetween {x u : ℝ} (hx : x ∈ μ.support) (hu : u ∈ Ioo v w) :
      meanPoint τ (x, u) ∈ (problem τ hm).body :=
    meanPoint_mem_body_of_between hτ hm (hmove hx).1 (hmove hx).2 (hhull hx hv)
      (hhull hx hw) hv0.le hu.1 hu.2
  have hθpos : 0 < θ (Ioo v w) := by
    rw [(mem_ae_iff_prob_eq_one measurableSet_Ioo).1 hθI]
    exact zero_lt_one
  constructor
  · obtain ⟨B, hBI, hBc, hB⟩ := measurableSet_Ioo.exists_lt_isCompact hθpos
    refine ⟨B, hBc.measurableSet, hB, meanPoint τ '' μ.support ×ˢ B,
      (hμc.prod hBc).image_of_continuousOn (hcont fun z hz ↦ hpos hz.1), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hbetween hz.1 (hBI hz.2)
    · filter_upwards [Measure.support_mem_ae] with x hx u hu
      exact ⟨(x, u), ⟨hx, hu⟩, rfl⟩
  · obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hθpos.ne'
    have h1 : ∀ᵐ x ∂μ, meanPoint τ (x, v) ∈ (problem τ hm).body := by
      have hs : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
      exact ae_meanPoint_mem_body_lower hτ hm (hs.mono fun x hx ↦ hhull hx hv)
        (hs.mono fun x hx ↦ hbetween hx hu) hv0 hu.1
    have h2 : ∀ᵐ x ∂μ, meanPoint τ (x, w) ∈ (problem τ hm).body := by
      filter_upwards [hμI] with x hx
      exact meanPoint_mem_body_upper hτ hm (hpos ha) hx.2.1 hx.2.2 (hhull ha hw) (hhull hb hw)
        (hbetween hx.1 hu) (hv0.trans hu.1).le hu.2
    let A₁ : Set ℝ := μ.support ∩ ((fun x ↦ meanPoint τ (x, v)) ⁻¹' (problem τ hm).body ∩
      (fun x ↦ meanPoint τ (x, w)) ⁻¹' (problem τ hm).body)
    have hA₁ : MeasurableSet A₁ := by
      have hbody : MeasurableSet (problem τ hm).body := isOpen_interior.measurableSet
      exact Measure.isClosed_support.measurableSet.inter
        ((((measurable_meanPoint τ).comp (by fun_prop)) hbody).inter
          (((measurable_meanPoint τ).comp (by fun_prop)) hbody))
    have hA₁pos : 0 < μ A₁ := by
      rw [(mem_ae_iff_prob_eq_one hA₁).1 (by
        filter_upwards [Measure.support_mem_ae, h1, h2] with x h3 h4 h5 using ⟨h3, h4, h5⟩)]
      exact zero_lt_one
    obtain ⟨A, hAA, hAc, hA⟩ := hA₁.exists_lt_isCompact hA₁pos
    refine ⟨A, hAc.measurableSet, hA, meanPoint τ '' A ×ˢ Icc v w,
      (hAc.prod isCompact_Icc).image_of_continuousOn (hcont fun z hz ↦ hpos (hAA hz.1).1), ?_, ?_⟩
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      rcases hy.1.eq_or_lt with rfl | h3
      · exact (hAA hx).2.1
      rcases hy.2.eq_or_lt with rfl | h4
      · exact (hAA hx).2.2
      exact hbetween (hAA hx).1 ⟨h3, h4⟩
    · intro x hx
      filter_upwards [hθI] with y hy
      exact ⟨(x, y), ⟨hx, Ioo_subset_Icc_self hy⟩, rfl⟩

/-! ### Existence, uniqueness and integrability of the potentials -/

/-- **The minimiser.** If some law that is calibrated to the smiles of SPX and VIX has finite
entropy relative to `R`, exactly one calibrated law has the least entropy. -/
theorem existsUnique_isMinEntropy (hm : IsSmile μ θ ν) {R : Measure ((ℝ × ℝ) × ℝ)}
    [IsProbabilityMeasure R] (h : ∃ Q ∈ calibratedLaws τ μ θ ν, klDiv Q R ≠ ∞) :
    ∃! Q, IsMinEntropy (calibratedLaws τ μ θ ν) R Q := by
  rw [calibratedLaws_eq hm] at h ⊢
  exact (problem τ hm).existsUnique_isMinEntropy h

/-- Potentials of the SPX/VIX problem exist exactly if potentials of the general problem do. -/
theorem exists_isPotential_iff (hm : IsSmile μ θ ν) {R Q : Measure ((ℝ × ℝ) × ℝ)} :
    (∃ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ) ↔
      ∃ f g h p, (problem τ hm).IsPotential R Q f g h p := by
  constructor
  · rintro ⟨f, g, h, Δ, Γ, H⟩
    exact ⟨f, g, h, _, (isPotential_iff hm).1 H⟩
  · rintro ⟨f, g, h, p, H⟩
    obtain ⟨Δ, Γ, -, -, rfl⟩ := exists_eq_holding H.measurable_p
    exact ⟨f, g, h, Δ, Γ, (isPotential_iff hm).2 H⟩

/-- **When Schrödinger potentials exist.** Let `R` have the null sets of a product measure
and let `Q` be the calibrated law of least entropy relative to `R`. The following are equivalent:

* some calibrated law of finite entropy charges every event that `μ ⊗ θ ⊗ ν` charges;
* `Q` charges every such event;
* there are measurable `f`, `g`, `h`, `Δ`, `Γ` with
  `dQ/dR = exp (f(X) + g(V) + h(Y) + Δ(X, V) (Y - X) + Γ(X, V) (-(2/τ) log (Y / X) - V²))`.

That the first implies the last is Lemma 2.1 of Liu (2026), for `R` equivalent to `μ ⊗ θ ⊗ ν`. The
converse is immediate, because the density of a law with potentials is positive. -/
theorem potentials_tfae (hτ : 0 < τ) (hm : IsSmile μ θ ν) {R : Measure ((ℝ × ℝ) × ℝ)}
    [IsProbabilityMeasure R] (hR : IsEquivProd R) {Q : Measure ((ℝ × ℝ) × ℝ)}
    (hQ : IsMinEntropy (calibratedLaws τ μ θ ν) R Q) :
    List.TFAE [
      ∃ Q' ∈ calibratedLaws τ μ θ ν, klDiv Q' R ≠ ∞ ∧ (μ.prod θ).prod ν ≪ Q',
      (μ.prod θ).prod ν ≪ Q,
      ∃ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ] := by
  rw [calibratedLaws_eq hm] at hQ ⊢
  rw [exists_isPotential_iff hm]
  exact (problem τ hm).potentials_tfae (nondegenerate_problem hτ hm) hR hQ

/-- **Uniqueness of the potentials.** They are unique up to cash (`α`, `α'`), a position of `β₁`
units of the index and one of `β₂` log contracts, which can be held statically or dynamically. -/
theorem IsPotential.unique (hτ : 0 < τ) (hm : IsSmile μ θ ν) {R Q : Measure ((ℝ × ℝ) × ℝ)}
    {f g h f' g' h' : ℝ → ℝ} {Δ Γ Δ' Γ' : ℝ × ℝ → ℝ}
    (H : IsPotential τ μ θ ν R Q f g h Δ Γ) (H' : IsPotential τ μ θ ν R Q f' g' h' Δ' Γ') :
    ∃ α α' β₁ β₂ : ℝ,
      (∀ᵐ x ∂μ, f' x = f x + α + β₁ * x + β₂ * (-(2 / τ) * Real.log x)) ∧
      (∀ᵐ v ∂θ, g' v = g v + α' + β₂ * v ^ 2) ∧
      (∀ᵐ y ∂ν, h' y = h y - α - α' - β₁ * y - β₂ * (-(2 / τ) * Real.log y)) ∧
      ∀ᵐ z ∂μ.prod θ, Δ' z = Δ z + β₁ ∧ Γ' z = Γ z + β₂ := by
  obtain ⟨α, α', β, h₁, h₂, h₃, h₄⟩ := ((isPotential_iff hm).1 H).unique
    (nondegenerate_problem hτ hm) ((isPotential_iff hm).1 H')
  have hβ (a b : ℝ) : β (a, b) = β (1, 0) * a + β (0, 1) * b := by
    have : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨α, α', β (1, 0), β (0, 1), ?_, ?_, ?_, ?_⟩
  · filter_upwards [h₁] with x hx
    rw [hx, problem_s₁, curve, hβ]
    ring
  · filter_upwards [h₂] with v hv
    rw [hv, problem_s₂, hβ]
    ring
  · filter_upwards [h₃] with y hy
    rw [hy, problem_T, curve, hβ]
    ring
  · filter_upwards [h₄] with z hz
    exact ⟨by simpa [holding] using congr($hz (1, 0)), by simpa [holding] using congr($hz (0, 1))⟩

/-- **The general theorem in the variables of SPX and VIX.** Let `R` have the null sets of a product
measure, let `μ ⊗ θ ⊗ ν` have finite entropy relative to `R`, and let `S(X, V)` stay away from the
boundary of the body in each variable. If the calibrated law `Q` of least entropy charges every
event that `μ ⊗ θ ⊗ ν` charges, the conclusions of `CalibrationProblem.integrable_potentials` hold
for all potentials `f`, `g`, `h`, `Δ`, `Γ`. -/
theorem integrable_potentials_of_isInterior (hm : IsSmile μ θ ν) {R : Measure ((ℝ × ℝ) × ℝ)}
    [IsProbabilityMeasure R] (hR : IsEquivProd R) (hPR : klDiv ((μ.prod θ).prod ν) R ≠ ∞)
    (hX : (problem τ hm).IsInteriorX) (hV : (problem τ hm).IsInteriorV)
    {Q : Measure ((ℝ × ℝ) × ℝ)} (hQ : IsMinEntropy (calibratedLaws τ μ θ ν) R Q)
    (hPQ : (μ.prod θ).prod ν ≪ Q) {f g h : ℝ → ℝ} {Δ Γ : ℝ × ℝ → ℝ}
    (H : IsPotential τ μ θ ν R Q f g h Δ Γ) :
    Integrable f μ ∧ Integrable g θ ∧ Integrable h ν ∧
    ∫ x, f x ∂μ + ∫ v, g v ∂θ + ∫ y, h y ∂ν = (klDiv Q R).toReal ∧
    (∀ Q' ∈ calibratedLaws τ μ θ ν, klDiv Q' R ≠ ∞ →
      Integrable (dynamicGain τ Δ Γ) Q' ∧ Q'[dynamicGain τ Δ Γ | info] =ᵐ[Q'] 0 ∧
      Integrable (llr Q R) Q' ∧ ∫ ω, llr Q R ω ∂Q' = (klDiv Q R).toReal) ∧
    (R ≪ (μ.prod θ).prod ν → ∫ ω, Real.exp (payoff τ f g h Δ Γ ω) ∂R = 1 ∧
      IsGreatest (dualValues τ μ θ ν R Q) (klDiv Q R).toReal) := by
  rw [calibratedLaws_eq hm] at hQ ⊢
  obtain ⟨hf, hg, hh, h₁, h₂, h₃⟩ := CalibrationProblem.integrable_potentials
    (C := problem τ hm) hR hPR hX hV hQ hPQ ((isPotential_iff hm).1 H)
  refine ⟨hf, hg, hh, h₁, fun Q' hQ' hfin ↦ ?_, fun hRP ↦ ?_⟩
  · obtain ⟨h₄, h₅, h₆⟩ := h₂ Q' hQ' hfin
    have he := dynamicGain_ae_eq (τ := τ) hm hQ'.1 Δ Γ
    exact ⟨h₄.congr he.symm, (condExp_congr_ae he).trans h₅, h₆⟩
  · obtain ⟨h₄, h₅⟩ := h₃ hRP
    refine ⟨?_, by rwa [dualValues_eq hm hQ.mem.1 hRP]⟩
    rw [← h₄]
    refine integral_congr_ae (hRP.ae_le ?_)
    filter_upwards [payoff_ae_eq (τ := τ) hm (isCoupling_prod μ θ ν) f g h Δ Γ] with ω hω
    rw [hω]

/-- **Calibrating weights give a calibrated law** whose density relative to `μ ⊗ θ ⊗ ν` lies between
two positive constants. It has finite entropy relative to every reference law for which
`μ ⊗ θ ⊗ ν` has finite entropy. -/
theorem IsCalibratingWeight.exists_mem_calibratedLaws (hm : IsSmile μ θ ν) {ψ₁ ψ₂ : ℝ → ℝ}
    {δ : ℝ} (H : IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ δ) :
    ∃ Q ∈ calibratedLaws τ μ θ ν, (∃ c : ℝ, ENNReal.ofReal δ • (μ.prod θ).prod ν ≤ Q ∧
      Q ≤ ENNReal.ofReal c • (μ.prod θ).prod ν) ∧
      ∀ R : Measure ((ℝ × ℝ) × ℝ), SigmaFinite R → klDiv ((μ.prod θ).prod ν) R ≠ ∞ →
        klDiv Q R ≠ ∞ := by
  have H' := (isCalibratingWeight_iff hm).1 H
  obtain ⟨c, hc⟩ := H'.exists_weightedLaw_le
  exact ⟨_, calibratedLaws_eq hm ▸ H'.weightedLaw_mem_laws, ⟨c, H'.smul_prior_le_weightedLaw, hc⟩,
    fun R _ hR ↦ H'.klDiv_weightedLaw_ne_top hR⟩

/-- **Integrable potentials from the three smiles.** Suppose that the smiles have calibrating
weights `ψ₁`, `ψ₂`: a condition on the laws `μ`, `θ`, `ν` that can be checked without a calibrated
law. Let `R` have the null sets of a product measure and let `μ ⊗ θ ⊗ ν` have finite entropy
relative to `R`; both hold for `R = μ ⊗ θ ⊗ ν`. Then exactly one calibrated law `Q` has the least
entropy relative to `R`, `Q` has potentials, and all its potentials `f`, `g`, `h`, `Δ`, `Γ` satisfy:

* `f(X)`, `g(V)`, `h(Y)` are integrable, and `∫ f dμ + ∫ g dθ + ∫ h dν` is the least entropy;
* under every calibrated law of finite entropy the gain from `Δ` and `Γ` is integrable with
  conditional mean zero, and `log dQ/dR` has the least entropy as its mean;
* if `R` is equivalent to `μ ⊗ θ ⊗ ν`, the least entropy is the largest value of the dual
  problem, and the potentials attain it.

The first public written account of a theorem of this kind is Liu (2026), and this Lean proof by
axknxla is later and independent. Liu has Theorem 1.1 for the test with `Σ⁻¹`, and Theorem
3.1 under an exact criterion. There `R` has a density between two positive constants. For such `R`
the calibrated law that the weights define is a law as in condition (iii) of Theorem 3.1, and the
potentials there are bounded, up to a term in `h` that grows like `1 + y + |log y|`. Here `R` need
not have such bounds, and the potentials are integrable. -/
theorem IsCalibratingWeight.integrable_potentials (hm : IsSmile μ θ ν) {ψ₁ ψ₂ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ δ) {R : Measure ((ℝ × ℝ) × ℝ)}
    [IsProbabilityMeasure R] (hR : IsEquivProd R) (hPR : klDiv ((μ.prod θ).prod ν) R ≠ ∞) :
    (∃! Q, IsMinEntropy (calibratedLaws τ μ θ ν) R Q) ∧
    ∀ Q, IsMinEntropy (calibratedLaws τ μ θ ν) R Q →
      (∃ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ) ∧
      ∀ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ →
        Integrable f μ ∧ Integrable g θ ∧ Integrable h ν ∧
        ∫ x, f x ∂μ + ∫ v, g v ∂θ + ∫ y, h y ∂ν = (klDiv Q R).toReal ∧
        (∀ Q' ∈ calibratedLaws τ μ θ ν, klDiv Q' R ≠ ∞ →
          Integrable (dynamicGain τ Δ Γ) Q' ∧ Q'[dynamicGain τ Δ Γ | info] =ᵐ[Q'] 0 ∧
          Integrable (llr Q R) Q' ∧ ∫ ω, llr Q R ω ∂Q' = (klDiv Q R).toReal) ∧
        (R ≪ (μ.prod θ).prod ν → ∫ ω, Real.exp (payoff τ f g h Δ Γ ω) ∂R = 1 ∧
          IsGreatest (dualValues τ μ θ ν R Q) (klDiv Q R).toReal) := by
  have hψ' := (isCalibratingWeight_iff hm).1 hψ
  obtain ⟨hX, hV⟩ := hψ'.isInteriorX_and_isInteriorV
  obtain ⟨hex, hall⟩ := hψ'.integrable_potentials hR hPR
  rw [← calibratedLaws_eq hm] at hex hall
  refine ⟨hex, fun Q hQ ↦ ?_⟩
  have hpot := (hall Q hQ).1
  have hPQ : (μ.prod θ).prod ν ≪ Q := by
    obtain ⟨_, _, _, _, H⟩ := hpot
    exact H.prior_ac (klDiv_ne_top_iff.1 hPR).1
  exact ⟨(exists_isPotential_iff hm).2 hpot, fun f g h Δ Γ H ↦
    integrable_potentials_of_isInterior hm hR hPR hX hV hQ hPQ H⟩

/-- **Integrable potentials without a condition on the size of the spreads.** Let the laws of `X`
and `V` have no atoms and live on compact intervals of positive numbers, and let `Y` exceed with
positive probability a level that `X` does not exceed (`hE`; `exists_ae_le_and_measure_Ioi_pos` is
a test for this if `Y` stays away from zero). Let `R` have the null sets of a product measure and
let `μ ⊗ θ ⊗ ν` have finite entropy relative to `R`. Suppose that some calibrated law of finite
entropy charges every event that `μ ⊗ θ ⊗ ν` charges (`hQ'`). Then the calibrated law `Q` of least
entropy has potentials, and for all of them the conclusions of
`IsCalibratingWeight.integrable_potentials` hold.

`hQ'` asks for a joint law, so it is not a condition on the smiles. It is necessary: without such a
law there are no potentials at all, by `potentials_tfae`. Smiles with calibrating weights satisfy
it, and then the other hypotheses on the three laws are not needed. -/
theorem integrable_potentials (hτ : 0 < τ) (hm : IsSmile μ θ ν) [NullSingletonClass μ]
    [NullSingletonClass θ] {x₀ x₁ v₀ v₁ : ℝ} (hx₀ : 0 < x₀) (hμ : ∀ᵐ x ∂μ, x ∈ Icc x₀ x₁)
    (hv₀ : 0 < v₀)
    (hθ : ∀ᵐ v ∂θ, v ∈ Icc v₀ v₁) (hE : ∃ c, (∀ᵐ x ∂μ, x ≤ c) ∧ 0 < ν (Ioi c))
    {R : Measure ((ℝ × ℝ) × ℝ)} [IsProbabilityMeasure R] (hR : IsEquivProd R)
    (hPR : klDiv ((μ.prod θ).prod ν) R ≠ ∞) {Q : Measure ((ℝ × ℝ) × ℝ)}
    (hQ : IsMinEntropy (calibratedLaws τ μ θ ν) R Q)
    (hQ' : ∃ Q' ∈ calibratedLaws τ μ θ ν, klDiv Q' R ≠ ∞ ∧ (μ.prod θ).prod ν ≪ Q') :
    (∃ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ) ∧
    ∀ f g h Δ Γ, IsPotential τ μ θ ν R Q f g h Δ Γ →
      Integrable f μ ∧ Integrable g θ ∧ Integrable h ν ∧
      ∫ x, f x ∂μ + ∫ v, g v ∂θ + ∫ y, h y ∂ν = (klDiv Q R).toReal ∧
      (∀ Q' ∈ calibratedLaws τ μ θ ν, klDiv Q' R ≠ ∞ →
        Integrable (dynamicGain τ Δ Γ) Q' ∧ Q'[dynamicGain τ Δ Γ | info] =ᵐ[Q'] 0 ∧
        Integrable (llr Q R) Q' ∧ ∫ ω, llr Q R ω ∂Q' = (klDiv Q R).toReal) ∧
      (R ≪ (μ.prod θ).prod ν → ∫ ω, Real.exp (payoff τ f g h Δ Γ ω) ∂R = 1 ∧
        IsGreatest (dualValues τ μ θ ν R Q) (klDiv Q R).toReal) := by
  have htfae := potentials_tfae hτ hm hR hQ
  have hPQ := (htfae.out 1 2).1 hQ'
  have hQlaw : Q ∈ (problem τ hm).laws := calibratedLaws_eq hm ▸ hQ.mem
  have hQP : Q ≪ (problem τ hm).prior :=
    CalibrationProblem.ac_prior_of_isEquivProd (C := problem τ hm) hR hQlaw.1 hQ.ac
  obtain ⟨hX, hV⟩ := isInteriorX_and_isInteriorV hτ hm hx₀ hμ hv₀ hθ hE
    (CalibrationProblem.ae_S_mem_body (nondegenerate_problem hτ hm) hQlaw hQP hPQ)
  exact ⟨(htfae.out 1 3).1 hQ', fun f g h Δ Γ H ↦
    integrable_potentials_of_isInterior hm hR hPR hX hV hQ hPQ H⟩

/-! ### Smiles with a small spread -/

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] in
/-- **The log contract has a positive price above the forward.** If `Y > 0` is random, the mean of
`log Y` is strictly below the logarithm of the mean. -/
theorem integral_log_lt_log_integral (hpos : ∀ᵐ y ∂ν, 0 < y) (h₁ : Integrable (fun y ↦ y) ν)
    (h₂ : Integrable Real.log ν) (h₃ : ∀ y, ν {y} < 1) :
    0 < ∫ y, y ∂ν ∧ ∫ y, Real.log y ∂ν < Real.log (∫ y, y ∂ν) := by
  set m := ∫ y, y ∂ν with hm
  have hm0 : 0 < m := by
    refine (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun y hy ↦ hy.le) h₁).2 ?_
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0) fun y hy ↦ ne_of_gt hy)
    rw [(mem_ae_iff_prob_eq_one measurableSet_Ioi).1 hpos]
    exact zero_lt_one
  -- the tangent of the logarithm at the mean is above it, and touches it at one point
  have hg : 0 ≤ᵐ[ν] fun y ↦ m⁻¹ * y + (Real.log m - 1) - Real.log y := by
    filter_upwards [hpos] with y hy
    have h := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.2 hm0) hy)
    rw [Real.log_mul (inv_pos.2 hm0).ne' hy.ne', Real.log_inv] at h
    change 0 ≤ _
    linarith
  have hi : Integrable (fun y ↦ m⁻¹ * y + (Real.log m - 1)) ν :=
    (h₁.const_mul _).add (integrable_const _)
  have hint : ∫ y, (m⁻¹ * y + (Real.log m - 1) - Real.log y) ∂ν = Real.log m -
      ∫ y, Real.log y ∂ν := by
    rw [integral_sub hi h₂, integral_add (h₁.const_mul _) (integrable_const _),
      integral_const_mul, ← hm, inv_mul_cancel₀ hm0.ne']
    simp
  refine ⟨hm0, sub_pos.1 (hint ▸ (integral_nonneg_of_ae hg).lt_of_ne' fun h ↦ (h₃ m).ne ?_)⟩
  refine (mem_ae_iff_prob_eq_one (measurableSet_singleton m)).1 ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hg (hi.sub h₂)).1 h, hpos] with y hy hy0
  by_contra hne
  have h := Real.log_lt_sub_one_of_pos (mul_pos (inv_pos.2 hm0) hy0)
    fun h ↦ hne (by field_simp at h; exact h)
  rw [Real.log_mul (inv_pos.2 hm0).ne' hy0.ne', Real.log_inv] at h
  change m⁻¹ * y + (Real.log m - 1) - Real.log y = 0 at hy
  linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] [IsProbabilityMeasure ν] in
/-- The mean of the curve is the point `S(m, v)` for the mean `m` of `Y` and the value `v` of the
VIX that prices the log contract if `X` is the constant `m`. -/
theorem integral_curve_eq_meanPoint (hτ : 0 < τ) (h₁ : Integrable (fun y ↦ y) ν)
    (h₂ : Integrable Real.log ν) (h₃ : ∫ y, Real.log y ∂ν ≤ Real.log (∫ y, y ∂ν)) :
    ∫ y, curve τ y ∂ν = meanPoint τ
      (∫ y, y ∂ν, √(2 / τ * (Real.log (∫ y, y ∂ν) - ∫ y, Real.log y ∂ν))) := by
  rw [integral_curve h₁ h₂, meanPoint_mk,
    Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.2 h₃))]
  congr 1
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure θ] in
/-- **A small spread of SPX at the first date and of the VIX is enough.** Let `Y > 0` have a law `ν`
that no two points carry, with a mean for `Y` and `log Y`, and let `0 < δ < 1`. Let `m` be the mean
of `Y` and `v₀ = √((2/τ) (log m - E[log Y]))`, the value of the VIX that prices the log contract if
`X` is the constant `m`. There are `ψ₁`, `ψ₂` and `ε > 0`, which depend on `ν`, `τ` and `δ` only,
with the following property. If `X` has the mean of `Y`, `V²` has the mean that the variance swap
asks for, and almost surely `|X - m| ≤ ε` and `|V - v₀| ≤ ε`, then the three laws are smiles and
`ψ₁`, `ψ₂` are calibrating weights for them. Liu (2026) has the example of a uniform `Y` on `[1, 4]`
and short intervals for `X` and `V²`. -/
theorem exists_isCalibratingWeight (hτ : 0 < τ) (hpos : ∀ᵐ y ∂ν, 0 < y)
    (h₁ : Integrable (fun y ↦ y) ν) (h₂ : Integrable Real.log ν)
    (h₃ : ∀ y₁ y₂ : ℝ, ν {y₁, y₂} < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (ψ₁ ψ₂ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ∀ (μ θ : Measure ℝ) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure θ], ∫ x, x ∂μ = ∫ y, y ∂ν →
      ∫ v, v ^ 2 ∂θ = -(2 / τ) * (∫ y, Real.log y ∂ν - ∫ x, Real.log x ∂μ) →
      (∀ᵐ x ∂μ, |x - ∫ y, y ∂ν| ≤ ε) →
      (∀ᵐ v ∂θ, |v - √(2 / τ * (Real.log (∫ y, y ∂ν) - ∫ y, Real.log y ∂ν))| ≤ ε) →
      IsSmile μ θ ν ∧ IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ δ := by
  obtain ⟨hm0, hJ⟩ := integral_log_lt_log_integral hpos h₁ h₂ fun y ↦ by simpa using h₃ y y
  have hcurve := integral_curve_eq_meanPoint hτ h₁ h₂ hJ.le
  set m := ∫ y, y ∂ν
  set v₀ := √(2 / τ * (Real.log m - ∫ y, Real.log y ∂ν))
  have hv₀ : 0 < v₀ := Real.sqrt_pos.2 (mul_pos (by positivity) (sub_pos.2 hJ))
  -- the weights and the radius for the problem in the plane
  have hm' : IsSmile ν (.dirac 0) ν :=
    ⟨hpos, by simp, hpos, h₁, h₂, by simp [integrable_dirac], h₁, h₂, h₃⟩
  obtain ⟨ψ, r, hψ, hr, H⟩ :=
    (nondegenerate_problem hτ hm').exists_isCalibratingWeight hδ hδ1
  obtain ⟨ψ₁, ψ₂, -, -, rfl⟩ := exists_eq_holding hψ
  -- `S` is continuous at `(m, v₀)`, where its value is the mean of the curve
  obtain ⟨s, hs, hbox⟩ :=
    Metric.continuousAt_iff.1 (continuousAt_meanPoint (τ := τ) (z := (m, v₀)) hm0) r hr
  refine ⟨ψ₁, ψ₂, min (s / 2) (min (m / 2) v₀), by positivity, fun μ θ _ _ hf hvs hX hV ↦ ?_⟩
  have hXI : ∀ᵐ x ∂μ, x ∈ Icc (m / 2) (3 * m / 2) := hX.mono fun x hx ↦ by
    have := abs_le.1 (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
    constructor <;> linarith
  have hVI : ∀ᵐ v ∂θ, v ∈ Icc 0 (2 * v₀) := hV.mono fun v hv ↦ by
    have := abs_le.1 (hv.trans ((min_le_right _ _).trans (min_le_right _ _)))
    constructor <;> linarith
  have hbdd {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a b : ℝ} (hρ : ∀ᵐ x ∂ρ, x ∈ Icc a b)
      {k : ℝ → ℝ} (hk : Measurable k) (hc : ContinuousOn k (Icc a b)) : Integrable k ρ := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact .of_bound hk.aestronglyMeasurable K (hρ.mono hK)
  have hsm : IsSmile μ θ ν :=
    { pos_X := hXI.mono fun x hx ↦ (half_pos hm0).trans_le hx.1
      nonneg_V := hVI.mono fun v hv ↦ hv.1
      pos_Y := hpos
      integrable_X := hbdd hXI measurable_id continuousOn_id
      integrable_log_X := hbdd hXI Real.measurable_log
        (Real.continuousOn_log.mono fun x hx ↦ ((half_pos hm0).trans_le hx.1).ne')
      integrable_sq_V := hbdd hVI (by fun_prop) (by fun_prop)
      integrable_Y := h₁
      integrable_log_Y := h₂
      three_points := h₃ }
  refine ⟨hsm, (isCalibratingWeight_iff hsm).2 (H (problem τ hsm) rfl rfl ?_ ?_)⟩
  · exact (integral_curve_eq_add_iff hsm).2 ⟨hf, hvs⟩
  · have hX' := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := θ) |>.ae hX
    have hV' := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := θ) |>.ae hV
    filter_upwards [hX', hV'] with z hz₁ hz₂
    have h : dist z (m, v₀) < s := (max_le (hz₁.trans (min_le_left _ _))
      (hz₂.trans (min_le_left _ _))).trans_lt (half_lt_self hs)
    have h' := (hbox h).le
    rwa [← hcurve, dist_eq_norm] at h'

end Smiles

end MathFinLib.SpxVix
