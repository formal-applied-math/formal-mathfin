/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFinLib.Probability.Dependence.HoeffdingCovariance
public import MathFinLib.Probability.Gaussian.GaussianMoments
public import MathFinLib.Probability.Gaussian.StandardNormal

/-!
# Attainable correlations of two lognormals

Let $X = e^{\sigma_1 Z_1}$ and $Y = e^{\sigma_2 Z_2}$ with $Z_1, Z_2$ standard normal.
For positive $\sigma_1, \sigma_2$ and any coupling of $(Z_1, Z_2)$, the Pearson
correlation of $(X, Y)$ is bounded between the
countermonotone and comonotone values (Bagaria, Theorem 18.2, eq. (18.3)):

$$\frac{e^{-\sigma_1\sigma_2} - 1}{\sqrt{(e^{\sigma_1^2} - 1)(e^{\sigma_2^2} - 1)}} \le
\mathrm{Corr}(X, Y) \le
\frac{e^{\sigma_1\sigma_2} - 1}{\sqrt{(e^{\sigma_1^2} - 1)(e^{\sigma_2^2} - 1)}},$$

and for $r^2 \le 1$ and nonzero $\sigma_1, \sigma_2$, the Gaussian coupling with parameter $r$ gives
(`corr_lognormal_gaussianCoupling`, eq. (18.4))

$$\mathrm{Corr}(X, Y) =
\frac{e^{r\,\sigma_1\sigma_2} - 1}{\sqrt{(e^{\sigma_1^2} - 1)(e^{\sigma_2^2} - 1)}}.$$

The Pearson correlation depends on the volatilities as well as the Gaussian coupling
parameter $r$. It can differ from $r$, though the formula gives zero at $r = 0$.

The marginals fix the means and variances. Only $E[XY]$ varies among the moments used
to compute the correlation. The correlation increases with this cross moment. Its extremes over
couplings with given margins are attained by the diagonal coupling $(Z, Z)$ and the
anti-diagonal coupling $(Z, -Z)$. Every joint distribution function lies between the $\min$ and
$\max(\cdot + \cdot - 1, 0)$ forms of the two, and covariance is monotone in the joint
distribution function (`covariance_le_covariance_of_cdf_le`, the covariance shape of the
Fréchet–Hoeffding bounds). Under the diagonal coupling the product is $e^{(\sigma_1+\sigma_2)Z}$
and under the anti-diagonal one $e^{(\sigma_1-\sigma_2)Z}$, so the Gaussian exponential moment
(`integral_exp_mul_gaussianReal`) gives the two ends. The Gaussian coupling is the library's
`bivariateNormalLaw r`, whose coordinate covariance is $r$
(`covariance_fst_snd_bivariateNormalLaw`); the pair's product is driven by the linear functional
$\sigma_1 q_1 + \sigma_2 q_2 \sim N(0, \sigma_1^2 + 2r\sigma_1\sigma_2 + \sigma_2^2)$
(`map_linear_bivariateNormalLaw`).

Scope notes, also in the corpus entry: the bounds are stated for positive volatilities, the
case of interest (for negative $\sigma$, replace $Z$ by $-Z$, which leaves the class of
couplings invariant; for opposite signs the printed two ends swap and the interval they bound
is empty). The Gaussian-coupling correlation is stated for nonzero volatilities, the condition
under which the variances it divides by are nonzero. The extremes are stated on the covariances;
the correlation bounds divide by the standard deviations, positive for positive volatilities.

## Main definitions

* `comonotoneStdNormalPair`: the law of `(Z, Z)` for `Z ~ N(0, 1)`, the comonotone (diagonal)
  coupling of two standard normals.
* `countermonotoneStdNormalPair`: the law of `(Z, -Z)`, the countermonotone (anti-diagonal)
  coupling.

## Main results

* `comonotoneStdNormalPair`, `countermonotoneStdNormalPair`: the two Fréchet–Hoeffding
  extremal couplings of two standard normals, the laws of `(Z, Z)` and `(Z, -Z)`.
* `real_quadrant_le_min`, `max_le_real_quadrant`: the Fréchet–Hoeffding bounds in coordinates,
  $\min(\Phi(c), \Phi(d))$ and $\max(\Phi(c) + \Phi(d) - 1, 0)$ on every quadrant.
* `memLp_exp_fst_of_margin`, `integral_exp_fst_of_margin`, `variance_exp_fst_of_margin` and the
  second-coordinate variants: the lognormal margin moments — square-integrability, mean
  $e^{\sigma^2/2}$, second moment $e^{2\sigma^2}$, variance $e^{\sigma^2}(e^{\sigma^2} - 1)$ —
  along any coupling with standard-normal margins.
* `cov_exp_pair_le_diagCoupling`: the covariance of the exponential pair under any coupling of
  two standard normals is at most the diagonal-coupling value
  $e^{(\sigma_1+\sigma_2)^2/2} - e^{(\sigma_1^2+\sigma_2^2)/2}$.
* `dualCoupling_le_cov_exp_pair`: it is at least the anti-diagonal value
  $e^{(\sigma_1-\sigma_2)^2/2} - e^{(\sigma_1^2+\sigma_2^2)/2}$.
* `corr_exp_stdNormalPair_bounds`: eq. (18.3), the correlation bounds.
* `cov_exp_pair_bivariateNormalLaw`: the covariance under the Gaussian coupling.
* `corr_lognormal_gaussianCoupling`: eq. (18.4), the Gaussian-coupling correlation.

## References

* [Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], Theorem 18.2
* [Embrechts, McNeil and Straumann (2002)][EmbrechtsMcNeilStraumann2002], §4.1, §5 (Example 5), §6.1
* [R. B. Nelsen, *An Introduction to Copulas*][Nelsen2006], Theorem 5.1.3
  (Kendall’s tau in the companion comparison with Pearson correlation).

## Tags

copula, attainable correlation, lognormal, Gaussian copula, Pearson correlation, comonotone,
countermonotone, MSC 62H05, MSC 91G10, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-! ### Lognormal square-integrability -/

/-- `exp(c·z)` is square-integrable against the standard normal, for every `c`: the lognormal
is in every $L^p$. -/
lemma memLp_exp_gaussianReal (c : ℝ) :
    MemLp (fun z : ℝ ↦ Real.exp (c * z)) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hsq : (fun z : ℝ ↦ (Real.exp (c * z)) ^ 2) = fun z : ℝ ↦ Real.exp ((2 * c) * z) := by
    funext z
    rw [sq, ← Real.exp_add, two_mul]
    ring
  rw [hsq]
  exact integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * c)

/-! ### Moments along a coupling with standard-normal margins -/

/-- `exp(σ·X)` is square-integrable whenever the margin of `X` is standard normal. -/
lemma memLp_exp_fst_of_margin {P : Measure (ℝ × ℝ)}
    (h : P.map Prod.fst = gaussianReal 0 1) (σ : ℝ) :
    MemLp (fun q : ℝ × ℝ ↦ Real.exp (σ * q.1)) 2 P := by
  have hg : (fun q : ℝ × ℝ ↦ Real.exp (σ * q.1))
      = (fun z : ℝ ↦ Real.exp (σ * z)) ∘ Prod.fst := rfl
  rw [hg, ← memLp_map_measure_iff (by fun_prop) (by fun_prop), h]
  exact memLp_exp_gaussianReal σ

/-- `exp(σ·Y)` is square-integrable whenever the margin of `Y` is standard normal. -/
lemma memLp_exp_snd_of_margin {P : Measure (ℝ × ℝ)}
    (h : P.map Prod.snd = gaussianReal 0 1) (σ : ℝ) :
    MemLp (fun q : ℝ × ℝ ↦ Real.exp (σ * q.2)) 2 P := by
  have hg : (fun q : ℝ × ℝ ↦ Real.exp (σ * q.2))
      = (fun z : ℝ ↦ Real.exp (σ * z)) ∘ Prod.snd := rfl
  rw [hg, ← memLp_map_measure_iff (by fun_prop) (by fun_prop), h]
  exact memLp_exp_gaussianReal σ

/-- The lognormal mean along a coupling: `E[exp(σ·X)] = exp(σ²/2)` whenever the margin of `X`
is standard normal. -/
lemma integral_exp_fst_of_margin {P : Measure (ℝ × ℝ)}
    (h : P.map Prod.fst = gaussianReal 0 1) (σ : ℝ) :
    ∫ q : ℝ × ℝ, Real.exp (σ * q.1) ∂P = Real.exp (σ ^ 2 / 2) := by
  have key : ∫ y, Real.exp (σ * y) ∂(P.map Prod.fst)
      = ∫ q : ℝ × ℝ, Real.exp (σ * q.1) ∂P := integral_map (by fun_prop) (by fun_prop)
  rw [← key, h, integral_exp_mul_gaussianReal σ 0 1]
  norm_num

/-- The lognormal second moment along a coupling: `E[exp(σ·X)²] = exp(2σ²)`. -/
lemma integral_exp_sq_fst_of_margin {P : Measure (ℝ × ℝ)}
    (h : P.map Prod.fst = gaussianReal 0 1) (σ : ℝ) :
    ∫ q : ℝ × ℝ, Real.exp (σ * q.1) ^ 2 ∂P = Real.exp (2 * σ ^ 2) := by
  have hsq : (fun q : ℝ × ℝ ↦ Real.exp (σ * q.1) ^ 2)
      = fun q : ℝ × ℝ ↦ Real.exp ((2 * σ) * q.1) := by
    funext q
    rw [sq, ← Real.exp_add, two_mul]
    ring
  have key : ∫ y, Real.exp ((2 * σ) * y) ∂(P.map Prod.fst)
      = ∫ q : ℝ × ℝ, Real.exp ((2 * σ) * q.1) ∂P := integral_map (by fun_prop) (by fun_prop)
  rw [hsq, ← key, h, integral_exp_mul_gaussianReal (2 * σ) 0 1]
  simp only [NNReal.coe_one]
  congr 1
  ring

/-- The lognormal mean along a coupling: `E[exp(σ·Y)] = exp(σ²/2)` whenever the margin of `Y`
is standard normal. -/
lemma integral_exp_snd_of_margin {P : Measure (ℝ × ℝ)}
    (h : P.map Prod.snd = gaussianReal 0 1) (σ : ℝ) :
    ∫ q : ℝ × ℝ, Real.exp (σ * q.2) ∂P = Real.exp (σ ^ 2 / 2) := by
  have key : ∫ y, Real.exp (σ * y) ∂(P.map Prod.snd)
      = ∫ q : ℝ × ℝ, Real.exp (σ * q.2) ∂P := integral_map (by fun_prop) (by fun_prop)
  rw [← key, h, integral_exp_mul_gaussianReal σ 0 1]
  norm_num

/-- The lognormal second moment along a coupling: `E[exp(σ·Y)²] = exp(2σ²)`. -/
lemma integral_exp_sq_snd_of_margin {P : Measure (ℝ × ℝ)}
    (h : P.map Prod.snd = gaussianReal 0 1) (σ : ℝ) :
    ∫ q : ℝ × ℝ, Real.exp (σ * q.2) ^ 2 ∂P = Real.exp (2 * σ ^ 2) := by
  have hsq : (fun q : ℝ × ℝ ↦ Real.exp (σ * q.2) ^ 2)
      = fun q : ℝ × ℝ ↦ Real.exp ((2 * σ) * q.2) := by
    funext q
    rw [sq, ← Real.exp_add, two_mul]
    ring
  have key : ∫ y, Real.exp ((2 * σ) * y) ∂(P.map Prod.snd)
      = ∫ q : ℝ × ℝ, Real.exp ((2 * σ) * q.2) ∂P := integral_map (by fun_prop) (by fun_prop)
  rw [hsq, ← key, h, integral_exp_mul_gaussianReal (2 * σ) 0 1]
  simp only [NNReal.coe_one]
  congr 1
  ring

/-- The variance of the lognormal margin `exp(σ·q.1)`: `exp(σ²)·(exp(σ²) − 1)`, positive for
`σ ≠ 0`. -/
lemma variance_exp_fst_of_margin {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h : P.map Prod.fst = gaussianReal 0 1) (σ : ℝ) :
    Var[fun q : ℝ × ℝ ↦ Real.exp (σ * q.1); P]
      = Real.exp (σ ^ 2) * (Real.exp (σ ^ 2) - 1) := by
  have hpi : ((fun q : ℝ × ℝ ↦ Real.exp (σ * q.1)) ^ 2)
      = (fun q : ℝ × ℝ ↦ Real.exp (σ * q.1) ^ 2) := rfl
  rw [variance_eq_sub (memLp_exp_fst_of_margin h σ), hpi, integral_exp_sq_fst_of_margin h σ,
    integral_exp_fst_of_margin h σ]
  have he : Real.exp (2 * σ ^ 2) = Real.exp (σ ^ 2) * Real.exp (σ ^ 2) := by
    rw [show 2 * σ ^ 2 = σ ^ 2 + σ ^ 2 from by ring, Real.exp_add]
  rw [he]
  have he2 : (Real.exp (σ ^ 2 / 2)) ^ 2 = Real.exp (σ ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he2]
  ring

/-- The variance of the lognormal margin `exp(σ·q.2)`. -/
lemma variance_exp_snd_of_margin {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h : P.map Prod.snd = gaussianReal 0 1) (σ : ℝ) :
    Var[fun q : ℝ × ℝ ↦ Real.exp (σ * q.2); P]
      = Real.exp (σ ^ 2) * (Real.exp (σ ^ 2) - 1) := by
  have hpi : ((fun q : ℝ × ℝ ↦ Real.exp (σ * q.2)) ^ 2)
      = (fun q : ℝ × ℝ ↦ Real.exp (σ * q.2) ^ 2) := rfl
  rw [variance_eq_sub (memLp_exp_snd_of_margin h σ), hpi, integral_exp_sq_snd_of_margin h σ,
    integral_exp_snd_of_margin h σ]
  have he : Real.exp (2 * σ ^ 2) = Real.exp (σ ^ 2) * Real.exp (σ ^ 2) := by
    rw [show 2 * σ ^ 2 = σ ^ 2 + σ ^ 2 from by ring, Real.exp_add]
  rw [he]
  have he2 : (Real.exp (σ ^ 2 / 2)) ^ 2 = Real.exp (σ ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he2]
  ring

/-! ### The two extreme couplings of two standard normals -/

/-- The **comonotone pair of standard normals**: the law of `(Z, Z)` for `Z ~ N(0, 1)`, whose
distribution function is the upper Fréchet–Hoeffding bound $\min(\Phi(c), \Phi(d))$
(`comonotonePair_real_Iic_prod`). Both margins are the standard normal
(`comonotonePair_map_fst`, `comonotonePair_map_snd`). -/
noncomputable abbrev comonotoneStdNormalPair : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).map (fun z : ℝ ↦ (z, z))

/-- The **countermonotone pair of standard normals**: the law of `(Z, -Z)` for `Z ~ N(0, 1)`,
whose distribution function is the lower Fréchet–Hoeffding bound
$\max(\Phi(c) + \Phi(d) - 1, 0)$ (`countermonotonePair_real_Iic_prod`). Both margins are the
standard normal (`countermonotonePair_map_fst`, `countermonotonePair_map_snd`). -/
noncomputable abbrev countermonotoneStdNormalPair : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z))

/-- The comonotone pair's first margin is the standard normal. -/
lemma comonotonePair_map_fst :
    comonotoneStdNormalPair.map Prod.fst = gaussianReal 0 1 := by
  have hunfold : comonotoneStdNormalPair = (gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)) := rfl
  rw [hunfold]
  have hid : (Prod.fst ∘ (fun z : ℝ ↦ (z, z))) = id := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]

/-- The comonotone pair's second margin is the standard normal. -/
lemma comonotonePair_map_snd :
    comonotoneStdNormalPair.map Prod.snd = gaussianReal 0 1 := by
  have hunfold : comonotoneStdNormalPair = (gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)) := rfl
  rw [hunfold]
  have hid : (Prod.snd ∘ (fun z : ℝ ↦ (z, z))) = id := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]

/-- The countermonotone pair's first margin is the standard normal. -/
lemma countermonotonePair_map_fst :
    countermonotoneStdNormalPair.map Prod.fst = gaussianReal 0 1 := by
  have hunfold : countermonotoneStdNormalPair = (gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)) := rfl
  rw [hunfold]
  have hid : (Prod.fst ∘ (fun z : ℝ ↦ (z, -z))) = id := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]

/-- The countermonotone pair's second margin is the standard normal: the law of `-Z` for
standard-normal `Z` is the standard normal itself. -/
lemma countermonotonePair_map_snd :
    countermonotoneStdNormalPair.map Prod.snd = gaussianReal 0 1 := by
  have hunfold : countermonotoneStdNormalPair = (gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)) := rfl
  rw [hunfold]
  have hid : (Prod.snd ∘ (fun z : ℝ ↦ (z, -z))) = (fun z : ℝ ↦ -z) := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop), hid, gaussianReal_map_neg, neg_zero]

/-- Joint distribution function of the comonotone pair: the upper Fréchet–Hoeffding bound
$\min(\Phi(c), \Phi(d))$, exactly. -/
lemma comonotonePair_real_Iic_prod (c d : ℝ) :
    comonotoneStdNormalPair.real (Set.Iic c ×ˢ Set.Iic d)
      = min ((gaussianReal 0 1).real (Set.Iic c)) ((gaussianReal 0 1).real (Set.Iic d)) := by
  have hunfold : comonotoneStdNormalPair = (gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)) := rfl
  rw [hunfold]
  have hpre : ((fun z : ℝ ↦ (z, z)) ⁻¹' (Set.Iic c ×ˢ Set.Iic d)) = Set.Iic c ∩ Set.Iic d := rfl
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic), hpre]
  rcases le_total c d with h | h
  · rw [Set.inter_eq_self_of_subset_left (Set.Iic_subset_Iic.2 h)]
    exact (min_eq_left (measureReal_mono (Set.Iic_subset_Iic.2 h))).symm
  · rw [Set.inter_eq_self_of_subset_right (Set.Iic_subset_Iic.2 h)]
    exact (min_eq_right (measureReal_mono (Set.Iic_subset_Iic.2 h))).symm

/-- Joint distribution function of the countermonotone pair: the lower Fréchet–Hoeffding bound
$\max(\Phi(c) + \Phi(d) - 1, 0)$, exactly. The proof uses that the standard normal puts no mass
on singletons and that $\Phi$ is nondecreasing (`Phi_neg`). -/
lemma countermonotonePair_real_Iic_prod (c d : ℝ) :
    countermonotoneStdNormalPair.real (Set.Iic c ×ˢ Set.Iic d)
      = max ((gaussianReal 0 1).real (Set.Iic c) + (gaussianReal 0 1).real (Set.Iic d) - 1) 0 := by
  have hunfold : countermonotoneStdNormalPair = (gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)) := rfl
  rw [hunfold]
  have hns : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hpre : ((fun z : ℝ ↦ (z, -z)) ⁻¹' (Set.Iic c ×ˢ Set.Iic d)) = Set.Icc (-d) c := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic), hpre]
  have hPhi : ∀ x : ℝ, (gaussianReal 0 1).real (Set.Iic x) = Phi x := fun x ↦ (cdf_eq_real _ x).symm
  rcases le_or_gt (-d) c with hle | hgt
  · -- `−d ≤ c`: the quadrant meets the line in `Icc (−d, c) = Iic c \ Iio (−d)`
    have hdiff : (Set.Icc (-d) c : Set ℝ) = Set.Iic c \ Set.Iio (-d) := by
      ext z
      simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
    have hsub : Set.Iio (-d) ⊆ Set.Iic c := fun z hz => le_trans (le_of_lt hz) hle
    have hIio : (gaussianReal 0 1).real (Set.Iio (-d)) = (gaussianReal 0 1).real (Set.Iic (-d)) :=
      measureReal_congr (Iio_ae_eq_Iic' (by simp))
    have hid : (gaussianReal 0 1).real (Set.Iic c \ Set.Iio (-d))
        + (gaussianReal 0 1).real (Set.Iic c ∩ Set.Iio (-d))
        = (gaussianReal 0 1).real (Set.Iic c) :=
      measureReal_sdiff_add_inter (measurableSet_Iio)
    rw [Set.inter_eq_self_of_subset_right hsub] at hid
    have hmono : (gaussianReal 0 1).real (Set.Iic (-d)) ≤ (gaussianReal 0 1).real (Set.Iic c) :=
      measureReal_mono (Set.Iic_subset_Iic.2 hle)
    rw [hPhi (-d), hPhi c, Phi_neg] at hmono
    have hA : (gaussianReal 0 1).real (Set.Icc (-d) c)
        = (gaussianReal 0 1).real (Set.Iic c) - (gaussianReal 0 1).real (Set.Iio (-d)) := by
      rw [hdiff]
      linarith
    rw [hA, hIio, hPhi (-d), hPhi c, hPhi d, Phi_neg, max_eq_left (by linarith)]
    ring
  · -- `c < −d`: the quadrant is empty and `Φ(c) + Φ(d) − 1 < 0`
    have hmono : (gaussianReal 0 1).real (Set.Iic c) ≤ (gaussianReal 0 1).real (Set.Iic (-d)) :=
      measureReal_mono (Set.Iic_subset_Iic.2 (by linarith))
    rw [hPhi (-d), hPhi c, Phi_neg] at hmono
    rw [Set.Icc_eq_empty (by linarith), measureReal_empty, hPhi c, hPhi d,
      max_eq_right (by linarith)]

/-- Covariance of the exponential pair under the comonotone pair: the printed upper extreme
$e^{(\sigma_1+\sigma_2)^2/2} - e^{(\sigma_1^2+\sigma_2^2)/2}$ (Bagaria, Thm 18.2, the
$Z_2 = Z_1$ computation). -/
lemma cov_exp_pair_comonotonePair (σ₁ σ₂ : ℝ) :
    cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2);
        comonotoneStdNormalPair]
      = Real.exp ((σ₁ + σ₂) ^ 2 / 2) - Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) := by
  have hunfold : comonotoneStdNormalPair = (gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)) := rfl
  rw [hunfold]
  rw [covariance_eq_sub (memLp_exp_fst_of_margin comonotonePair_map_fst σ₁)
    (memLp_exp_snd_of_margin comonotonePair_map_snd σ₂)]
  simp only [Pi.mul_apply]
  have key : ∫ q : ℝ × ℝ, Real.exp (σ₁ * q.1) * Real.exp (σ₂ * q.2)
        ∂((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)))
      = Real.exp ((σ₁ + σ₂) ^ 2 / 2) := by
    refine Eq.trans (integral_map (by fun_prop) (by fun_prop)) ?_
    rw [integral_congr_ae (ae_of_all _ (fun x : ℝ ↦
      show Real.exp (σ₁ * x) * Real.exp (σ₂ * x) = Real.exp ((σ₁ + σ₂) * x) by
        rw [← Real.exp_add]; ring)), integral_exp_mul_gaussianReal _ 0 1]
    norm_num
  have key1 : ∫ q : ℝ × ℝ, Real.exp (σ₁ * q.1) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)))
      = ∫ x, Real.exp (σ₁ * x) ∂(gaussianReal 0 1) := integral_map (by fun_prop) (by fun_prop)
  have key2 : ∫ q : ℝ × ℝ, Real.exp (σ₂ * q.2) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)))
      = ∫ x, Real.exp (σ₂ * x) ∂(gaussianReal 0 1) := integral_map (by fun_prop) (by fun_prop)
  rw [key, key1, key2, integral_exp_mul_gaussianReal _ 0 1, integral_exp_mul_gaussianReal _ 0 1]
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
  rw [show Real.exp (σ₁ ^ 2 / 2) * Real.exp (σ₂ ^ 2 / 2)
      = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) from by rw [← Real.exp_add]; ring]

/-- Covariance of the exponential pair under the countermonotone pair: the printed lower
extreme $e^{(\sigma_1-\sigma_2)^2/2} - e^{(\sigma_1^2+\sigma_2^2)/2}$ (the $Z_2 = -Z_1$
computation). -/
lemma cov_exp_pair_countermonotonePair (σ₁ σ₂ : ℝ) :
    cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2);
        countermonotoneStdNormalPair]
      = Real.exp ((σ₁ - σ₂) ^ 2 / 2) - Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) := by
  have hunfold : countermonotoneStdNormalPair = (gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)) := rfl
  rw [hunfold]
  rw [covariance_eq_sub (memLp_exp_fst_of_margin countermonotonePair_map_fst σ₁)
    (memLp_exp_snd_of_margin countermonotonePair_map_snd σ₂)]
  simp only [Pi.mul_apply]
  have key : ∫ q : ℝ × ℝ, Real.exp (σ₁ * q.1) * Real.exp (σ₂ * q.2)
        ∂((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)))
      = Real.exp ((σ₁ - σ₂) ^ 2 / 2) := by
    refine Eq.trans (integral_map (by fun_prop) (by fun_prop)) ?_
    rw [integral_congr_ae (ae_of_all _ (fun x : ℝ ↦
      show Real.exp (σ₁ * x) * Real.exp (σ₂ * -x) = Real.exp ((σ₁ - σ₂) * x) by
        rw [← Real.exp_add]; ring)), integral_exp_mul_gaussianReal _ 0 1]
    norm_num
  have key1 : ∫ q : ℝ × ℝ, Real.exp (σ₁ * q.1) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)))
      = ∫ x, Real.exp (σ₁ * x) ∂(gaussianReal 0 1) := integral_map (by fun_prop) (by fun_prop)
  have key2 : ∫ q : ℝ × ℝ, Real.exp (σ₂ * q.2) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)))
      = ∫ x, Real.exp (σ₂ * -x) ∂(gaussianReal 0 1) := integral_map (by fun_prop) (by fun_prop)
  rw [key, key1, key2, integral_congr_ae (ae_of_all _ (fun x : ℝ ↦
    (show Real.exp (σ₂ * -x) = Real.exp (-σ₂ * x) from by ring))),
    integral_exp_mul_gaussianReal _ 0 1, integral_exp_mul_gaussianReal _ 0 1]
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
  rw [show Real.exp ((-σ₂) ^ 2 / 2) = Real.exp (σ₂ ^ 2 / 2) from by congr 1; ring,
    show Real.exp (σ₁ ^ 2 / 2) * Real.exp (σ₂ ^ 2 / 2)
      = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) from by rw [← Real.exp_add]; ring]

/-! ### The coupling bounds (eq. (18.3)) -/

/-- The Fréchet–Hoeffding upper bound in coordinates: a coupling of two standard normals assigns
at most $\min(\Phi(c), \Phi(d))$ to the quadrant $(-\infty, c] \times (-\infty, d]$. -/
lemma real_quadrant_le_min {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h₁ : P.map Prod.fst = gaussianReal 0 1) (h₂ : P.map Prod.snd = gaussianReal 0 1) (c d : ℝ) :
    P.real (Prod.fst ⁻¹' (Set.Iic c) ∩ Prod.snd ⁻¹' (Set.Iic d))
      ≤ min ((gaussianReal 0 1).real (Set.Iic c)) ((gaussianReal 0 1).real (Set.Iic d)) := by
  have hsub1 : P.real (Prod.fst ⁻¹' (Set.Iic c) ∩ Prod.snd ⁻¹' (Set.Iic d))
      ≤ P.real (Prod.fst ⁻¹' (Set.Iic c)) := measureReal_mono Set.inter_subset_left
  have hsub2 : P.real (Prod.fst ⁻¹' (Set.Iic c) ∩ Prod.snd ⁻¹' (Set.Iic d))
      ≤ P.real (Prod.snd ⁻¹' (Set.Iic d)) := measureReal_mono Set.inter_subset_right
  have m1 : P.real (Prod.fst ⁻¹' (Set.Iic c)) = (gaussianReal 0 1).real (Set.Iic c) := by
    rw [← map_measureReal_apply measurable_fst measurableSet_Iic, h₁]
  have m2 : P.real (Prod.snd ⁻¹' (Set.Iic d)) = (gaussianReal 0 1).real (Set.Iic d) := by
    rw [← map_measureReal_apply measurable_snd measurableSet_Iic, h₂]
  rw [m1] at hsub1
  rw [m2] at hsub2
  exact le_min hsub1 hsub2

/-- The Fréchet–Hoeffding lower bound in coordinates: a coupling of two standard normals assigns
at least $\max(\Phi(c) + \Phi(d) - 1, 0)$ to the quadrant. -/
lemma max_le_real_quadrant {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h₁ : P.map Prod.fst = gaussianReal 0 1) (h₂ : P.map Prod.snd = gaussianReal 0 1) (c d : ℝ) :
    max ((gaussianReal 0 1).real (Set.Iic c) + (gaussianReal 0 1).real (Set.Iic d) - 1) 0
      ≤ P.real (Prod.fst ⁻¹' (Set.Iic c) ∩ Prod.snd ⁻¹' (Set.Iic d)) := by
  have hP0 : 0 ≤ P.real (Prod.fst ⁻¹' (Set.Iic c) ∩ Prod.snd ⁻¹' (Set.Iic d)) :=
    measureReal_nonneg
  have hA : P.real (Prod.fst ⁻¹' (Set.Iic c)) = (gaussianReal 0 1).real (Set.Iic c) := by
    rw [← map_measureReal_apply measurable_fst measurableSet_Iic, h₁]
  have hB : P.real (Prod.snd ⁻¹' (Set.Iic d)) = (gaussianReal 0 1).real (Set.Iic d) := by
    rw [← map_measureReal_apply measurable_snd measurableSet_Iic, h₂]
  have hf : ∀ S : Set (ℝ × ℝ), P S ≠ ⊤ := by
    intro S
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (subset_univ S)) ?_)
    rw [measure_univ]
    simp
  have hunion : P.real (Prod.fst ⁻¹' (Set.Iic c) ∪ Prod.snd ⁻¹' (Set.Iic d))
      + P.real (Prod.fst ⁻¹' (Set.Iic c) ∩ Prod.snd ⁻¹' (Set.Iic d))
      = P.real (Prod.fst ⁻¹' (Set.Iic c)) + P.real (Prod.snd ⁻¹' (Set.Iic d)) :=
    measureReal_union_add_inter (measurableSet_Iic.preimage measurable_snd) (h₁ := hf _)
      (h₂ := hf _)
  have huniv : P.real (Prod.fst ⁻¹' (Set.Iic c) ∪ Prod.snd ⁻¹' (Set.Iic d)) ≤ 1 :=
    le_trans (measureReal_mono (subset_univ _)) probReal_univ.le
  rcases le_or_gt 0 ((gaussianReal 0 1).real (Set.Iic c)
      + (gaussianReal 0 1).real (Set.Iic d) - 1) with hpos | hneg
  · rw [max_eq_left hpos]
    rw [hA, hB] at hunion
    linarith
  · rw [max_eq_right (by linarith)]
    exact hP0

/-- The exponential quadrant `{q | exp(σ₁·q.1) ≤ s ∧ exp(σ₂·q.2) ≤ t}`, for positive
volatilities and positive levels, is the Gaussian quadrant at `(log s / σ₁, log t / σ₂)`. -/
lemma real_exp_quadrant_eq {σ₁ σ₂ s t : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hs : 0 < s)
    (ht : 0 < t) :
    {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t}
      = Prod.fst ⁻¹' (Set.Iic (Real.log s / σ₁)) ∩ Prod.snd ⁻¹' (Set.Iic (Real.log t / σ₂)) := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
  constructor
  · rintro ⟨ha, hb⟩
    rw [← Real.exp_log hs, Real.exp_le_exp, mul_comm σ₁ q.1, ← le_div_iff₀ hσ₁] at ha
    rw [← Real.exp_log ht, Real.exp_le_exp, mul_comm σ₂ q.2, ← le_div_iff₀ hσ₂] at hb
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    have ha' : Real.exp (σ₁ * q.1) ≤ s := by
      rw [← Real.exp_log hs, Real.exp_le_exp, mul_comm σ₁ q.1]
      exact (le_div_iff₀ hσ₁).mp ha
    have hb' : Real.exp (σ₂ * q.2) ≤ t := by
      rw [← Real.exp_log ht, Real.exp_le_exp, mul_comm σ₂ q.2]
      exact (le_div_iff₀ hσ₂).mp hb
    exact ⟨ha', hb'⟩

/-- **The comonotone covariance bound** (eq. (18.3), upper): under any coupling of two standard
normals, the covariance of the exponential pair is at most the diagonal-coupling value, the
covariance under `comonotoneStdNormalPair` (`cov_exp_pair_comonotonePair`). The log-transform
needs positive volatilities. -/
theorem cov_exp_pair_le_diagCoupling {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h₁ : P.map Prod.fst = gaussianReal 0 1) (h₂ : P.map Prod.snd = gaussianReal 0 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P]
      ≤ Real.exp ((σ₁ + σ₂) ^ 2 / 2) - Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) := by
  have hf : (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1))
      = (fun z : ℝ ↦ Real.exp (σ₁ * z)) ∘ Prod.fst := rfl
  have e1 : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1)) P
      = Measure.map (fun z : ℝ ↦ Real.exp (σ₁ * z)) (gaussianReal 0 1) := by
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), h₁]
  have e2 : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1))
        ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)))
      = Measure.map (fun z : ℝ ↦ Real.exp (σ₁ * z)) (gaussianReal 0 1) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hlawX : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1)) P
      = Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1))
          ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z))) := e1.trans e2.symm
  have hf' : (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2))
      = (fun z : ℝ ↦ Real.exp (σ₂ * z)) ∘ Prod.snd := rfl
  have e3 : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2)) P
      = Measure.map (fun z : ℝ ↦ Real.exp (σ₂ * z)) (gaussianReal 0 1) := by
    rw [hf', ← Measure.map_map (by fun_prop) (by fun_prop), h₂]
  have e4 : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2))
        ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z)))
      = Measure.map (fun z : ℝ ↦ Real.exp (σ₂ * z)) (gaussianReal 0 1) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hlawY : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2)) P
      = Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2))
          ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z))) := e3.trans e4.symm
  refine le_trans (covariance_le_covariance_of_cdf_le
    (memLp_exp_fst_of_margin h₁ σ₁) (memLp_exp_snd_of_margin h₂ σ₂)
    (memLp_exp_fst_of_margin comonotonePair_map_fst σ₁)
    (memLp_exp_snd_of_margin comonotonePair_map_snd σ₂) hlawX hlawY ?_) ?_
  · intro s t
    rcases le_or_gt 0 s with hs | hs
    · rcases le_or_gt 0 t with ht | ht
      · rcases eq_or_lt_of_le hs with heq | hs'
        · have hE : {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t} = ∅ :=
            Set.eq_empty_iff_forall_notMem.2 fun _q hq =>
              absurd hq.1 (not_le.2 (lt_of_le_of_lt heq.symm.le (Real.exp_pos _)))
          rw [hE, measureReal_empty, measureReal_empty]
        · rcases eq_or_lt_of_le ht with heqt | ht'
          · have hE : {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t} = ∅ :=
              Set.eq_empty_iff_forall_notMem.2 fun _q hq =>
                absurd hq.2 (not_le.2 (lt_of_le_of_lt heqt.symm.le (Real.exp_pos _)))
            rw [hE, measureReal_empty, measureReal_empty]
          · rw [real_exp_quadrant_eq hσ₁ hσ₂ hs' ht']
            have hsets : ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z))).real
                (Prod.fst ⁻¹' (Set.Iic (Real.log s / σ₁))
                  ∩ Prod.snd ⁻¹' (Set.Iic (Real.log t / σ₂)))
              = ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, z))).real
                  (Set.Iic (Real.log s / σ₁) ×ˢ Set.Iic (Real.log t / σ₂)) := rfl
            rw [hsets]
            exact le_trans (real_quadrant_le_min h₁ h₂ _ _)
              (comonotonePair_real_Iic_prod _ _).ge
      · have hE : {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun _q hq =>
            absurd hq.2 (not_le.2 (lt_of_le_of_lt (le_of_lt ht) (Real.exp_pos _)))
        rw [hE, measureReal_empty, measureReal_empty]
    · have hE : {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _q hq =>
          absurd hq.1 (not_le.2 (lt_of_le_of_lt (le_of_lt hs) (Real.exp_pos _)))
      rw [hE, measureReal_empty, measureReal_empty]
  · rw [cov_exp_pair_comonotonePair σ₁ σ₂]

/-- **The countermonotone covariance bound** (eq. (18.3), lower): under any coupling of two
standard normals, the covariance of the exponential pair is at least the anti-diagonal value,
the covariance under `countermonotoneStdNormalPair` (`cov_exp_pair_countermonotonePair`). -/
theorem dualCoupling_le_cov_exp_pair {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h₁ : P.map Prod.fst = gaussianReal 0 1) (h₂ : P.map Prod.snd = gaussianReal 0 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Real.exp ((σ₁ - σ₂) ^ 2 / 2) - Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2)
      ≤ cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P] := by
  have hf : (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1))
      = (fun z : ℝ ↦ Real.exp (σ₁ * z)) ∘ Prod.fst := rfl
  have e1 : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1))
        ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)))
      = Measure.map (fun z : ℝ ↦ Real.exp (σ₁ * z)) (gaussianReal 0 1) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have e2 : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1)) P
      = Measure.map (fun z : ℝ ↦ Real.exp (σ₁ * z)) (gaussianReal 0 1) := by
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), h₁]
  have hlawX : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1))
      ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)))
      = Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1)) P := e1.trans e2.symm
  have hf' : (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2))
      = (fun z : ℝ ↦ Real.exp (σ₂ * z)) ∘ Prod.snd := rfl
  have e3 : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2))
        ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)))
      = Measure.map (fun z : ℝ ↦ Real.exp (σ₂ * z)) (gaussianReal 0 1) := by
    have e3a : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2))
          ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)))
        = Measure.map (fun z : ℝ ↦ Real.exp (σ₂ * -z)) (gaussianReal 0 1) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    have e3b : Measure.map (fun z : ℝ ↦ Real.exp (σ₂ * -z)) (gaussianReal 0 1)
        = Measure.map (fun z : ℝ ↦ Real.exp (σ₂ * z)) (gaussianReal 0 1) := by
      have hcomp : ((fun z : ℝ ↦ Real.exp (σ₂ * -z)) ∘ fun z : ℝ ↦ -z)
          = fun z : ℝ ↦ Real.exp (σ₂ * z) := by
        funext z
        exact congrArg (fun s : ℝ ↦ Real.exp (σ₂ * s)) (neg_neg z)
      have h1 : Measure.map (fun z : ℝ ↦ Real.exp (σ₂ * -z))
            ((gaussianReal 0 1).map (fun z : ℝ ↦ -z))
          = Measure.map ((fun z : ℝ ↦ Real.exp (σ₂ * -z)) ∘ fun z : ℝ ↦ -z)
              (gaussianReal 0 1) :=
        (Measure.map_map (g := fun z : ℝ ↦ Real.exp (σ₂ * -z))
            (f := fun z : ℝ ↦ -z)
            (by fun_prop) (by fun_prop))
      rw [gaussianReal_map_neg, neg_zero] at h1
      rw [h1, hcomp]
    exact e3a.trans e3b
  have e4 : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2)) P
      = Measure.map (fun z : ℝ ↦ Real.exp (σ₂ * z)) (gaussianReal 0 1) := by
    rw [hf', ← Measure.map_map (by fun_prop) (by fun_prop), h₂]
  have hlawY : Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2))
      ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z)))
      = Measure.map (fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2)) P := e3.trans e4.symm
  refine le_trans ?_ (covariance_le_covariance_of_cdf_le
    (memLp_exp_fst_of_margin countermonotonePair_map_fst σ₁)
    (memLp_exp_snd_of_margin countermonotonePair_map_snd σ₂)
    (memLp_exp_fst_of_margin h₁ σ₁) (memLp_exp_snd_of_margin h₂ σ₂) hlawX hlawY ?_)
  · rw [cov_exp_pair_countermonotonePair σ₁ σ₂]
  · intro s t
    rcases le_or_gt 0 s with hs | hs
    · rcases le_or_gt 0 t with ht | ht
      · rcases eq_or_lt_of_le hs with heq | hs'
        · have hE : {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t} = ∅ :=
            Set.eq_empty_iff_forall_notMem.2 fun _q hq =>
              absurd hq.1 (not_le.2 (lt_of_le_of_lt heq.symm.le (Real.exp_pos _)))
          rw [hE, measureReal_empty, measureReal_empty]
        · rcases eq_or_lt_of_le ht with heqt | ht'
          · have hE : {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t} = ∅ :=
              Set.eq_empty_iff_forall_notMem.2 fun _q hq =>
                absurd hq.2 (not_le.2 (lt_of_le_of_lt heqt.symm.le (Real.exp_pos _)))
            rw [hE, measureReal_empty, measureReal_empty]
          · rw [real_exp_quadrant_eq hσ₁ hσ₂ hs' ht']
            have hsets : ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z))).real
                (Prod.fst ⁻¹' (Set.Iic (Real.log s / σ₁))
                  ∩ Prod.snd ⁻¹' (Set.Iic (Real.log t / σ₂)))
              = ((gaussianReal 0 1).map (fun z : ℝ ↦ (z, -z))).real
                  (Set.Iic (Real.log s / σ₁) ×ˢ Set.Iic (Real.log t / σ₂)) := rfl
            rw [hsets, countermonotonePair_real_Iic_prod]
            exact max_le_real_quadrant h₁ h₂ _ _
      · have hE : {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun _q hq =>
            absurd hq.2 (not_le.2 (lt_of_le_of_lt (le_of_lt ht) (Real.exp_pos _)))
        rw [hE, measureReal_empty, measureReal_empty]
    · have hE : {q : ℝ × ℝ | Real.exp (σ₁ * q.1) ≤ s ∧ Real.exp (σ₂ * q.2) ≤ t} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _q hq =>
          absurd hq.1 (not_le.2 (lt_of_le_of_lt (le_of_lt hs) (Real.exp_pos _)))
      rw [hE, measureReal_empty, measureReal_empty]

/-- The standard deviation of the exponential pair under a coupling with standard-normal
margins: $e^{(\sigma_1^2+\sigma_2^2)/2}\sqrt{(e^{\sigma_1^2}-1)(e^{\sigma_2^2}-1)}$. -/
lemma sqrt_variance_exp_pair {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h₁ : P.map Prod.fst = gaussianReal 0 1) (h₂ : P.map Prod.snd = gaussianReal 0 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) :
    Real.sqrt (Var[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1); P]
        * Var[fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P])
      = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2)
        * Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1)) := by
  have hpos₁ : 0 < σ₁ ^ 2 := sq_pos_of_ne_zero hσ₁
  have hpos₂ : 0 < σ₂ ^ 2 := sq_pos_of_ne_zero hσ₂
  have hgt1₁ : 0 < Real.exp (σ₁ ^ 2) - 1 := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 hpos₁
  have hgt1₂ : 0 < Real.exp (σ₂ ^ 2) - 1 := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 hpos₂
  rw [variance_exp_fst_of_margin h₁ σ₁, variance_exp_snd_of_margin h₂ σ₂,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    ← Real.exp_half (σ₁ ^ 2), ← Real.exp_half (σ₂ ^ 2), Real.sqrt_mul hgt1₁.le]
  rw [show Real.exp (σ₁ ^ 2 / 2) * Real.sqrt (Real.exp (σ₁ ^ 2) - 1)
        * (Real.exp (σ₂ ^ 2 / 2) * Real.sqrt (Real.exp (σ₂ ^ 2) - 1))
      = (Real.exp (σ₁ ^ 2 / 2) * Real.exp (σ₂ ^ 2 / 2))
        * (Real.sqrt (Real.exp (σ₁ ^ 2) - 1) * Real.sqrt (Real.exp (σ₂ ^ 2) - 1)) from by ring,
    show Real.exp (σ₁ ^ 2 / 2) * Real.exp (σ₂ ^ 2 / 2)
      = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) from by rw [← Real.exp_add]; ring]

/-- **Attainable lognormal correlations** (Bagaria, Theorem 18.2, eq. (18.3)): for any coupling
of two standard normals, with positive volatilities, the Pearson correlation of
$X = e^{\sigma_1 Z_1}$, $Y = e^{\sigma_2 Z_2}$ lies between the countermonotone and comonotone
values $(e^{\mp\sigma_1\sigma_2} - 1)/\sqrt{(e^{\sigma_1^2}-1)(e^{\sigma_2^2}-1)}$. The extremes
are stated on the covariances in `cov_exp_pair_le_diagCoupling` and
`dualCoupling_le_cov_exp_pair`; this theorem divides by the (positive) standard deviations. -/
theorem corr_exp_stdNormalPair_bounds {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (h₁ : P.map Prod.fst = gaussianReal 0 1) (h₂ : P.map Prod.snd = gaussianReal 0 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (Real.exp (-(σ₁ * σ₂)) - 1) / Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1))
      ≤ cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P]
        / Real.sqrt (Var[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1); P]
          * Var[fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P])
      ∧ cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P]
        / Real.sqrt (Var[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1); P]
          * Var[fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P])
      ≤ (Real.exp (σ₁ * σ₂) - 1)
        / Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1)) := by
  have hpos₁ : 0 < σ₁ ^ 2 := sq_pos_of_ne_zero hσ₁.ne'
  have hpos₂ : 0 < σ₂ ^ 2 := sq_pos_of_ne_zero hσ₂.ne'
  have hgt1₁ : 0 < Real.exp (σ₁ ^ 2) - 1 := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 hpos₁
  have hgt1₂ : 0 < Real.exp (σ₂ ^ 2) - 1 := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 hpos₂
  have hD := sqrt_variance_exp_pair h₁ h₂ hσ₁.ne' hσ₂.ne'
  have hDpos : 0 < Real.sqrt (Var[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1); P]
      * Var[fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P]) := by
    refine Real.sqrt_pos.2 ?_
    rw [variance_exp_fst_of_margin h₁ σ₁, variance_exp_snd_of_margin h₂ σ₂]
    exact mul_pos (mul_pos (Real.exp_pos _) hgt1₁) (mul_pos (Real.exp_pos _) hgt1₂)
  have hS : 0 < Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1)) :=
    Real.sqrt_pos.2 (mul_pos hgt1₁ hgt1₂)
  constructor
  · have hshift : (σ₁ - σ₂) ^ 2 / 2 = (σ₁ ^ 2 + σ₂ ^ 2) / 2 + -(σ₁ * σ₂) := by ring
    have headd : Real.exp ((σ₁ - σ₂) ^ 2 / 2)
        = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * Real.exp (-(σ₁ * σ₂)) := by
      rw [hshift, Real.exp_add]
    have hb := dualCoupling_le_cov_exp_pair h₁ h₂ hσ₁ hσ₂
    rw [headd] at hb
    have hb2 : Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * (Real.exp (-(σ₁ * σ₂)) - 1)
        ≤ cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P] := by
      linear_combination hb
    rw [div_le_div_iff₀ hS hDpos, hD]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _))
    ring
  · have hshift : (σ₁ + σ₂) ^ 2 / 2 = (σ₁ ^ 2 + σ₂ ^ 2) / 2 + σ₁ * σ₂ := by ring
    have headd : Real.exp ((σ₁ + σ₂) ^ 2 / 2)
        = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * Real.exp (σ₁ * σ₂) := by
      rw [hshift, Real.exp_add]
    have hb := cov_exp_pair_le_diagCoupling h₁ h₂ hσ₁ hσ₂
    rw [headd] at hb
    have hb2 : cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); P]
        ≤ Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * (Real.exp (σ₁ * σ₂) - 1) := by
      linear_combination hb
    rw [div_le_div_iff₀ hDpos hS, hD]
    refine le_trans (mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _)) (le_of_eq ?_)
    ring

/-! ### The Gaussian coupling (eq. (18.4)) -/

/-- The covariance of the exponential pair under the Gaussian coupling with parameter `r`
(`bivariateNormalLaw r`, whose coordinate covariance is `r`):
$e^{(\sigma_1^2 + \sigma_2^2 + 2r\sigma_1\sigma_2)/2} - e^{(\sigma_1^2+\sigma_2^2)/2}$
(Bagaria, Thm 18.2, the Gaussian-copula computation). The product is driven by the linear
functional $\sigma_1 q_1 + \sigma_2 q_2 \sim N(0, \sigma_1^2 + 2r\sigma_1\sigma_2 + \sigma_2^2)$. -/
lemma cov_exp_pair_bivariateNormalLaw {r σ₁ σ₂ : ℝ} (hr : r ^ 2 ≤ 1) :
    cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2);
        bivariateNormalLaw r]
      = Real.exp ((σ₁ ^ 2 + 2 * σ₁ * σ₂ * r + σ₂ ^ 2) / 2) - Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) := by
  rw [covariance_eq_sub (memLp_exp_fst_of_margin (map_fst_bivariateNormalLaw hr) σ₁)
    (memLp_exp_snd_of_margin (map_snd_bivariateNormalLaw r) σ₂)]
  simp only [Pi.mul_apply]
  have hw : 0 ≤ σ₁ ^ 2 + 2 * σ₁ * σ₂ * r + σ₂ ^ 2 := by
    nlinarith [sq_nonneg (σ₁ + σ₂ * r), sub_nonneg.2 hr]
  have key : ∫ q : ℝ × ℝ, Real.exp (σ₁ * q.1) * Real.exp (σ₂ * q.2) ∂(bivariateNormalLaw r)
      = Real.exp ((σ₁ ^ 2 + 2 * σ₁ * σ₂ * r + σ₂ ^ 2) / 2) := by
    have hfun : (fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1) * Real.exp (σ₂ * q.2))
        = fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1 + σ₂ * q.2) := by
      funext q; rw [← Real.exp_add]
    have hm : ∫ y, Real.exp y ∂((bivariateNormalLaw r).map (fun q : ℝ × ℝ ↦ σ₁ * q.1 + σ₂ * q.2))
        = ∫ q : ℝ × ℝ, Real.exp (σ₁ * q.1 + σ₂ * q.2) ∂(bivariateNormalLaw r) :=
      integral_map (by fun_prop) (by fun_prop)
    rw [hfun, ← hm, map_linear_bivariateNormalLaw hr σ₁ σ₂,
      integral_congr_ae (ae_of_all _ (fun y : ℝ ↦
        show Real.exp y = Real.exp (1 * y) by rw [one_mul])),
      integral_exp_mul_gaussianReal _ _ _]
    rw [Real.coe_toNNReal _ hw]
    norm_num
  have key1 : ∫ y, Real.exp (σ₁ * y) ∂((bivariateNormalLaw r).map Prod.fst)
      = ∫ q : ℝ × ℝ, Real.exp (σ₁ * q.1) ∂(bivariateNormalLaw r) :=
    integral_map (by fun_prop) (by fun_prop)
  have key2 : ∫ y, Real.exp (σ₂ * y) ∂((bivariateNormalLaw r).map Prod.snd)
      = ∫ q : ℝ × ℝ, Real.exp (σ₂ * q.2) ∂(bivariateNormalLaw r) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [key, ← key1, map_fst_bivariateNormalLaw hr, integral_exp_mul_gaussianReal _ 0 1,
    ← key2, map_snd_bivariateNormalLaw, integral_exp_mul_gaussianReal _ 0 1]
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
  rw [show Real.exp (σ₁ ^ 2 / 2) * Real.exp (σ₂ ^ 2 / 2)
      = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) from by rw [← Real.exp_add]; ring,
    show (σ₁ ^ 2 + 2 * σ₁ * σ₂ * r + σ₂ ^ 2) / 2
      = (σ₁ ^ 2 + σ₂ ^ 2 + 2 * r * σ₁ * σ₂) / 2 from by ring]

/-- **The Gaussian coupling's Pearson correlation** (Bagaria, eq. (18.4)): under the Gaussian
coupling of parameter `r`, the Pearson correlation of the two lognormals is
$(e^{r\sigma_1\sigma_2} - 1)/\sqrt{(e^{\sigma_1^2}-1)(e^{\sigma_2^2}-1)}$, which is in
general not `r` (they agree at `r = 0`, where the coupling is independence). -/
theorem corr_lognormal_gaussianCoupling {r σ₁ σ₂ : ℝ} (hr : r ^ 2 ≤ 1) (hσ₁ : σ₁ ≠ 0)
    (hσ₂ : σ₂ ≠ 0) :
    cov[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1), fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2);
        bivariateNormalLaw r]
      / Real.sqrt (Var[fun q : ℝ × ℝ ↦ Real.exp (σ₁ * q.1); bivariateNormalLaw r]
        * Var[fun q : ℝ × ℝ ↦ Real.exp (σ₂ * q.2); bivariateNormalLaw r])
      = (Real.exp (r * σ₁ * σ₂) - 1)
        / Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1)) := by
  have hpos₁ : 0 < σ₁ ^ 2 := sq_pos_of_ne_zero hσ₁
  have hpos₂ : 0 < σ₂ ^ 2 := sq_pos_of_ne_zero hσ₂
  have hgt1₁ : 0 < Real.exp (σ₁ ^ 2) - 1 := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 hpos₁
  have hgt1₂ : 0 < Real.exp (σ₂ ^ 2) - 1 := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 hpos₂
  have hS : 0 < Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1)) := by
    refine Real.sqrt_pos.2 ?_
    exact mul_pos hgt1₁ hgt1₂
  have hshift : (σ₁ ^ 2 + 2 * σ₁ * σ₂ * r + σ₂ ^ 2) / 2
      = (σ₁ ^ 2 + σ₂ ^ 2) / 2 + r * σ₁ * σ₂ := by ring
  have hnum : Real.exp ((σ₁ ^ 2 + 2 * σ₁ * σ₂ * r + σ₂ ^ 2) / 2)
      - Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2)
      = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * (Real.exp (r * σ₁ * σ₂) - 1) := by
    rw [hshift, Real.exp_add]; ring
  have hD2 : Real.exp (σ₁ ^ 2 / 2) * Real.sqrt (Real.exp (σ₁ ^ 2) - 1)
        * (Real.exp (σ₂ ^ 2 / 2) * Real.sqrt (Real.exp (σ₂ ^ 2) - 1))
      = Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2)
        * Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1)) := by
    rw [Real.sqrt_mul hgt1₁.le, show Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2)
        = Real.exp (σ₁ ^ 2 / 2) * Real.exp (σ₂ ^ 2 / 2) from by rw [← Real.exp_add]; ring]
    ring
  rw [cov_exp_pair_bivariateNormalLaw hr, variance_exp_fst_of_margin
    (map_fst_bivariateNormalLaw hr) σ₁, variance_exp_snd_of_margin
    (map_snd_bivariateNormalLaw r) σ₂, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), ← Real.exp_half (σ₁ ^ 2),
    ← Real.exp_half (σ₂ ^ 2), hD2, hnum]
  have hSpos : 0 < Real.exp ((σ₁ ^ 2 + σ₂ ^ 2) / 2)
      * Real.sqrt ((Real.exp (σ₁ ^ 2) - 1) * (Real.exp (σ₂ ^ 2) - 1)) :=
    mul_pos (Real.exp_pos _) hS
  rw [div_eq_div_iff (ne_of_gt hSpos) (ne_of_gt hS)]
  ring

end MathFinLib
