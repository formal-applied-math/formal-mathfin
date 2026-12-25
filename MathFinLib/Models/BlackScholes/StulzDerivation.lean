/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesExchange
public import MathFinLib.Models.BlackScholes.GaussianGirsanov
public import MathFinLib.Models.BlackScholes.StulzTwoAssetRainbow
public import MathFinLib.Probability.Gaussian.GaussianPairLinearLaw

/-!
# Stulz's call on the maximum of two assets, derived

`StulzTwoAssetRainbow.lean` transcribes Stulz's closed form `stulzCallMax` for the call on the
maximum of two correlated lognormal assets. Here it is derived: in the two-GBM model (the two
drivers `(W₁, W₂)` jointly Gaussian standard normals of covariance `ρ`,
`Sⁱ_T = bsTerminal Sⁱ₀ r σᵢ T Wᵢ`), for every strike `K > 0` and every `ρ` with
`v := √(σ₁² + σ₂² − 2ρσ₁σ₂) > 0`,

  `𝔼[e^{−rT}·(max(S¹_T, S²_T) − K)⁺] = stulzCallMax S¹₀ S²₀ K r r r σ₁ σ₂ ρ T`.

The proof splits the payoff over closed events, with `a = S¹_T`, `b = S²_T`:
`(max(a, b) − K)⁺ = a·1{K ≤ a, b ≤ a} + b·1{K ≤ b} − b·1{K ≤ b, b ≤ a} −
K·(1{K ≤ a} + 1{K ≤ b} − 1{K ≤ a, K ≤ b})` (the pointwise identity `hpt` in
`integral_stulz_payoff`), so that no tie needs a null set. Each term is a bivariate normal
probability:

* the density `e^{σ₁√T·W₁ − σ₁²T/2}` carried by `e^{−rT}S¹_T/S¹₀` is an Esscher tilt along the
  first coordinate, which shifts the standard bivariate normal law by `(c, ρc)`
  (`integral_esscher_bivariateNormalLaw`, from `gaussianReal_withDensity_exp` on the Cholesky
  factors);
* after the shift, each event is a quadrant of a pair of unit-variance linear forms of the
  coordinates, whose law is again a standard bivariate normal law, with the correlation of the
  forms (`real_quadrant_bivariateNormalLaw`): `ρ₁ = (σ₁ − ρσ₂)/v` for the first asset and the
  spread;
* the second asset is the first with the coordinates swapped (`bivariateNormalLaw_map_swap`);
* the sign-flip and survival identities of `BivariateNormalCDF.lean` turn the closed events into
  the signs of Stulz's formula.

## Main definitions

* `stulzCallMaxPrice`, `stulzCallMinPrice`: the contract values of the calls on the maximum and
  the minimum in the two-asset model with drivers of law `bivariateNormalLaw ρ`.

## Main results

* `stulzCallMaxPrice_zero_strike`: the second spot plus the Margrabe exchange value.
* `tendsto_stulzCallMaxPrice_zero_strike`: the positive-strike contract prices converge to
  the value of the zero-strike contract.
* `integral_esscher_bivariateNormalLaw`: a tilt of the standard bivariate normal law along the
  first coordinate is a shift of the law by `(c, ρc)`.
* `integral_stulz_payoff`: the discounted payoff `e^{−rT}(max(a, b) − K)⁺` integrated against
  `bivariateNormalLaw ρ` is `stulzCallMax`.
* `stulz_call_max_price`: the same for the two-GBM model, over a probability space.
* `stulz_call_min_price`: the call on the minimum, `(min − K)⁺ = (a − K)⁺ + (b − K)⁺ − (max − K)⁺`,
  is `stulzCallMin`: the two Black–Scholes calls minus the call on the maximum.
* `BlackScholes.value_callOnMax`, `BlackScholes.value_callOnMin`: the contracts `callOnMax K T`
  and `callOnMin K T` on the two-asset market `BlackScholes.assets₂` are worth `stulzCallMax` and
  `stulzCallMin`.
* `stulzCallMaxPrice_eq_formula`, `stulzCallMinPrice_eq_formula`: for `ρ ^ 2 ≤ 1`, the same
  values on the bivariate normal law.

## References

* [R. M. Stulz, *Options on the minimum or the maximum of two risky assets: analysis and
  applications*][Stulz1982]
* [W. Margrabe, *The value of an option to exchange one asset for another*][Margrabe1978]

## Tags

rainbow option, Stulz formula, call on maximum, bivariate normal, Esscher transform,
two-asset option, MSC 91G20, MSC 60G15, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### The Esscher shift of the standard bivariate normal law -/

/-- **Tilting the standard bivariate normal law along its first coordinate shifts it.** For
`ρ² ≤ 1`, the law with density `e^{cx − c²/2}` with respect to `bivariateNormalLaw ρ` is its image
under the translation by `(c, ρc)`. On the Cholesky factors `(Z₁, Z₂)` of independent standard
normals the density is `e^{cs·Z₁ − (cs)²/2}·e^{cρ·Z₂ − (cρ)²/2}`, `s = √(1 − ρ²)`, a product of
the one-dimensional tilts `gaussianReal_withDensity_exp`, each a translation of `N(0, 1)`. -/
theorem bivariateNormalLaw_withDensity_esscher {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (c : ℝ) :
    (bivariateNormalLaw ρ).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (c * p.1 - c ^ 2 / 2)))
      = (bivariateNormalLaw ρ).map (fun p ↦ (p.1 + c, p.2 + ρ * c)) := by
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hch := measurable_choleskyPair ρ
  have hfa (a : ℝ) : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (a * x - a ^ 2 / 2)) :=
    (Real.measurable_exp.comp (by fun_prop)).ennreal_ofReal
  set g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (c * p.1 - c ^ 2 / 2))
  have hg : Measurable g := (Real.measurable_exp.comp (by fun_prop)).ennreal_ofReal
  -- the density, read on the Cholesky factors, is a product of two one-dimensional tilts
  have hdens : g ∘ choleskyPair ρ
      = fun z ↦ ENNReal.ofReal (Real.exp ((c * √(1 - ρ ^ 2)) * z.1 - (c * √(1 - ρ ^ 2)) ^ 2 / 2))
          * ENNReal.ofReal (Real.exp ((c * ρ) * z.2 - (c * ρ) ^ 2 / 2)) := by
    funext z
    simp only [g, Function.comp_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, choleskyPair_apply]
    refine congrArg _ (congrArg _ ?_)
    linear_combination (c ^ 2 / 2) * hs2
  have hprod : stdNormalPair.withDensity (g ∘ choleskyPair ρ)
      = (gaussianReal (c * √(1 - ρ ^ 2)) 1).prod (gaussianReal (c * ρ) 1) := by
    have hesc (c : ℝ) : (gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (c * x - c ^ 2 / 2))) = gaussianReal c 1 := by
      simpa only [NNReal.coe_one, mul_one] using gaussianReal_withDensity_exp 1 c
    rw [hdens, stdNormalPair, ← prod_withDensity (hfa _) (hfa _), hesc, hesc]
  have hshift (a b : ℝ) :
      (gaussianReal a 1).prod (gaussianReal b 1)
        = stdNormalPair.map (Prod.map (· + a) (· + b)) := by
    rw [stdNormalPair, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      gaussianReal_map_add_const, gaussianReal_map_add_const, zero_add, zero_add]
  calc (bivariateNormalLaw ρ).withDensity g
      = (stdNormalPair.withDensity (g ∘ choleskyPair ρ)).map (choleskyPair ρ) :=
        (map_withDensity_comp _ hch hg).symm
    _ = (stdNormalPair.map (Prod.map (· + c * √(1 - ρ ^ 2)) (· + c * ρ))).map (choleskyPair ρ) := by
        rw [hprod, hshift]
    _ = (bivariateNormalLaw ρ).map (fun p ↦ (p.1 + c, p.2 + ρ * c)) := by
        rw [bivariateNormalLaw, Measure.map_map hch (by fun_prop),
          Measure.map_map (by fun_prop) hch]
        congr 1
        funext z
        simp only [Function.comp_apply, Prod.map, choleskyPair_apply, Prod.mk.injEq]
        constructor
        · linear_combination c * hs2
        · ring

/-- **The Esscher identity for the standard bivariate normal law**: for `ρ² ≤ 1`, any `c` and any
`f`,
`∫ e^{cx − c²/2}·f(x − c, y − ρc) d(bivariateNormalLaw ρ) = ∫ f d(bivariateNormalLaw ρ)`.
The left side is the integral of `f ∘ (· − (c, ρc))` against the tilted law, which is the shifted
law (`bivariateNormalLaw_withDensity_esscher`). -/
theorem integral_esscher_bivariateNormalLaw {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (c : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ p, Real.exp (c * p.1 - c ^ 2 / 2) * f (p.1 - c, p.2 - ρ * c) ∂bivariateNormalLaw ρ
      = ∫ p, f p ∂bivariateNormalLaw ρ := by
  have hg : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (c * p.1 - c ^ 2 / 2)) :=
    (Real.measurable_exp.comp (by fun_prop)).ennreal_ofReal
  have hemb : MeasurableEmbedding fun p : ℝ × ℝ ↦ (p.1 + c, p.2 + ρ * c) :=
    (Homeomorph.prodCongr (Homeomorph.addRight c)
      (Homeomorph.addRight (ρ * c))).measurableEmbedding
  calc ∫ p, Real.exp (c * p.1 - c ^ 2 / 2) * f (p.1 - c, p.2 - ρ * c) ∂bivariateNormalLaw ρ
      = ∫ p, f (p.1 - c, p.2 - ρ * c) ∂((bivariateNormalLaw ρ).withDensity
          (fun p ↦ ENNReal.ofReal (Real.exp (c * p.1 - c ^ 2 / 2)))) := by
        rw [integral_withDensity_eq_integral_toReal_smul hg
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    _ = ∫ q, f (q.1 + c - c, q.2 + ρ * c - ρ * c) ∂bivariateNormalLaw ρ := by
        rw [bivariateNormalLaw_withDensity_esscher hρ c,
          hemb.integral_map fun p : ℝ × ℝ ↦ f (p.1 - c, p.2 - ρ * c)]
    _ = ∫ p, f p ∂bivariateNormalLaw ρ := by simp only [add_sub_cancel_right]

/-- **The Esscher shift of an event.** For a measurable `E ⊆ ℝ²` and `ρ² ≤ 1`,
`∫ e^{cx − c²/2}·1_E(x, y) d(bivariateNormalLaw ρ)` is the mass of the shifted event
`{q | q + (c, ρc) ∈ E}`. -/
theorem integral_esscher_indicator {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (c : ℝ) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) :
    ∫ p, Real.exp (c * p.1 - c ^ 2 / 2) * E.indicator 1 p ∂bivariateNormalLaw ρ
      = (bivariateNormalLaw ρ).real {q | (q.1 + c, q.2 + ρ * c) ∈ E} := by
  have hE' : MeasurableSet {q : ℝ × ℝ | (q.1 + c, q.2 + ρ * c) ∈ E} :=
    (show Measurable fun q : ℝ × ℝ ↦ (q.1 + c, q.2 + ρ * c) by fun_prop) hE
  rw [← integral_indicator_one hE', ← integral_esscher_bivariateNormalLaw hρ c
    ({q : ℝ × ℝ | (q.1 + c, q.2 + ρ * c) ∈ E}.indicator 1)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  beta_reduce
  congr 1
  have e : (p.1 - c + c, p.2 - ρ * c + ρ * c) = p := by simp
  have hmem : (p.1 - c, p.2 - ρ * c) ∈ {q : ℝ × ℝ | (q.1 + c, q.2 + ρ * c) ∈ E} ↔ p ∈ E := by
    show (p.1 - c + c, p.2 - ρ * c + ρ * c) ∈ E ↔ p ∈ E
    rw [e]
  by_cases h : p ∈ E
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.2 h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' ↦ h (hmem.1 h'))]

/-! ### Quadrants of linear forms of the standard bivariate normal pair -/

/-- **Unit-variance linear forms of the standard bivariate normal pair are again a standard
bivariate normal pair**: if `a₁X + b₁Y` and `a₂X + b₂Y` have variance one and covariance `ρ'`
(`ρ² ≤ 1` the correlation of `(X, Y)`), the pair of forms has law `bivariateNormalLaw ρ'`. -/
theorem map_bivariateNormalLaw_linear {ρ ρ' a₁ b₁ a₂ b₂ : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (h₁ : a₁ ^ 2 + 2 * a₁ * b₁ * ρ + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + 2 * a₂ * b₂ * ρ + b₂ ^ 2 = 1)
    (h₁₂ : a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * ρ + b₁ * b₂ = ρ') :
    (bivariateNormalLaw ρ).map (fun p ↦ (a₁ * p.1 + b₁ * p.2, a₂ * p.1 + b₂ * p.2))
      = bivariateNormalLaw ρ' := by
  have hU : HasLaw Prod.fst (gaussianReal 0 1) (bivariateNormalLaw ρ) :=
    ⟨measurable_fst.aemeasurable, map_fst_bivariateNormalLaw hρ⟩
  have hV : HasLaw Prod.snd (gaussianReal 0 1) (bivariateNormalLaw ρ) :=
    ⟨measurable_snd.aemeasurable, map_snd_bivariateNormalLaw ρ⟩
  have hcov : cov[Prod.fst, Prod.snd; bivariateNormalLaw ρ] = ρ :=
    covariance_fst_snd_bivariateNormalLaw ρ
  have hUV : HasGaussianLaw (fun p : ℝ × ℝ ↦ (p.1, p.2)) (bivariateNormalLaw ρ) :=
    IsGaussian.hasGaussianLaw_id
  have hvar₁ : Var[Prod.fst; bivariateNormalLaw ρ] = 1 := by
    rw [hU.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hvar₂ : Var[Prod.snd; bivariateNormalLaw ρ] = 1 := by
    rw [hV.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hlaw₁ := hasLaw_linear_gaussianPair hUV hU hV hcov a₁ b₁
  have hlaw₂ := hasLaw_linear_gaussianPair hUV hU hV hcov a₂ b₂
  rw [h₁, Real.toNNReal_one] at hlaw₁
  rw [h₂, Real.toNNReal_one] at hlaw₂
  have hpair : HasGaussianLaw
      (fun p : ℝ × ℝ ↦ (a₁ * p.1 + b₁ * p.2, a₂ * p.1 + b₂ * p.2)) (bivariateNormalLaw ρ) := by
    simpa only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul] using
      hUV.map_fun
        ((a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ + b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hcov' : cov[fun p : ℝ × ℝ ↦ a₁ * p.1 + b₁ * p.2, fun p : ℝ × ℝ ↦ a₂ * p.1 + b₂ * p.2;
      bivariateNormalLaw ρ] = ρ' := by
    rw [← h₁₂]
    exact covariance_linear_of_unit hU.hasGaussianLaw.memLp_two hV.hasGaussianLaw.memLp_two
      hvar₁ hvar₂ hcov a₁ b₁ a₂ b₂
  exact (hasLaw_bivariateNormalLaw_of_gaussianPair hpair hlaw₁ hlaw₂ hcov').map_eq

/-- **A quadrant of two unit-variance linear forms is a bivariate normal probability**: under
`bivariateNormalLaw ρ`, `P(a₁X + b₁Y ≤ α, a₂X + b₂Y ≤ β) = N₂(α, β; ρ')`, `ρ'` the covariance of
the forms (`map_bivariateNormalLaw_linear`). -/
theorem real_quadrant_bivariateNormalLaw {ρ ρ' a₁ b₁ a₂ b₂ : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (h₁ : a₁ ^ 2 + 2 * a₁ * b₁ * ρ + b₁ ^ 2 = 1) (h₂ : a₂ ^ 2 + 2 * a₂ * b₂ * ρ + b₂ ^ 2 = 1)
    (h₁₂ : a₁ * a₂ + (a₁ * b₂ + b₁ * a₂) * ρ + b₁ * b₂ = ρ') (α β : ℝ) :
    (bivariateNormalLaw ρ).real
        {q : ℝ × ℝ | a₁ * q.1 + b₁ * q.2 ≤ α ∧ a₂ * q.1 + b₂ * q.2 ≤ β}
      = bivariateNormalCDF α β ρ' := by
  rw [bivariateNormalCDF_eq_law, ← map_bivariateNormalLaw_linear hρ h₁ h₂ h₁₂,
    map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  congr 1

/-- **A half-plane of a unit-variance linear form is a normal probability**: under
`bivariateNormalLaw ρ`, `P(a₁X + b₁Y ≤ α) = Φ(α)`. -/
theorem real_halfplane_bivariateNormalLaw {ρ a₁ b₁ : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (h₁ : a₁ ^ 2 + 2 * a₁ * b₁ * ρ + b₁ ^ 2 = 1) (α : ℝ) :
    (bivariateNormalLaw ρ).real {q : ℝ × ℝ | a₁ * q.1 + b₁ * q.2 ≤ α} = Phi α := by
  rw [show {q : ℝ × ℝ | a₁ * q.1 + b₁ * q.2 ≤ α} = (fun q : ℝ × ℝ ↦ a₁ * q.1 + b₁ * q.2) ⁻¹' Iic α
      from rfl,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iic, map_linear_bivariateNormalLaw hρ,
    h₁, Real.toNNReal_one]
  simp [measureReal_def, Phi_def]

/-! ### Events of the two terminal prices after the Esscher shift -/

/-- A Black–Scholes terminal price is the exponential of its log-price. -/
lemma bsTerminal_eq_exp {S : ℝ} (hS : 0 < S) (r σ T w : ℝ) :
    bsTerminal S r σ T w = Real.exp (Real.log S + ((r - σ ^ 2 / 2) * T + σ * Real.sqrt T * w)) := by
  unfold bsTerminal
  rw [Real.exp_add (Real.log S), Real.exp_log hS, Real.exp_add]

/-- **The strike event after the shift by `σ√T`**: `K ≤ S_T` at the driver `u + σ√T` iff
`−u ≤ y`, with `y = (log(S/K) + (r + σ²/2)T)/(σ√T)` the Black–Scholes `d₁`
(`bsd1`). -/
lemma le_bsTerminal_shift_iff {S K r σ T : ℝ} (hS : 0 < S) (hK : 0 < K) (hσ : 0 < σ)
    (hT : 0 < T) (u : ℝ) :
    K ≤ bsTerminal S r σ T (u + σ * Real.sqrt T) ↔ -u ≤ bsd1 S K r σ T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
  have hσs : 0 < σ * Real.sqrt T := mul_pos hσ hs
  have hmul : σ * Real.sqrt T * (σ * Real.sqrt T) = σ ^ 2 * T := by
    linear_combination σ ^ 2 * hss
  rw [bsTerminal_eq_exp hS, ← Real.log_le_iff_le_exp hK, bsd1, le_div_iff₀ hσs,
    Real.log_div hS.ne' hK.ne']
  constructor <;> intro h <;> linarith [hmul]

/-- **The ratio event after the shift along the first asset**: with `v² = σ₁² + σ₂² − 2ρσ₁σ₂`,
`S²_T ≤ S¹_T` at the drivers `(w + ρσ₁√T, u + σ₁√T)` iff `(−σ₁/v)u + (σ₂/v)w ≤ d`, with
`d = (log(S¹/S²) + v²T/2)/(v√T)`. -/
lemma bsTerminal_le_shift_iff {S1 S2 r σ1 σ2 ρ T v : ℝ} (hS1 : 0 < S1) (hS2 : 0 < S2)
    (hT : 0 < T) (hv : 0 < v) (hv2 : v ^ 2 = σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) (u w : ℝ) :
    bsTerminal S2 r σ2 T (w + ρ * (σ1 * Real.sqrt T))
        ≤ bsTerminal S1 r σ1 T (u + σ1 * Real.sqrt T)
      ↔ (-σ1 / v) * u + (σ2 / v) * w
          ≤ (Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
  have hvs : 0 < v * Real.sqrt T := mul_pos hv hs
  have hvne : v ≠ 0 := hv.ne'
  have h11 : σ1 * Real.sqrt T * (σ1 * Real.sqrt T) = σ1 ^ 2 * T := by
    linear_combination σ1 ^ 2 * hss
  have h12 : σ2 * Real.sqrt T * (ρ * (σ1 * Real.sqrt T)) = ρ * σ1 * σ2 * T := by
    linear_combination ρ * σ1 * σ2 * hss
  have hvT : v ^ 2 * T = (σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) * T := by rw [hv2]
  have e1 : ((-σ1 / v) * u + (σ2 / v) * w) * (v * Real.sqrt T)
      = Real.sqrt T * (-σ1 * u + σ2 * w) := by
    field_simp
  rw [bsTerminal_eq_exp hS2, bsTerminal_eq_exp hS1, Real.exp_le_exp, le_div_iff₀ hvs, e1,
    Real.log_div hS1.ne' hS2.ne']
  constructor <;> intro h <;> linarith [h11, h12, hvT]

/-- **The reversed ratio event after the shift along the first asset**: `S¹_T ≤ S²_T` iff
`(σ₁/v)u + (−σ₂/v)w ≤ −d`. -/
lemma bsTerminal_ge_shift_iff {S1 S2 r σ1 σ2 ρ T v : ℝ} (hS1 : 0 < S1) (hS2 : 0 < S2)
    (hT : 0 < T) (hv : 0 < v) (hv2 : v ^ 2 = σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) (u w : ℝ) :
    bsTerminal S1 r σ1 T (u + σ1 * Real.sqrt T)
        ≤ bsTerminal S2 r σ2 T (w + ρ * (σ1 * Real.sqrt T))
      ↔ (σ1 / v) * u + (-σ2 / v) * w
          ≤ -((Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T)) := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
  have hvs : 0 < v * Real.sqrt T := mul_pos hv hs
  have hvne : v ≠ 0 := hv.ne'
  have h11 : σ1 * Real.sqrt T * (σ1 * Real.sqrt T) = σ1 ^ 2 * T := by
    linear_combination σ1 ^ 2 * hss
  have h12 : σ2 * Real.sqrt T * (ρ * (σ1 * Real.sqrt T)) = ρ * σ1 * σ2 * T := by
    linear_combination ρ * σ1 * σ2 * hss
  have hvT : v ^ 2 * T = (σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) * T := by rw [hv2]
  have e1 : ((σ1 / v) * u + (-σ2 / v) * w) * (v * Real.sqrt T)
      = Real.sqrt T * (σ1 * u - σ2 * w) := by
    field_simp; ring
  rw [bsTerminal_eq_exp hS1, bsTerminal_eq_exp hS2, Real.exp_le_exp, ← neg_div,
    le_div_iff₀ hvs, e1, Real.log_div hS1.ne' hS2.ne']
  constructor <;> intro h <;> linarith [h11, h12, hvT]

/-! ### The first-asset terms -/

/-- **The Esscher form of the discounted first terminal price on an event.** Under
`bivariateNormalLaw ρ`, `∫_E e^{−rT}·S_T(x) = S·P(shifted event)`, with the shift `(c, ρc)`,
`c = σ√T`: the density `e^{−rT}S_T(x)/S = e^{cx − c²/2}` is the Esscher tilt along the first
coordinate (`integral_esscher_indicator`). -/
theorem integral_indicator_bsTerminal_fst {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {S r σ T : ℝ} (hT : 0 < T)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ∫ p, E.indicator (fun p ↦ Real.exp (-(r * T)) * bsTerminal S r σ T p.1) p
        ∂bivariateNormalLaw ρ
      = S * (bivariateNormalLaw ρ).real
          {q | (q.1 + σ * Real.sqrt T, q.2 + ρ * (σ * Real.sqrt T)) ∈ E} := by
  have hc2 : (σ * Real.sqrt T) ^ 2 = σ ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT.le]
  have hD (w : ℝ) : Real.exp (-(r * T)) * bsTerminal S r σ T w
      = S * Real.exp (σ * Real.sqrt T * w - (σ * Real.sqrt T) ^ 2 / 2) := by
    unfold bsTerminal
    rw [mul_left_comm, ← Real.exp_add]
    refine congrArg _ (congrArg _ ?_)
    linear_combination (1 / 2) * hc2
  calc ∫ p, E.indicator (fun p ↦ Real.exp (-(r * T)) * bsTerminal S r σ T p.1) p
          ∂bivariateNormalLaw ρ
      = ∫ p, S * (Real.exp (σ * Real.sqrt T * p.1 - (σ * Real.sqrt T) ^ 2 / 2)
          * E.indicator 1 p) ∂bivariateNormalLaw ρ := by
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        by_cases h : p ∈ E
        · simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one, hD]
        · simp only [Set.indicator_of_notMem h, mul_zero]
    _ = S * (bivariateNormalLaw ρ).real
          {q | (q.1 + σ * Real.sqrt T, q.2 + ρ * (σ * Real.sqrt T)) ∈ E} := by
        rw [integral_const_mul, integral_esscher_indicator hρ _ hE]

lemma measurable_bsTerminal_fst (S r σ T : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ bsTerminal S r σ T p.1 := by
  unfold bsTerminal
  fun_prop

lemma measurable_bsTerminal_snd (S r σ T : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ bsTerminal S r σ T p.2 := by
  unfold bsTerminal
  fun_prop

/-- The spread form `(−σ₁/v, σ₂/v)` has variance one. -/
lemma spread_form_unit {σ1 σ2 ρ v : ℝ} (hv : 0 < v)
    (hv2 : v ^ 2 = σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) :
    (-σ1 / v) ^ 2 + 2 * (-σ1 / v) * (σ2 / v) * ρ + (σ2 / v) ^ 2 = 1 := by
  have e : (-σ1 / v) ^ 2 + 2 * (-σ1 / v) * (σ2 / v) * ρ + (σ2 / v) ^ 2
      = (σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) / v ^ 2 := by ring
  rw [e, ← hv2, div_self (pow_ne_zero 2 hv.ne')]

/-- The reversed spread form `(σ₁/v, −σ₂/v)` has variance one. -/
lemma spread_form_unit' {σ1 σ2 ρ v : ℝ} (hv : 0 < v)
    (hv2 : v ^ 2 = σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) :
    (σ1 / v) ^ 2 + 2 * (σ1 / v) * (-σ2 / v) * ρ + (-σ2 / v) ^ 2 = 1 := by
  have e : (σ1 / v) ^ 2 + 2 * (σ1 / v) * (-σ2 / v) * ρ + (-σ2 / v) ^ 2
      = (σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) / v ^ 2 := by ring
  rw [e, ← hv2, div_self (pow_ne_zero 2 hv.ne')]

/-- **`𝔼[e^{−rT}S¹_T; S¹_T ≥ K, S¹_T ≥ S²_T] = S¹₀·N₂(y₁, d; ρ₁)`** under the standard bivariate
normal law of the drivers: the Esscher shift along the first asset turns the event into a
quadrant of the pair (`−X`, normalised spread), of correlation `ρ₁ = (σ₁ − ρσ₂)/v`. -/
theorem integral_stulz_first_ge {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {S1 S2 K r σ1 σ2 T v : ℝ}
    (hS1 : 0 < S1) (hS2 : 0 < S2) (hK : 0 < K) (hσ1 : 0 < σ1) (hT : 0 < T) (hv : 0 < v)
    (hv2 : v ^ 2 = σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) :
    ∫ p, {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
        bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1}.indicator
        (fun p ↦ Real.exp (-(r * T)) * bsTerminal S1 r σ1 T p.1) p ∂bivariateNormalLaw ρ
      = S1 * bivariateNormalCDF (bsd1 S1 K r σ1 T)
          ((Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T)) ((σ1 - ρ * σ2) / v) := by
  have hE : MeasurableSet {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
      bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1} :=
    (measurableSet_le measurable_const (measurable_bsTerminal_fst S1 r σ1 T)).inter
      (measurableSet_le (measurable_bsTerminal_snd S2 r σ2 T)
        (measurable_bsTerminal_fst S1 r σ1 T))
  rw [integral_indicator_bsTerminal_fst hρ hT hE]
  congr 1
  have hset : {q : ℝ × ℝ | (q.1 + σ1 * Real.sqrt T, q.2 + ρ * (σ1 * Real.sqrt T)) ∈
      {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
        bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1}}
      = {q : ℝ × ℝ | (-1) * q.1 + 0 * q.2 ≤ bsd1 S1 K r σ1 T ∧
          (-σ1 / v) * q.1 + (σ2 / v) * q.2
            ≤ (Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T)} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    rw [le_bsTerminal_shift_iff hS1 hK hσ1 hT q.1,
      bsTerminal_le_shift_iff hS1 hS2 hT hv hv2 q.1 q.2]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [hset]
  exact real_quadrant_bivariateNormalLaw hρ (by norm_num) (spread_form_unit hv hv2) (by ring) _ _

/-- **`𝔼[e^{−rT}S¹_T; S¹_T ≥ K, S¹_T ≤ S²_T] = S¹₀·N₂(y₁, −d; −ρ₁)`**: the reversed spread
event. -/
theorem integral_stulz_first_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {S1 S2 K r σ1 σ2 T v : ℝ}
    (hS1 : 0 < S1) (hS2 : 0 < S2) (hK : 0 < K) (hσ1 : 0 < σ1) (hT : 0 < T) (hv : 0 < v)
    (hv2 : v ^ 2 = σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2) :
    ∫ p, {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
        bsTerminal S1 r σ1 T p.1 ≤ bsTerminal S2 r σ2 T p.2}.indicator
        (fun p ↦ Real.exp (-(r * T)) * bsTerminal S1 r σ1 T p.1) p ∂bivariateNormalLaw ρ
      = S1 * bivariateNormalCDF (bsd1 S1 K r σ1 T)
          (-((Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T)))
          (-((σ1 - ρ * σ2) / v)) := by
  have hE : MeasurableSet {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
      bsTerminal S1 r σ1 T p.1 ≤ bsTerminal S2 r σ2 T p.2} :=
    (measurableSet_le measurable_const (measurable_bsTerminal_fst S1 r σ1 T)).inter
      (measurableSet_le (measurable_bsTerminal_fst S1 r σ1 T)
        (measurable_bsTerminal_snd S2 r σ2 T))
  rw [integral_indicator_bsTerminal_fst hρ hT hE]
  congr 1
  have hset : {q : ℝ × ℝ | (q.1 + σ1 * Real.sqrt T, q.2 + ρ * (σ1 * Real.sqrt T)) ∈
      {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
        bsTerminal S1 r σ1 T p.1 ≤ bsTerminal S2 r σ2 T p.2}}
      = {q : ℝ × ℝ | (-1) * q.1 + 0 * q.2 ≤ bsd1 S1 K r σ1 T ∧
          (σ1 / v) * q.1 + (-σ2 / v) * q.2
            ≤ -((Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T))} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    rw [le_bsTerminal_shift_iff hS1 hK hσ1 hT q.1,
      bsTerminal_ge_shift_iff hS1 hS2 hT hv hv2 q.1 q.2]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [hset]
  exact real_quadrant_bivariateNormalLaw hρ (by norm_num) (spread_form_unit' hv hv2) (by ring) _ _

/-- **`𝔼[e^{−rT}S¹_T; S¹_T ≥ K] = S¹₀·Φ(y₁)`**. -/
theorem integral_stulz_first_strike {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {S1 K r σ1 T : ℝ}
    (hS1 : 0 < S1) (hK : 0 < K) (hσ1 : 0 < σ1) (hT : 0 < T) :
    ∫ p, {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1}.indicator
        (fun p ↦ Real.exp (-(r * T)) * bsTerminal S1 r σ1 T p.1) p ∂bivariateNormalLaw ρ
      = S1 * Phi (bsd1 S1 K r σ1 T) := by
  have hE : MeasurableSet {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1} :=
    measurableSet_le measurable_const (measurable_bsTerminal_fst S1 r σ1 T)
  rw [integral_indicator_bsTerminal_fst hρ hT hE]
  congr 1
  have hset : {q : ℝ × ℝ | (q.1 + σ1 * Real.sqrt T, q.2 + ρ * (σ1 * Real.sqrt T)) ∈
      {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1}}
      = {q : ℝ × ℝ | (-1) * q.1 + 0 * q.2 ≤ bsd1 S1 K r σ1 T} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    rw [le_bsTerminal_shift_iff hS1 hK hσ1 hT q.1]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact real_halfplane_bivariateNormalLaw hρ (by norm_num) _

/-- **Exchangeability of the integral**: `∫ f(y, x) = ∫ f(x, y)` under `bivariateNormalLaw ρ`. -/
theorem integral_swap_bivariateNormalLaw {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p.swap ∂bivariateNormalLaw ρ = ∫ p, f p ∂bivariateNormalLaw ρ := by
  have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  rw [← hemb.integral_map f, bivariateNormalLaw_map_swap hρ]

/-- **The strike probability of one terminal price**: `P(S_T ≥ K) = Φ(y − σ√T)` for the first
coordinate, `y` the Black–Scholes `d₁`. -/
lemma real_strike_fst {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {S K r σ T : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : 0 < σ) (hT : 0 < T) :
    (bivariateNormalLaw ρ).real {p : ℝ × ℝ | K ≤ bsTerminal S r σ T p.1}
      = Phi (bsd1 S K r σ T - σ * Real.sqrt T) := by
  rw [← real_halfplane_bivariateNormalLaw (a₁ := -1) (b₁ := 0) hρ (by norm_num)]
  congr 1
  ext p
  have h := le_bsTerminal_shift_iff (r := r) hS hK hσ hT (p.1 - σ * Real.sqrt T)
  rw [sub_add_cancel] at h
  simp only [Set.mem_ofPred_eq]
  rw [h]
  constructor <;> intro h <;> linarith

/-- **The discounted two-asset call on the maximum, integrated against the standard bivariate
normal law, is Stulz's closed form**, for `ρ² ≤ 1`, every strike `K > 0` and `v > 0`. -/
theorem integral_stulz_payoff {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {S1 S2 K r σ1 σ2 T : ℝ}
    (hS1 : 0 < S1) (hS2 : 0 < S2) (hK : 0 < K) (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hT : 0 < T)
    (hv : 0 < stulzEffVol σ1 σ2 ρ) :
    ∫ p, Real.exp (-(r * T)) *
        max (max (bsTerminal S1 r σ1 T p.1) (bsTerminal S2 r σ2 T p.2) - K) 0
        ∂bivariateNormalLaw ρ
      = stulzCallMax S1 S2 K r r r σ1 σ2 ρ T := by
  have hv2 : stulzEffVol σ1 σ2 ρ ^ 2 = σ1 ^ 2 + σ2 ^ 2 - 2 * ρ * σ1 * σ2 :=
    Real.sq_sqrt (Real.sqrt_pos.1 hv).le
  have hρ2 := stulzRho2_sq_le_one σ1 σ2 ρ hρ
  unfold stulzRho2 at hρ2
  rw [stulzCallMax]
  simp only [stulzRho1, stulzRho2, sub_self, zero_mul, Real.exp_zero, mul_one]
  generalize stulzEffVol σ1 σ2 ρ = v at hv hv2 hρ2 ⊢
  have hv2' : v ^ 2 = σ2 ^ 2 + σ1 ^ 2 - 2 * ρ * σ2 * σ1 := by rw [hv2]; ring
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
  have hvs : 0 < v * Real.sqrt T := mul_pos hv hs
  have hd : bsd1 S1 S2 0 v T = (Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T) := by
    unfold bsd1
    rw [zero_add]
  rw [hd]
  have hU : HasLaw Prod.fst (gaussianReal 0 1) (bivariateNormalLaw ρ) :=
    ⟨measurable_fst.aemeasurable, map_fst_bivariateNormalLaw hρ⟩
  have hV : HasLaw Prod.snd (gaussianReal 0 1) (bivariateNormalLaw ρ) :=
    ⟨measurable_snd.aemeasurable, map_snd_bivariateNormalLaw ρ⟩
  have hmA := measurable_bsTerminal_fst S1 r σ1 T
  have hmB := measurable_bsTerminal_snd S2 r σ2 T
  have hfa : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(r * T)) * bsTerminal S1 r σ1 T p.1)
      (bivariateNormalLaw ρ) := (integrable_bsTerminal hU S1 r σ1 T).const_mul _
  have hfb : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(r * T)) * bsTerminal S2 r σ2 T p.2)
      (bivariateNormalLaw ρ) := (integrable_bsTerminal hV S2 r σ2 T).const_mul _
  -- the events
  have hE1 : MeasurableSet {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
      bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1} :=
    (measurableSet_le measurable_const hmA).inter (measurableSet_le hmB hmA)
  have hE2 : MeasurableSet {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2} :=
    measurableSet_le measurable_const hmB
  have hE3 : MeasurableSet {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2 ∧
      bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1} :=
    (measurableSet_le measurable_const hmB).inter (measurableSet_le hmB hmA)
  have hF1 : MeasurableSet {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1} :=
    measurableSet_le measurable_const hmA
  have hF12 : MeasurableSet {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
      K ≤ bsTerminal S2 r σ2 T p.2} :=
    (measurableSet_le measurable_const hmA).inter (measurableSet_le measurable_const hmB)
  -- the payoff splits over closed events
  have hpt (p : ℝ × ℝ) : Real.exp (-(r * T)) *
        max (max (bsTerminal S1 r σ1 T p.1) (bsTerminal S2 r σ2 T p.2) - K) 0
      = {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
          bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1}.indicator
          (fun p ↦ Real.exp (-(r * T)) * bsTerminal S1 r σ1 T p.1) p
        + {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}.indicator
          (fun p ↦ Real.exp (-(r * T)) * bsTerminal S2 r σ2 T p.2) p
        - {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2 ∧
          bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1}.indicator
          (fun p ↦ Real.exp (-(r * T)) * bsTerminal S2 r σ2 T p.2) p
        - K * Real.exp (-(r * T)) *
          ({p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1}.indicator 1 p
            + {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}.indicator 1 p
            - {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
              K ≤ bsTerminal S2 r σ2 T p.2}.indicator 1 p) := by
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    generalize bsTerminal S1 r σ1 T p.1 = a
    generalize bsTerminal S2 r σ2 T p.2 = b
    generalize Real.exp (-(r * T)) = D
    simp only [max_def, ite_and]
    split_ifs <;> first
      | (exfalso; linarith)
      | ring1
      | (have e : a = K := by linarith
         rw [e]; ring1)
      | (have e : b = K := by linarith
         rw [e]; ring1)
      | (have e : a = b := by linarith
         rw [e]; ring1)
  have hi1 := hfa.indicator hE1
  have hi2 := hfb.indicator hE2
  have hi3 := hfb.indicator hE3
  have hj1 : Integrable ({p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1}.indicator
      (1 : ℝ × ℝ → ℝ)) (bivariateNormalLaw ρ) := (integrable_const (1 : ℝ)).indicator hF1
  have hj2 : Integrable ({p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}.indicator
      (1 : ℝ × ℝ → ℝ)) (bivariateNormalLaw ρ) := (integrable_const (1 : ℝ)).indicator hE2
  have hj12 : Integrable ({p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
      K ≤ bsTerminal S2 r σ2 T p.2}.indicator (1 : ℝ × ℝ → ℝ)) (bivariateNormalLaw ρ) :=
    (integrable_const (1 : ℝ)).indicator hF12
  have hi12 : Integrable (fun p ↦ {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
        bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1}.indicator
          (fun p ↦ Real.exp (-(r * T)) * bsTerminal S1 r σ1 T p.1) p
      + {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}.indicator
          (fun p ↦ Real.exp (-(r * T)) * bsTerminal S2 r σ2 T p.2) p) (bivariateNormalLaw ρ) :=
    hi1.add hi2
  have hi123 : Integrable (fun p ↦ {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
        bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1}.indicator
          (fun p ↦ Real.exp (-(r * T)) * bsTerminal S1 r σ1 T p.1) p
      + {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}.indicator
          (fun p ↦ Real.exp (-(r * T)) * bsTerminal S2 r σ2 T p.2) p
      - {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2 ∧
          bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1}.indicator
          (fun p ↦ Real.exp (-(r * T)) * bsTerminal S2 r σ2 T p.2) p) (bivariateNormalLaw ρ) :=
    hi12.sub hi3
  have hj12' : Integrable (fun p ↦ {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1}.indicator
        (1 : ℝ × ℝ → ℝ) p + {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}.indicator
        (1 : ℝ × ℝ → ℝ) p) (bivariateNormalLaw ρ) := hj1.add hj2
  have hj123 : Integrable (fun p ↦ {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1}.indicator
        (1 : ℝ × ℝ → ℝ) p + {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}.indicator
        (1 : ℝ × ℝ → ℝ) p - {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
          K ≤ bsTerminal S2 r σ2 T p.2}.indicator (1 : ℝ × ℝ → ℝ) p) (bivariateNormalLaw ρ) :=
    hj12'.sub hj12
  simp_rw [hpt]
  rw [integral_sub hi123 (hj123.const_mul _), integral_sub hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_sub hj12' hj12, integral_add hj1 hj2,
    integral_indicator_one hF1, integral_indicator_one hE2, integral_indicator_one hF12]
  -- the three first-asset terms
  have t1 := integral_stulz_first_ge hρ hS1 hS2 hK hσ1 hT hv hv2 (r := r)
  have t2 : ∫ p, {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}.indicator
      (fun p ↦ Real.exp (-(r * T)) * bsTerminal S2 r σ2 T p.2) p ∂bivariateNormalLaw ρ
      = S2 * Phi (bsd1 S2 K r σ2 T) := by
    rw [← integral_stulz_first_strike hρ hS2 hK hσ2 hT (r := r),
      ← integral_swap_bivariateNormalLaw hρ]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Prod.snd_swap]
  have t3 : ∫ p, {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2 ∧
        bsTerminal S2 r σ2 T p.2 ≤ bsTerminal S1 r σ1 T p.1}.indicator
      (fun p ↦ Real.exp (-(r * T)) * bsTerminal S2 r σ2 T p.2) p ∂bivariateNormalLaw ρ
      = S2 * bivariateNormalCDF (bsd1 S2 K r σ2 T)
          (-((Real.log (S2 / S1) + v ^ 2 / 2 * T) / (v * Real.sqrt T)))
          (-((σ2 - ρ * σ1) / v)) := by
    rw [← integral_stulz_first_le hρ hS2 hS1 hK hσ2 hT hv hv2' (r := r),
      ← integral_swap_bivariateNormalLaw hρ]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  have p1 := real_strike_fst hρ hS1 hK hσ1 hT (r := r)
  have p2 : (bivariateNormalLaw ρ).real {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}
      = Phi (bsd1 S2 K r σ2 T - σ2 * Real.sqrt T) := by
    rw [← real_strike_fst hρ hS2 hK hσ2 hT (r := r),
      show {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.2}
        = Prod.swap ⁻¹' {p : ℝ × ℝ | K ≤ bsTerminal S2 r σ2 T p.1} from rfl,
      ← map_measureReal_apply measurable_swap
        (measurableSet_le measurable_const (measurable_bsTerminal_fst S2 r σ2 T)),
      bivariateNormalLaw_map_swap hρ]
  have p12 : (bivariateNormalLaw ρ).real {p : ℝ × ℝ | K ≤ bsTerminal S1 r σ1 T p.1 ∧
      K ≤ bsTerminal S2 r σ2 T p.2}
      = bivariateNormalCDF (bsd1 S1 K r σ1 T - σ1 * Real.sqrt T)
          (bsd1 S2 K r σ2 T - σ2 * Real.sqrt T) ρ := by
    rw [← real_quadrant_bivariateNormalLaw (a₁ := -1) (b₁ := 0) (a₂ := 0) (b₂ := -1) hρ
      (by norm_num) (by norm_num) (by ring)]
    congr 1
    ext p
    have h1 := le_bsTerminal_shift_iff (r := r) hS1 hK hσ1 hT (p.1 - σ1 * Real.sqrt T)
    have h2 := le_bsTerminal_shift_iff (r := r) hS2 hK hσ2 hT (p.2 - σ2 * Real.sqrt T)
    rw [sub_add_cancel] at h1 h2
    simp only [Set.mem_ofPred_eq]
    rw [h1, h2]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [t1, t2, t3, p1, p2, p12]
  -- the second-asset ratio threshold is the reflected first one
  have hdsw : (Real.log (S2 / S1) + v ^ 2 / 2 * T) / (v * Real.sqrt T)
      = -((Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T)) + v * Real.sqrt T := by
    have hl : Real.log (S2 / S1) = -Real.log (S1 / S2) := by
      rw [← Real.log_inv, inv_div]
    have hvv : v * Real.sqrt T * (v * Real.sqrt T) = v ^ 2 * T := by
      linear_combination v ^ 2 * hss
    have key : -Real.log (S1 / S2) + v ^ 2 / 2 * T
        = -(Real.log (S1 / S2) + v ^ 2 / 2 * T) + v * Real.sqrt T * (v * Real.sqrt T) := by
      rw [hvv]; ring
    rw [hl, key, add_div, neg_div, mul_div_assoc, div_self hvs.ne', mul_one]
  rw [hdsw]
  have hflip := bivariateNormalCDF_flip_snd (bsd1 S2 K r σ2 T)
    (-((Real.log (S1 / S2) + v ^ 2 / 2 * T) / (v * Real.sqrt T)) + v * Real.sqrt T) hρ2
  have hnn := bivariateNormalCDF_neg_neg (bsd1 S1 K r σ1 T - σ1 * Real.sqrt T)
    (bsd1 S2 K r σ2 T - σ2 * Real.sqrt T) hρ
  have e : ∀ y c : ℝ, -(y - c) = -y + c := fun y c ↦ by ring
  rw [e, e] at hnn
  linear_combination (-S2) * hflip + (-(K * Real.exp (-(r * T)))) * hnn

/-- **Stulz's formula for the call on the maximum of two assets, derived** in the two-GBM model:
for `(W₁, W₂)` jointly Gaussian standard normals of covariance `ρ`,
`Sⁱ_T = bsTerminal Sⁱ₀ r σᵢ T Wᵢ`, strike `K > 0`, positive volatilities and positive spread
volatility `v = √(σ₁² + σ₂² − 2ρσ₁σ₂)`,

  `𝔼[e^{−rT}·(max(S¹_T, S²_T) − K)⁺] = stulzCallMax S¹₀ S²₀ K r r r σ₁ σ₂ ρ T`

(all costs of carry equal to `r`, no dividends). The case `v = 0` (`ρ = 1`, `σ₁ = σ₂`, the two
prices comonotone) is not covered. -/
theorem stulz_call_max_price {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W₁ W₂ : Ω → ℝ} {σ1 σ2 ρ S1 S2 K r T : ℝ}
    (hjoint : HasGaussianLaw (fun ω ↦ (W₁ ω, W₂ ω)) P)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hW₂ : HasLaw W₂ (gaussianReal 0 1) P)
    (hcov : cov[W₁, W₂; P] = ρ) (hS1 : 0 < S1) (hS2 : 0 < S2) (hK : 0 < K)
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hT : 0 < T) (hv : 0 < stulzEffVol σ1 σ2 ρ) :
    ∫ ω, Real.exp (-(r * T)) *
        max (max (bsTerminal S1 r σ1 T (W₁ ω)) (bsTerminal S2 r σ2 T (W₂ ω)) - K) 0 ∂P
      = stulzCallMax S1 S2 K r r r σ1 σ2 ρ T := by
  have hρ := sq_le_one_of_covariance_unit hW₁.hasGaussianLaw.memLp_two
    hW₂.hasGaussianLaw.memLp_two
    (by rw [hW₁.variance_eq, variance_id_gaussianReal, NNReal.coe_one])
    (by rw [hW₂.variance_eq, variance_id_gaussianReal, NNReal.coe_one]) hcov
  have hlaw := hasLaw_bivariateNormalLaw_of_gaussianPair hjoint hW₁ hW₂ hcov
  have hmeas : Measurable fun p : ℝ × ℝ ↦ Real.exp (-(r * T)) *
      max (max (bsTerminal S1 r σ1 T p.1) (bsTerminal S2 r σ2 T p.2) - K) 0 := by
    unfold bsTerminal
    fun_prop
  exact (hlaw.integral_comp hmeas.aestronglyMeasurable).trans
    (integral_stulz_payoff hρ hS1 hS2 hK hσ1 hσ2 hT hv)

/-- **The call on the minimum, derived** in the same model and under the same hypotheses as
`stulz_call_max_price`:
`𝔼[e^{−rT}·(min(S¹_T, S²_T) − K)⁺] = stulzCallMin S¹₀ S²₀ K r r r σ₁ σ₂ ρ T`.
Pointwise `(min(a, b) − K)⁺ = (a − K)⁺ + (b − K)⁺ − (max(a, b) − K)⁺`, so the price is the two
Black–Scholes calls (`bs_call_formula`) minus the call on the maximum (`stulz_call_max_price`),
which is `stulzCallMin` by the price-level parity `stulzCallMax_add_stulzCallMin`. -/
theorem stulz_call_min_price {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {W₁ W₂ : Ω → ℝ} {σ1 σ2 ρ S1 S2 K r T : ℝ}
    (hjoint : HasGaussianLaw (fun ω ↦ (W₁ ω, W₂ ω)) P)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hW₂ : HasLaw W₂ (gaussianReal 0 1) P)
    (hcov : cov[W₁, W₂; P] = ρ) (hS1 : 0 < S1) (hS2 : 0 < S2) (hK : 0 < K)
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hT : 0 < T) (hv : 0 < stulzEffVol σ1 σ2 ρ) :
    ∫ ω, Real.exp (-(r * T)) *
        max (min (bsTerminal S1 r σ1 T (W₁ ω)) (bsTerminal S2 r σ2 T (W₂ ω)) - K) 0 ∂P
      = stulzCallMin S1 S2 K r r r σ1 σ2 ρ T := by
  have hρ := sq_le_one_of_covariance_unit hW₁.hasGaussianLaw.memLp_two
    hW₂.hasGaussianLaw.memLp_two
    (by rw [hW₁.variance_eq, variance_id_gaussianReal, NNReal.coe_one])
    (by rw [hW₂.variance_eq, variance_id_gaussianReal, NNReal.coe_one]) hcov
  have hmax := stulz_call_max_price (r := r) hjoint hW₁ hW₂ hcov hS1 hS2 hK hσ1 hσ2 hT hv
  have hpar := stulzCallMax_add_stulzCallMin S1 S2 K r r r σ1 σ2 T hρ hS1 hS2 hK
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one] at hpar
  have hcall {S σ : ℝ} {W : Ω → ℝ} (hS : 0 < S) (hσ : 0 < σ)
      (hW : HasLaw W (gaussianReal 0 1) P) :
      ∫ ω, Real.exp (-(r * T)) * max (bsTerminal S r σ T (W ω) - K) 0 ∂P
        = bsGarmanCallFormula S K (Real.exp (-(r * T))) σ T := by
    rw [← bsCallFormula_eq_bsGarmanCallFormula_standard K r σ S T hS hK]
    simpa only [bsCallFormula, neg_mul] using
      bs_call_formula (⟨⟨hS, hσ, hT, hW⟩, hK⟩ : BSCallHyp P S K r σ T W)
  have hA := integrable_bsTerminal hW₁ S1 r σ1 T
  have hB := integrable_bsTerminal hW₂ S2 r σ2 T
  have ia : Integrable (fun ω ↦ Real.exp (-(r * T)) *
      max (bsTerminal S1 r σ1 T (W₁ ω) - K) 0) P :=
    ((hA.sub' (integrable_const K)).pos_part).const_mul (Real.exp (-(r * T)))
  have ib : Integrable (fun ω ↦ Real.exp (-(r * T)) *
      max (bsTerminal S2 r σ2 T (W₂ ω) - K) 0) P :=
    ((hB.sub' (integrable_const K)).pos_part).const_mul (Real.exp (-(r * T)))
  have im : Integrable (fun ω ↦ Real.exp (-(r * T)) *
      max (max (bsTerminal S1 r σ1 T (W₁ ω)) (bsTerminal S2 r σ2 T (W₂ ω)) - K) 0) P :=
    (((hA.sup hB).sub' (integrable_const K)).pos_part).const_mul (Real.exp (-(r * T)))
  have iab : Integrable (fun ω ↦ Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - K) 0
      + Real.exp (-(r * T)) * max (bsTerminal S2 r σ2 T (W₂ ω) - K) 0) P := ia.add ib
  have hpt (ω : Ω) : Real.exp (-(r * T)) *
        max (min (bsTerminal S1 r σ1 T (W₁ ω)) (bsTerminal S2 r σ2 T (W₂ ω)) - K) 0
      = (Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - K) 0
        + Real.exp (-(r * T)) * max (bsTerminal S2 r σ2 T (W₂ ω) - K) 0)
        - Real.exp (-(r * T)) *
          max (max (bsTerminal S1 r σ1 T (W₁ ω)) (bsTerminal S2 r σ2 T (W₂ ω)) - K) 0 := by
    generalize bsTerminal S1 r σ1 T (W₁ ω) = a
    generalize bsTerminal S2 r σ2 T (W₂ ω) = b
    generalize Real.exp (-(r * T)) = D
    simp only [min_def, max_def]
    split_ifs <;> first | (exfalso; linarith) | ring1
  calc _ = ∫ ω, ((Real.exp (-(r * T)) * max (bsTerminal S1 r σ1 T (W₁ ω) - K) 0
        + Real.exp (-(r * T)) * max (bsTerminal S2 r σ2 T (W₂ ω) - K) 0)
        - Real.exp (-(r * T)) *
          max (max (bsTerminal S1 r σ1 T (W₁ ω)) (bsTerminal S2 r σ2 T (W₂ ω)) - K) 0) ∂P :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = stulzCallMin S1 S2 K r r r σ1 σ2 ρ T := by
        rw [integral_sub iab im, integral_add ia ib, hcall hS1 hσ1 hW₁,
          hcall hS2 hσ2 hW₂, hmax]
        linarith

end MathFinLib

/-! ### The rainbow contracts on the two-asset market -/

namespace MathFinLib.Contracts.BlackScholes

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The call on the maximum is worth Stulz's price.** On the two-asset Black–Scholes market
`assets₂`, driven by a jointly Gaussian pair of standard-normal drivers with correlation `ρ`,
the contract `callOnMax K T` at the discount `e^{−rT}` is worth `stulzCallMax`. -/
theorem value_callOnMax {P : Measure Ω} [IsProbabilityMeasure P] {W₁ W₂ : Ω → ℝ}
    {σ₁ σ₂ ρ S1 S2 K r : ℝ} {T : ℝ≥0} (hjoint : HasGaussianLaw (fun ω ↦ (W₁ ω, W₂ ω)) P)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hW₂ : HasLaw W₂ (gaussianReal 0 1) P)
    (hcov : cov[W₁, W₂; P] = ρ) (hS1 : 0 < S1) (hS2 : 0 < S2) (hK : 0 < K)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hT : 0 < (T : ℝ)) (hv : 0 < stulzEffVol σ₁ σ₂ ρ) :
    (callOnMax K T).value P (fun _ _ ↦ Real.exp (-(r * T))) (assets₂ S1 S2 r σ₁ σ₂ T W₁ W₂)
      = stulzCallMax S1 S2 K r r r σ₁ σ₂ ρ T := by
  rw [callOnMax, Contract.value_pay]
  refine Eq.trans ?_ (stulz_call_max_price hjoint hW₁ hW₂ hcov hS1 hS2 hK hσ₁ hσ₂ hT hv)
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [Payoff.eval, scenarioAt, assets₂]

/-- **The call on the minimum is worth Stulz's price.** On the two-asset Black–Scholes market
`assets₂`, driven by a jointly Gaussian pair of standard-normal drivers with correlation `ρ`,
the contract `callOnMin K T` at the discount `e^{−rT}` is worth `stulzCallMin`. -/
theorem value_callOnMin {P : Measure Ω} [IsProbabilityMeasure P] {W₁ W₂ : Ω → ℝ}
    {σ₁ σ₂ ρ S1 S2 K r : ℝ} {T : ℝ≥0} (hjoint : HasGaussianLaw (fun ω ↦ (W₁ ω, W₂ ω)) P)
    (hW₁ : HasLaw W₁ (gaussianReal 0 1) P) (hW₂ : HasLaw W₂ (gaussianReal 0 1) P)
    (hcov : cov[W₁, W₂; P] = ρ) (hS1 : 0 < S1) (hS2 : 0 < S2) (hK : 0 < K)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hT : 0 < (T : ℝ)) (hv : 0 < stulzEffVol σ₁ σ₂ ρ) :
    (callOnMin K T).value P (fun _ _ ↦ Real.exp (-(r * T))) (assets₂ S1 S2 r σ₁ σ₂ T W₁ W₂)
      = stulzCallMin S1 S2 K r r r σ₁ σ₂ ρ T := by
  rw [callOnMin, Contract.value_pay]
  refine Eq.trans ?_ (stulz_call_min_price hjoint hW₁ hW₂ hcov hS1 hS2 hK hσ₁ hσ₂ hT hv)
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [Payoff.eval, scenarioAt, assets₂]

end MathFinLib.Contracts.BlackScholes

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The call on the maximum, valued in the two-asset Black–Scholes model with common carry
equal to the rate and drivers of law `bivariateNormalLaw ρ`. For a correlation parameter
satisfying `ρ ^ 2 ≤ 1`, both drivers are standard normal. -/
noncomputable def stulzCallMaxPrice (S₁ S₂ K r σ₁ σ₂ ρ : ℝ) (T : ℝ≥0) : ℝ :=
  (Contracts.callOnMax K T).value (bivariateNormalLaw ρ) (fun _ _ ↦ Real.exp (-(r * T)))
    (Contracts.BlackScholes.assets₂ S₁ S₂ r σ₁ σ₂ T Prod.fst Prod.snd)

/-- The call on the minimum in the same two-asset model. -/
noncomputable def stulzCallMinPrice (S₁ S₂ K r σ₁ σ₂ ρ : ℝ) (T : ℝ≥0) : ℝ :=
  (Contracts.callOnMin K T).value (bivariateNormalLaw ρ) (fun _ _ ↦ Real.exp (-(r * T)))
    (Contracts.BlackScholes.assets₂ S₁ S₂ r σ₁ σ₂ T Prod.fst Prod.snd)

/-- Stulz's maximum formula for the contract value at positive inputs and common carry. -/
theorem stulzCallMaxPrice_eq_formula {S₁ S₂ K r σ₁ σ₂ ρ : ℝ} {T : ℝ≥0} (hρ : ρ ^ 2 ≤ 1)
    (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hK : 0 < K) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hT : 0 < (T : ℝ)) (hv : 0 < stulzEffVol σ₁ σ₂ ρ) :
    stulzCallMaxPrice S₁ S₂ K r σ₁ σ₂ ρ T = stulzCallMax S₁ S₂ K r r r σ₁ σ₂ ρ T :=
  Contracts.BlackScholes.value_callOnMax IsGaussian.hasGaussianLaw_id
    ⟨measurable_fst.aemeasurable, map_fst_bivariateNormalLaw hρ⟩
    ⟨measurable_snd.aemeasurable, map_snd_bivariateNormalLaw ρ⟩
    (covariance_fst_snd_bivariateNormalLaw ρ) hS₁ hS₂ hK hσ₁ hσ₂ hT hv

/-- Stulz's minimum formula for the contract value at positive inputs and common carry. -/
theorem stulzCallMinPrice_eq_formula {S₁ S₂ K r σ₁ σ₂ ρ : ℝ} {T : ℝ≥0} (hρ : ρ ^ 2 ≤ 1)
    (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hK : 0 < K) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hT : 0 < (T : ℝ)) (hv : 0 < stulzEffVol σ₁ σ₂ ρ) :
    stulzCallMinPrice S₁ S₂ K r σ₁ σ₂ ρ T = stulzCallMin S₁ S₂ K r r r σ₁ σ₂ ρ T :=
  Contracts.BlackScholes.value_callOnMin IsGaussian.hasGaussianLaw_id
    ⟨measurable_fst.aemeasurable, map_fst_bivariateNormalLaw hρ⟩
    ⟨measurable_snd.aemeasurable, map_snd_bivariateNormalLaw ρ⟩
    (covariance_fst_snd_bivariateNormalLaw ρ) hS₁ hS₂ hK hσ₁ hσ₂ hT hv

open Filter Topology

/-- At strike zero the maximum is a better-of-two claim. Positive terminal spots
make the positive part redundant, so Margrabe prices the exchange component. -/
theorem stulzCallMaxPrice_zero_strike {S₁ S₂ σ₁ σ₂ ρ : ℝ} (r : ℝ) {T : ℝ≥0}
    (hρ : ρ ^ 2 ≤ 1) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hσ₂ : 0 < σ₂)
    (hT : 0 < (T : ℝ)) (hv : 0 < σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂) :
    stulzCallMaxPrice S₁ S₂ 0 r σ₁ σ₂ ρ T =
      S₂ + margrabePrice S₁ S₂ (stulzEffVol σ₁ σ₂ ρ) T := by
  rw [stulzCallMaxPrice, Contracts.callOnMax, Contracts.Contract.value_pay]
  refine Eq.trans ?_ (integral_betterOfTwo (r := r) (P := bivariateNormalLaw ρ)
    (W₁ := Prod.fst) (W₂ := Prod.snd) IsGaussian.hasGaussianLaw_id
    measurable_fst measurable_snd
    ⟨measurable_fst.aemeasurable, map_fst_bivariateNormalLaw hρ⟩
    ⟨measurable_snd.aemeasurable, map_snd_bivariateNormalLaw ρ⟩
    (covariance_fst_snd_bivariateNormalLaw ρ) hS₁ hS₂ hσ₂
    (Real.sqrt_pos.mpr hv) hT (Real.sq_sqrt hv.le))
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [Contracts.Payoff.eval, Contracts.scenarioAt, Contracts.BlackScholes.assets₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  simp [bsTerminal, max_eq_left (le_max_of_le_left (mul_pos hS₁ (Real.exp_pos _)).le)]

/-- Right continuity of the actual contract price at zero strike. The formula is
used only on the punctured half-line, where the strike is positive. -/
theorem tendsto_stulzCallMaxPrice_zero_strike {S₁ S₂ σ₁ σ₂ ρ : ℝ} (r : ℝ) {T : ℝ≥0}
    (hρ : ρ ^ 2 ≤ 1) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hT : 0 < (T : ℝ)) (hv : 0 < σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂) :
    Tendsto (fun K ↦ stulzCallMaxPrice S₁ S₂ K r σ₁ σ₂ ρ T) (𝓝[>] 0)
      (𝓝 (stulzCallMaxPrice S₁ S₂ 0 r σ₁ σ₂ ρ T)) := by
  have hvol : 0 < stulzEffVol σ₁ σ₂ ρ := Real.sqrt_pos.mpr hv
  rw [stulzCallMaxPrice_zero_strike r hρ hS₁ hS₂ hσ₂ hT hv,
    margrabePrice_eq_formula hS₁ hS₂ hvol hT]
  refine (tendsto_stulzCallMax_zero_strike (ρ := ρ) (r := r) hS₁ hS₂ hσ₁ hσ₂ hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with K hK
  exact (stulzCallMaxPrice_eq_formula hρ hS₁ hS₂ hK hσ₁ hσ₂ hT hvol).symm

end MathFinLib
