/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.RiskAversion
public import MathFinLib.Probability.Analysis.MeasurableCluster
public import MathFinLib.Probability.Brownian.SDE.ItoSubmartingale
public import MathFinLib.Probability.Brownian.SDE.QuadraticBackwardEquation

/-!
# Exponential utility with trading constraints

**The theorem of Hu, Imkeller and Müller.** An investor with the utility `-e^{-α x}` trades stocks
with the drift `b` and the volatility matrix `S`, driven by finitely many Brownian motions `B`, at
the interest rate `0`. The amounts held in the stocks have to lie in a closed set `A`: no short
sales, a cap on a position, a list of admissible portfolios. The set need not be convex. At `T` the
investor pays a bounded liability `F`. What counts for the wealth is the exposure `p = πS` of the
amounts `π` to the noise: `dX = p · (θ dt + dB)`, where `θ = Sᵀ(S Sᵀ)⁻¹ b` is the market price of
risk, and `p` lies in the random closed set `C = A S`. The largest expected utility of `X_T - F`
from the wealth `x` is `-e^{-α (x - Y_0)}`, where `Y` is the bounded solution of
`Y_T = F`, `dY = -(α/2 · dist²(Z + θ/α, C) - Z · θ - |θ|²/(2α)) dt + Z dB`, and a strategy is
optimal if and only if its exposure is a projection of `Z + θ/α` on `C`, at almost all times.

**The proof.** The driver is the smallest value of `α/2 |p - Z|² - p · θ` over `p ∈ C`. So
`e^{-α (X - Y)}` has a nonnegative drift for every strategy, and the drift vanishes for a
projection. Uniform integrability makes the process a submartingale. The backward equation has
quadratic growth in `Z` and is solved by
`IsQuadraticDriver.exists_unique_isScalarBSDESolution`. A projection is chosen predictably; its
distance from `Z` is at most `|Z|` plus a constant, and `∫ Z dB` has bounded mean oscillation, so
Kazamaki's theorem gives the uniform integrability of its utility.

**Admissible strategies.** The wealth has to satisfy its equation, and its utility, taken at all
stopping times up to `T`, has to be uniformly integrable. Hu, Imkeller and Müller also ask for a
finite mean of `∫ |p|² dt`. This is not needed: the upper bound and the characterisation of the
optimal strategies hold without it, and an optimal strategy with this property exists. Every bounded
predictable strategy with values in the constraint is admissible.

**Conventions.** The first part is about exposures `p` and a random constraint `C`, on any
filtration that contains the null sets; the second about amounts in stocks, on the Brownian
filtration, where `Y_0` is a number. `Y` is the solution of `Y_t = F + ∫_t^T f ds - ∫_t^T Z dB`, so
the driver `f` is minus the one of Hu, Imkeller and Müller.

## Main definitions

* `IsPredictableConstraint`: a random closed set, the closure of countably many predictable
  processes.
* `constrainedDriver`: the driver of the backward equation.
* `IsConstrainedStrategy`: an admissible strategy, in terms of the exposure.
* `noiseExposure`, `riskPrice`: the exposure `aS` of the amounts `a`, and the market price of risk.
* `IsEllipticMarket`: bounded predictable coefficients with a uniformly elliptic volatility.
* `IsConstrainedInvestment`: an admissible investment, in terms of the amounts.

## Main results

* `IsPredictableConstraint.exists_projection`: a predictable projection on the constraint.
* `half_mul_norm_sub_sq_sub_inner`: completing the square in an inner product space.
* `isLeast_constrainedDriver`, `constrainedDriver_eq_iff`: the driver as a smallest value.
* `submartingale_exp_wealth_sub`: the verification argument.
* `IsConstrainedStrategy.integral_caraUtility_le`,
  `IsConstrainedStrategy.integral_caraUtility_eq_iff`: the upper bound, and who reaches it.
* `exists_isConstrainedStrategy_of_norm_le`,
  `IsEllipticMarket.exists_isConstrainedInvestment_of_norm_le`: bounded strategies are admissible.
* `isGreatest_integral_caraUtility`: the value of the problem for exposures.
* `isScalarBSDESolution_of_deterministic`: the solution for deterministic coefficients.
* `ae_le_of_constraint_subset`: `Y` is larger under a stricter constraint.
* `measurable_matrix_inv_apply`: the entries of an inverse matrix are measurable.
* `IsEllipticMarket.isGreatest_integral_caraUtility_of_deterministic`: Merton's problem with
  constraints, in closed form for deterministic coefficients.
* `IsEllipticMarket.exists_isGreatest_integral_caraUtility`: the theorem for stocks.

## References

* [Y. Hu, P. Imkeller and M. Müller, *Utility maximization in incomplete
  markets*][HuImkellerMuller2005], Theorem 7 and Lemma 11
* [R. Tevzadze, *Solvability of backward stochastic differential equations with quadratic
  growth*][Tevzadze2008]

## Tags

utility maximization, exponential utility, trading constraints, short sales, incomplete market,
backward stochastic differential equation, quadratic growth, BMO martingale, measurable selection,
utility indifference price, MSC 91G10, MSC 60H10, MSC 60H30, JEL G11
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open MathFinLib.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open MathFinLib.ItoLocalMartingale (nullsAlg nullAugmentation condExp_sup_nulls)
open MathFinLib.AdaptedDrift (driftPath)
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT trimMeasureT)
open scoped NNReal ENNReal RealInnerProductSpace Matrix

namespace MathFinLib

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} [Fintype J]
  {C : ℝ≥0 → Ω → Set (EuclideanSpace ℝ J)} {θ : ℝ≥0 → Ω → EuclideanSpace ℝ J} {r Θ α : ℝ}

/-! ### Predictable constraints and projections -/

/-- **A predictable random constraint**: `C_t(ω)` is the closure of the values at `(t, ω)` of
countably many predictable processes, so it is closed and nonempty, and it has a point in the ball
of radius `r`. It need not be convex. -/
structure IsPredictableConstraint (ℱ : Filtration ℝ≥0 mΩ) (C : ℝ≥0 → Ω → Set (EuclideanSpace ℝ J))
    (r : ℝ) : Prop where
  /-- The set is the closure of countably many predictable processes. -/
  exists_closure_eq : ∃ c : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ J,
    (∀ n, IsStronglyPredictable ℱ (c n)) ∧ ∀ t ω, C t ω = closure (range fun n ↦ c n t ω)
  /-- The set has a point of norm at most `r`. -/
  exists_norm_le : ∀ t ω, ∃ v ∈ C t ω, ‖v‖ ≤ r

namespace IsPredictableConstraint

/-- The constraint is closed. -/
theorem isClosed (hC : IsPredictableConstraint ℱ C r) (t : ℝ≥0) (ω : Ω) : IsClosed (C t ω) := by
  obtain ⟨c, -, hc⟩ := hC.exists_closure_eq
  exact hc t ω ▸ isClosed_closure

/-- The distance to the constraint grows at most linearly. -/
theorem infDist_le (hC : IsPredictableConstraint ℱ C r) (t : ℝ≥0) (ω : Ω)
    (u : EuclideanSpace ℝ J) : infDist u (C t ω) ≤ ‖u‖ + r := by
  obtain ⟨v, hv, hvr⟩ := hC.exists_norm_le t ω
  refine (infDist_le_dist_of_mem hv).trans ?_
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The distance of a predictable process to the constraint is predictable. -/
theorem isStronglyPredictable_infDist (hC : IsPredictableConstraint ℱ C r)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ J} (hu : IsStronglyPredictable ℱ u) :
    IsStronglyPredictable ℱ fun t ω ↦ infDist (u t ω) (C t ω) := by
  obtain ⟨c, hcm, hc⟩ := hC.exists_closure_eq
  have h1 : (Function.uncurry fun t ω ↦ infDist (u t ω) (C t ω))
      = fun p ↦ ⨅ n, dist (Function.uncurry u p) (Function.uncurry (c n) p) := by
    ext p
    change infDist (u p.1 p.2) (C p.1 p.2) = _
    rw [hc, infDist_closure, infDist_eq_iInf]
    exact iInf_range' (fun y ↦ dist (u p.1 p.2) y) fun n ↦ c n p.1 p.2
  change StronglyMeasurable[ℱ.predictable] _
  rw [h1]
  exact (Measurable.iInf fun n ↦ (hu.dist (hcm n)).measurable).stronglyMeasurable

/-- **A predictable projection on the constraint**: a predictable process `p` with values in `C`
that is as close to the predictable process `u` as `C` permits. -/
theorem exists_projection (hC : IsPredictableConstraint ℱ C r)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ J} (hu : IsStronglyPredictable ℱ u) :
    ∃ p : ℝ≥0 → Ω → EuclideanSpace ℝ J, IsStronglyPredictable ℱ p ∧
      ∀ t ω, p t ω ∈ C t ω ∧ dist (u t ω) (p t ω) = infDist (u t ω) (C t ω) := by
  obtain ⟨c, hcm, hc⟩ := hC.exists_closure_eq
  have hd := hC.isStronglyPredictable_infDist hu
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hcm' (n : ℕ) : Measurable (Function.uncurry (c n)) := (hcm n).measurable
  have hum : Measurable (Function.uncurry u) := hu.measurable
  -- points of the dense sequence that are nearly as close as possible
  choose f hf hfs using fun k : ℕ ↦ exists_measurable_nat_find
    (fun (z : ℝ≥0 × Ω) n ↦ dist (u z.1 z.2) (c n z.1 z.2)
      < infDist (u z.1 z.2) (C z.1 z.2) + 1 / ((k : ℝ) + 1))
    fun n ↦ measurableSet_lt (hum.dist (hcm' n)) (hd.measurable.add_const _)
  have hf' (k : ℕ) (z : ℝ≥0 × Ω) : dist (u z.1 z.2) (c (f k z) z.1 z.2)
      < infDist (u z.1 z.2) (C z.1 z.2) + 1 / ((k : ℝ) + 1) := by
    refine hfs k z ?_
    have h1 : infDist (u z.1 z.2) (range fun n ↦ c n z.1 z.2)
        < infDist (u z.1 z.2) (C z.1 z.2) + 1 / ((k : ℝ) + 1) := by
      rw [hc, infDist_closure]
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (infDist_lt_iff (range_nonempty _)).1 h1
    exact ⟨n, hn⟩
  have hv (k : ℕ) : Measurable fun z : ℝ≥0 × Ω ↦ c (f k z) z.1 z.2 :=
    (measurable_from_prod_countable_right (f := fun q : ℕ × (ℝ≥0 × Ω) ↦ c q.1 q.2.1 q.2.2)
      hcm').comp ((hf k).prodMk measurable_id)
  obtain ⟨p, hp, hpc⟩ := exists_measurable_mapClusterPt _ hv fun z ↦ by
    refine (isBounded_closedBall (x := u z.1 z.2)
      (r := infDist (u z.1 z.2) (C z.1 z.2) + 1)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall, dist_comm]
    refine (hf' k z).le.trans (by gcongr; exact div_le_one_of_le₀ (by simp) (by positivity))
  refine ⟨fun t ω ↦ p (t, ω), hp.stronglyMeasurable, fun t ω ↦ ?_⟩
  have h1 (ε : ℝ) (hε : 0 < ε) : ∃ᶠ k in atTop, dist (c (f k (t, ω)) t ω) (p (t, ω)) < ε :=
    (hpc (t, ω)).frequently (ball_mem_nhds _ hε)
  have h2 : p (t, ω) ∈ C t ω := by
    rw [hc, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := (h1 ε hε).exists
    exact ⟨_, mem_range_self (f k (t, ω)), by rwa [dist_comm]⟩
  refine ⟨h2, le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (infDist_le_dist_of_mem h2)⟩
  obtain ⟨k, hk, hk'⟩ := ((h1 (ε / 2) (by positivity)).and_eventually
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε))).exists
  have h3 := dist_triangle (u t ω) (c (f k (t, ω)) t ω) (p (t, ω))
  have h4 := hf' k (t, ω)
  simp only at h4
  linarith

end IsPredictableConstraint

/-! ### The driver -/

/-- **The driver of the exponential utility problem** with risk aversion `α`, market price of risk
`θ` and constraint `C` for the exposure to the noise:
`f(t, z) = α/2 · dist²(z + θ_t/α, C_t) - z · θ_t - |θ_t|²/(2α)`. It does not depend on `y`. It is
the smallest value of `α/2 |p - z|² - p · θ_t` over `p ∈ C_t` (`isLeast_constrainedDriver`). -/
def constrainedDriver (α : ℝ) (θ : ℝ≥0 → Ω → EuclideanSpace ℝ J)
    (C : ℝ≥0 → Ω → Set (EuclideanSpace ℝ J)) (t : ℝ≥0) (ω : Ω) (_y : ℝ) (z : J → ℝ) : ℝ :=
  α / 2 * infDist (WithLp.toLp 2 z + α⁻¹ • θ t ω) (C t ω) ^ 2 - ⟪WithLp.toLp 2 z, θ t ω⟫
    - ‖θ t ω‖ ^ 2 / (2 * α)

/-- **Completing the square** in a real inner product space: the value of `a/2 |p - z|² - p · q` in
terms of the distance of `p` from `z + q/a`, the point where it is smallest. -/
theorem half_mul_norm_sub_sq_sub_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (p z q : E) :
    a / 2 * ‖p - z‖ ^ 2 - ⟪p, q⟫
      = a / 2 * ‖z + a⁻¹ • q - p‖ ^ 2 - ⟪z, q⟫ - ‖q‖ ^ 2 / (2 * a) := by
  have h1 : z + a⁻¹ • q - p = a⁻¹ • q - (p - z) := by abel
  rw [h1, norm_sub_sq_real (a⁻¹ • q), norm_smul, real_inner_smul_left, inner_sub_right,
    real_inner_comm p q, real_inner_comm z q, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

omit mΩ in
/-- The driver is at most the value at any point of the constraint. -/
theorem constrainedDriver_le (hα : 0 < α) {t : ℝ≥0} {ω : Ω} {p : EuclideanSpace ℝ J}
    (hp : p ∈ C t ω) (y : ℝ) (z : J → ℝ) :
    constrainedDriver α θ C t ω y z ≤ α / 2 * ‖p - WithLp.toLp 2 z‖ ^ 2 - ⟪p, θ t ω⟫ := by
  rw [half_mul_norm_sub_sq_sub_inner hα.ne', ← dist_eq_norm, constrainedDriver]
  gcongr
  · exact infDist_nonneg
  · exact infDist_le_dist_of_mem hp

omit mΩ in
/-- The value at a projection of `z + θ/α` on the constraint, and only there. -/
theorem constrainedDriver_eq_iff (hα : 0 < α) {t : ℝ≥0} {ω : Ω} {p : EuclideanSpace ℝ J}
    (y : ℝ) (z : J → ℝ) :
    constrainedDriver α θ C t ω y z = α / 2 * ‖p - WithLp.toLp 2 z‖ ^ 2 - ⟪p, θ t ω⟫
      ↔ dist (WithLp.toLp 2 z + α⁻¹ • θ t ω) p
        = infDist (WithLp.toLp 2 z + α⁻¹ • θ t ω) (C t ω) := by
  rw [half_mul_norm_sub_sq_sub_inner hα.ne', ← dist_eq_norm, constrainedDriver, sub_left_inj,
    sub_left_inj, mul_right_inj' (by positivity), sq_eq_sq₀ infDist_nonneg dist_nonneg, eq_comm]

omit mΩ in
/-- The driver is the smallest value of `α/2 |p - z|² - p · θ` over a closed constraint. -/
theorem isLeast_constrainedDriver (hα : 0 < α) {t : ℝ≥0} {ω : Ω} (hC : IsClosed (C t ω))
    (hC0 : (C t ω).Nonempty) (y : ℝ) (z : J → ℝ) :
    IsLeast ((fun p ↦ α / 2 * ‖p - WithLp.toLp 2 z‖ ^ 2 - ⟪p, θ t ω⟫) '' C t ω)
      (constrainedDriver α θ C t ω y z) := by
  obtain ⟨p, hp, h1⟩ := hC.exists_infDist_eq_dist hC0 (WithLp.toLp 2 z + α⁻¹ • θ t ω)
  refine ⟨⟨p, hp, ((constrainedDriver_eq_iff hα y z).2 h1.symm).symm⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact constrainedDriver_le hα hq y z

/-- The driver has quadratic growth. -/
theorem exists_isQuadraticDriver_constrainedDriver (hα : 0 < α) (hC : IsPredictableConstraint ℱ C r)
    (hθ : IsStronglyPredictable ℱ θ) (hθΘ : ∀ t ω, ‖θ t ω‖ ≤ Θ) (T : ℝ≥0) :
    ∃ K, IsQuadraticDriver ℱ T K (constrainedDriver α θ C) := by
  have hd (t : ℝ≥0) (ω : Ω) (u : EuclideanSpace ℝ J) : infDist u (C t ω) ≤ ‖u‖ + |r| :=
    (hC.infDist_le t ω u).trans (by gcongr; exact le_abs_self r)
  replace hθΘ (t : ℝ≥0) (ω : Ω) : ‖θ t ω‖ ≤ |Θ| := (hθΘ t ω).trans (le_abs_self Θ)
  have hΘ : 0 ≤ |Θ| := abs_nonneg Θ
  have hr : 0 ≤ |r| := abs_nonneg r
  generalize |Θ| = Θ at hθΘ hΘ
  generalize |r| = r at hd hr
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ ∀ z : J → ℝ, ‖WithLp.toLp 2 z‖ ≤ s * ‖z‖ :=
    ⟨(Fintype.card J : ℝ) ^ (2⁻¹ : ℝ), by positivity, fun z ↦ by
      simpa using (PiLp.lipschitzWith_toLp 2 fun _ : J ↦ ℝ).dist_le_mul z 0⟩
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  have hK1 : 0 ≤ s * (α / 2 * s + 2 * Θ + α * r) := by positivity
  have hK2 : 0 ≤ α / 2 * (α⁻¹ * Θ + r) ^ 2 + Θ ^ 2 / (2 * α) := by positivity
  have hθα (t : ℝ≥0) (ω : Ω) : ‖α⁻¹ • θ t ω‖ ≤ α⁻¹ * Θ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hαi]
    gcongr
    exact hθΘ t ω
  refine ⟨Real.toNNReal (s * (α / 2 * s + 2 * Θ + α * r)
    + (α / 2 * (α⁻¹ * Θ + r) ^ 2 + Θ ^ 2 / (2 * α))), fun y z ↦ ?_,
    fun t _ ω y y' z z' ↦ ?_, fun t _ ω ↦ ?_⟩
  · have h1 : IsStronglyPredictable ℱ fun t ω ↦ WithLp.toLp 2 z + α⁻¹ • θ t ω :=
      (hθ.const_smul α⁻¹).const_add _
    have h2 := hC.isStronglyPredictable_infDist h1
    exact (((h2.pow 2).const_mul _).sub
      (stronglyMeasurable_const.inner hθ)).sub ((hθ.norm.pow 2).mul_const _)
  · rw [Real.coe_toNNReal _ (add_nonneg hK1 hK2)]
    set u := WithLp.toLp 2 z + α⁻¹ • θ t ω with hu
    set u' := WithLp.toLp 2 z' + α⁻¹ • θ t ω with hu'
    have h1 : ‖WithLp.toLp 2 z - WithLp.toLp 2 z'‖ ≤ s * ‖z - z'‖ := hs (z - z')
    have h2 : |infDist u (C t ω) - infDist u' (C t ω)| ≤ s * ‖z - z'‖ := by
      have h3 := (lipschitz_infDist_pt (C t ω)).dist_le_mul u u'
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, hu, hu',
        add_sub_add_right_eq_sub] at h3
      exact h3.trans h1
    have h3 : infDist u (C t ω) + infDist u' (C t ω)
        ≤ s * (‖z‖ + ‖z'‖) + 2 * (α⁻¹ * Θ + r) := by
      have h4 := hd t ω u
      have h5 := hd t ω u'
      have h6 := (norm_add_le _ _ : ‖u‖ ≤ _)
      have h7 := (norm_add_le _ _ : ‖u'‖ ≤ _)
      linarith [hθα t ω, hs z, hs z']
    have h4 : |⟪WithLp.toLp 2 z, θ t ω⟫ - ⟪WithLp.toLp 2 z', θ t ω⟫| ≤ s * ‖z - z'‖ * Θ := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 (hθΘ t ω) (norm_nonneg _)
        (by positivity))
    have h5 : |infDist u (C t ω) ^ 2 - infDist u' (C t ω) ^ 2|
        ≤ (s * (‖z‖ + ‖z'‖) + 2 * (α⁻¹ * Θ + r)) * (s * ‖z - z'‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg infDist_nonneg infDist_nonneg)]
      exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    have h6 : constrainedDriver α θ C t ω y z - constrainedDriver α θ C t ω y' z'
        = α / 2 * (infDist u (C t ω) ^ 2 - infDist u' (C t ω) ^ 2)
          - (⟪WithLp.toLp 2 z, θ t ω⟫ - ⟪WithLp.toLp 2 z', θ t ω⟫) := by
      simp only [constrainedDriver, hu, hu']
      ring
    rw [h6]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (half_pos hα)]
    have h7 : α / 2 * ((s * (‖z‖ + ‖z'‖) + 2 * (α⁻¹ * Θ + r)) * (s * ‖z - z'‖))
          + s * ‖z - z'‖ * Θ
        = s * (α / 2 * s * (‖z‖ + ‖z'‖) + 2 * Θ + α * r) * ‖z - z'‖ := by
      field_simp
      ring
    refine (add_le_add (mul_le_mul_of_nonneg_left h5 (half_pos hα).le) h4).trans ?_
    rw [h7]
    have h8 : s * (α / 2 * s * (‖z‖ + ‖z'‖) + 2 * Θ + α * r)
        ≤ s * (α / 2 * s + 2 * Θ + α * r) * (1 + ‖z‖ + ‖z'‖) := by
      have : 0 ≤ s * ((α / 2 * s) + (2 * Θ + α * r) * (‖z‖ + ‖z'‖)) := by positivity
      linarith
    have h9 : 0 ≤ ‖z - z'‖ := norm_nonneg _
    have h10 : 0 ≤ (1 + ‖z‖ + ‖z'‖) * ‖z - z'‖ := by positivity
    have h11 := mul_le_mul_of_nonneg_right h8 h9
    have h12 : 0 ≤ |y - y'| := abs_nonneg _
    have h13 := mul_nonneg hK2 h10
    have h14 := mul_nonneg (add_nonneg hK1 hK2) h12
    linarith
  · rw [Real.coe_toNNReal _ (add_nonneg hK1 hK2)]
    have h1 : infDist (WithLp.toLp 2 (0 : J → ℝ) + α⁻¹ • θ t ω) (C t ω) ≤ α⁻¹ * Θ + r := by
      refine (hd t ω _).trans ?_
      gcongr
      simpa using hθα t ω
    have h2 : α / 2 * infDist (WithLp.toLp 2 (0 : J → ℝ) + α⁻¹ • θ t ω) (C t ω) ^ 2
        ≤ α / 2 * (α⁻¹ * Θ + r) ^ 2 := by
      gcongr
      exact infDist_nonneg
    have h3 : ‖θ t ω‖ ^ 2 / (2 * α) ≤ Θ ^ 2 / (2 * α) := by
      gcongr
      exact hθΘ t ω
    have h4 : 0 ≤ α / 2 * infDist (WithLp.toLp 2 (0 : J → ℝ) + α⁻¹ • θ t ω) (C t ω) ^ 2 := by
      positivity
    have h5 : 0 ≤ ‖θ t ω‖ ^ 2 / (2 * α) := by positivity
    simp only [constrainedDriver, WithLp.toLp_zero, inner_zero_left, sub_zero] at h2 h4 ⊢
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ Θ ^ 2 / (2 * α) by positivity]

/-! ### Strategies -/

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {hB : IsBrownianFamily B ℱ μ} {F : Ω → ℝ} {Y X : ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → J → ℝ}
  {p : ℝ≥0 → Ω → EuclideanSpace ℝ J} {x R : ℝ}

/-- **An admissible strategy with values in `C`** for the exponential utility with risk aversion
`α`, from the wealth `x`: the exposure `p` to the noise `B` lies in `C`, the wealth `X` satisfies
`dX = p · θ dt + p · dB`, and the utility of the wealth, taken at all stopping times up to `T`, is
uniformly integrable. The wealth equation says that `p` agrees at almost all times and outcomes with
a predictable process that is square integrable along the paths; a finite mean of `∫ |p|² dt`, which
Hu, Imkeller and Müller ask for, is not needed. -/
structure IsConstrainedStrategy (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (θ : ℝ≥0 → Ω → EuclideanSpace ℝ J) (C : ℝ≥0 → Ω → Set (EuclideanSpace ℝ J)) (α x : ℝ)
    (p : ℝ≥0 → Ω → EuclideanSpace ℝ J) (X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The exposure satisfies the constraint. -/
  mem : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, p t ω ∈ C t ω
  /-- The wealth equation. -/
  wealth : HasItoDifferential hB T X (fun t ω ↦ ⟪p t ω, θ t ω⟫) fun j t ω ↦ p t ω j
  /-- The initial wealth. -/
  initial : ∀ᵐ ω ∂μ, X 0 ω = x
  /-- The utility of the wealth is of class D up to `T`. -/
  classD : ClassD (fun t ω ↦ caraUtility α (X (min t T) ω)) ℱ μ

/-! ### Verification -/

/-- The process `e^{-α (X - Y)}` and its drift, which `constrainedDriver_le` makes nonnegative. -/
private lemma hasItoDifferential_exp (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : HasItoDifferential hB T X (fun t ω ↦ ⟪p t ω, θ t ω⟫) fun j t ω ↦ p t ω j)
    (hY : IsBoundedItoProcess hB T Y
      (fun t ω ↦ constrainedDriver α θ C t ω (Y t ω) (Z t ω)) Z R) :
    HasItoDifferential hB T (fun t ω ↦ Real.exp (-α * (X t ω - Y t ω)))
      (fun t ω ↦ α * Real.exp (-α * (X t ω - Y t ω)) * (α / 2 * ‖p t ω - WithLp.toLp 2 (Z t ω)‖ ^ 2
        - ⟪p t ω, θ t ω⟫ - constrainedDriver α θ C t ω (Y t ω) (Z t ω)))
      fun j t ω ↦ -α * Real.exp (-α * (X t ω - Y t ω)) * (p t ω j - Z t ω j) := by
  have h1 (w : ℝ) : HasDerivAt (fun w ↦ Real.exp (-α * w)) (-α * Real.exp (-α * w)) w := by
    simpa [mul_comm] using ((hasDerivAt_id w).const_mul (-α)).exp
  have h2 : deriv (fun w ↦ Real.exp (-α * w)) = fun w ↦ -α * Real.exp (-α * w) :=
    funext fun w ↦ (h1 w).deriv
  have h3 : deriv (deriv fun w ↦ Real.exp (-α * w)) = fun w ↦ -α * (-α * Real.exp (-α * w)) := by
    rw [h2]
    exact funext fun w ↦ ((h1 w).const_mul (-α)).deriv
  have h4 : ContDiff ℝ 2 fun w ↦ Real.exp (-α * w) := by fun_prop
  refine ((hX.sub hY.ito hBc).comp_scalar hBc h0 isOpen_univ h4.contDiffOn
    (ae_of_all _ fun _ _ _ ↦ mem_univ _)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp only [h2]
  simp only [h3]
  simp only [h2, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, ← pow_two]
  ring

/-- `e^{-α (X - Y)}` is of class D together with the utility of `X`. -/
private lemma classD_exp (hY : IsScalarBSDESolution hB T (constrainedDriver α θ C) F Y Z)
    (hα : 0 < α) (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hX : ClassD (fun t ω ↦ caraUtility α (X (min t T) ω)) ℱ μ) :
    ClassD (fun t ω ↦ Real.exp (-α * (X (min t T) ω - Y (min t T) ω))) ℱ μ := by
  obtain ⟨hYa, hYc, -⟩ := isScalarBSDESolution_iff.1 hY
  have h1 : IsStronglyProgressive ℱ fun t ω ↦ Real.exp (α * Y (min t T) ω) := by
    refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t ↦
      Real.continuous_exp.comp_stronglyMeasurable (((hYa (min t T)).mono
        (ℱ.mono (min_le_left _ _))).const_mul α)) fun ω ↦ ?_
    exact Real.continuous_exp.comp (continuous_const.mul
      ((hYc ω).comp (continuous_id.min continuous_const)))
  have h2 (t : ℝ≥0) (ω : Ω) : Real.exp (-α * (X (min t T) ω - Y (min t T) ω))
      = -caraUtility α (X (min t T) ω) * Real.exp (α * Y (min t T) ω) := by
    rw [caraUtility, neg_neg, ← Real.exp_add]
    ring_nf
  refine hX.of_ae_abs_le (c := Real.exp (α * R)) ?_ ?_
  · simp only [h2]
    exact fun t ↦ (hX.isStronglyProgressive t).neg.mul (h1 t)
  · filter_upwards [hR] with ω h3 t
    rw [h2, abs_mul, abs_neg, mul_comm, Real.abs_exp]
    gcongr
    exact (le_abs_self _).trans (h3 _ (min_le_right _ _))

/-- **Verification.** Let `(Y, Z)` solve the backward equation with the driver of the problem and
the terminal value `F`, with `|Y| ≤ R`. For every wealth process `X` with an exposure in `C` and
with a uniformly integrable utility, `e^{-α (X_t - Y_t)}` is a submartingale up to `T`: from the
time `t` on the expected utility of `X_T - F` is at most the utility of `X_t - Y_t`. -/
theorem submartingale_exp_wealth_sub (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α)
    (hY : IsScalarBSDESolution hB T (constrainedDriver α θ C) F Y Z)
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hp : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, p t ω ∈ C t ω)
    (hX : HasItoDifferential hB T X (fun t ω ↦ ⟪p t ω, θ t ω⟫) fun j t ω ↦ p t ω j)
    (hD : ClassD (fun t ω ↦ caraUtility α (X (min t T) ω)) ℱ μ) :
    Submartingale (fun t ω ↦ Real.exp (-α * (X (min t T) ω - Y (min t T) ω))) ℱ μ := by
  refine (hasItoDifferential_exp h0 hBc hX (hY.isBoundedItoProcess hBc hR)).submartingale_of_classD
    h0 hBc ?_ (classD_exp hY hα hR hD)
  filter_upwards [hp] with ω h1
  filter_upwards [h1] with t h2
  exact mul_nonneg (by positivity) (sub_nonneg.2 (constrainedDriver_le hα h2 _ _))

namespace IsConstrainedStrategy

/-- The utility of the terminal wealth after the payment of `F`, in terms of the submartingale. -/
private lemma integral_eq (h : IsConstrainedStrategy hB T θ C α x p X)
    (hY : IsScalarBSDESolution hB T (constrainedDriver α θ C) F Y Z) :
    ∫ ω, caraUtility α (X T ω - F ω) ∂μ = -∫ ω, Real.exp (-α * (X T ω - Y T ω)) ∂μ ∧
      ∫ ω, caraUtility α (x - Y 0 ω) ∂μ = -∫ ω, Real.exp (-α * (X 0 ω - Y 0 ω)) ∂μ := by
  simp only [caraUtility, integral_neg]
  refine ⟨congrArg _ (integral_congr_ae ?_), congrArg _ (integral_congr_ae ?_)⟩
  · filter_upwards [hY.terminal] with ω h1
    rw [h1]
  · filter_upwards [h.initial] with ω h1
    rw [h1]

/-- **The upper bound**: no strategy has a larger expected utility than the certain wealth
`x - Y_0`. -/
theorem integral_caraUtility_le (h : IsConstrainedStrategy hB T θ C α x p X)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α)
    (hY : IsScalarBSDESolution hB T (constrainedDriver α θ C) F Y Z)
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) :
    ∫ ω, caraUtility α (X T ω - F ω) ∂μ ≤ ∫ ω, caraUtility α (x - Y 0 ω) ∂μ := by
  rw [(h.integral_eq hY).1, (h.integral_eq hY).2]
  simpa using (submartingale_exp_wealth_sub h0 hBc hα hY hR h.mem h.wealth h.classD).setIntegral_le
    (zero_le (a := T)) MeasurableSet.univ

/-- **Optimality**: a strategy reaches the upper bound if and only if its exposure is a projection
of `Z + θ/α` on the constraint, at almost every time and outcome. -/
theorem integral_caraUtility_eq_iff (h : IsConstrainedStrategy hB T θ C α x p X)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α)
    (hY : IsScalarBSDESolution hB T (constrainedDriver α θ C) F Y Z)
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) :
    ∫ ω, caraUtility α (X T ω - F ω) ∂μ = ∫ ω, caraUtility α (x - Y 0 ω) ∂μ ↔
      ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, dist (WithLp.toLp 2 (Z t ω) + α⁻¹ • θ t ω) (p t ω)
        = infDist (WithLp.toLp 2 (Z t ω) + α⁻¹ • θ t ω) (C t ω) := by
  have hE := hasItoDifferential_exp h0 hBc h.wealth (hY.isBoundedItoProcess hBc hR)
  rw [(h.integral_eq hY).1, (h.integral_eq hY).2, neg_inj,
    hE.integral_eq_iff_of_classD h0 hBc ?_ (classD_exp hY hα hR h.classD)]
  · refine eventually_congr (ae_of_all _ fun ω ↦ eventually_congr (ae_of_all _ fun t ↦ ?_))
    rw [mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, eq_comm,
      constrainedDriver_eq_iff hα]
  · filter_upwards [h.mem] with ω h1
    filter_upwards [h1] with t h2
    exact mul_nonneg (by positivity) (sub_nonneg.2 (constrainedDriver_le hα h2 _ _))

end IsConstrainedStrategy

/-! ### Existence of strategies -/

/-- If the conditional means of `∫ u² dt` are bounded, almost every path of `u` is square
integrable. -/
private lemma ae_memLp_two_of_condIntegralLE {u : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hu : Measurable (Function.uncurry u)) (hK : CondIntegralLE ℱ μ T (fun t ω ↦ u t ω ^ 2) K) :
    ∀ᵐ ω ∂μ, MemLp (fun t ↦ u t ω) 2 (timeMeasureT T) := by
  have h1 := hK 0 zero_le univ .univ
  rw [Measure.restrict_univ, measure_univ, mul_one] at h1
  have h2 : Measurable fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (u q.1 q.2 ^ 2) :=
    (hu.pow_const 2).ennreal_ofReal
  filter_upwards [ae_lt_top (Measurable.lintegral_prod_left' h2)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)] with ω h3
  have h4 : Measurable fun t ↦ u t ω := hu.comp measurable_prodMk_right
  exact (memLp_two_iff_integrable_sq h4.aestronglyMeasurable).2
    ⟨(h4.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ sq_nonneg _)).2 h3⟩

/-- A predictable exposure is square integrable along the paths if its distance from the noise of a
bounded Itô process has bounded mean oscillation. -/
private lemma predictableMemLp_exposure (h0 : nullsAlg mΩ μ ≤ ℱ 0) {G : ℝ≥0 → Ω → ℝ}
    (hY : IsBoundedItoProcess hB T Y G Z R) (hp : IsStronglyPredictable ℱ p) {K : ℝ}
    (hK : CondIntegralLE ℱ μ T (fun t ω ↦ ‖p t ω - WithLp.toLp 2 (Z t ω)‖ ^ 2) K) (j : J) :
    PredictableMemLp ℱ μ T 2 fun t ω ↦ p t ω j := by
  have hproj (j : J) : Continuous fun v : EuclideanSpace ℝ J ↦ v j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hpm : Measurable (Function.uncurry p) := (hp.mono ℱ.predictable_le_prod).measurable
  have hdm : Measurable (Function.uncurry fun t ω ↦ ‖p t ω - WithLp.toLp 2 (Z t ω)‖) :=
    (hpm.sub ((PiLp.continuous_toLp 2 _).measurable.comp hY.meas)).norm
  have hdL := ae_memLp_two_of_condIntegralLE (u := fun t ω ↦ ‖p t ω - WithLp.toLp 2 (Z t ω)‖) hdm hK
  refine .of_ae h0 ((hproj j).comp_stronglyMeasurable hp) ?_
  obtain ⟨v, -, hv, hve⟩ := hY.ito.noise j
  filter_upwards [hdL, hve] with ω h1 h2
  refine (h1.add (hv ω).norm).mono' (((hproj j).measurable.comp
    hpm).comp measurable_prodMk_right).aestronglyMeasurable (h2.mono fun t h3 ↦ ?_)
  have h4 := PiLp.norm_apply_le (p t ω - WithLp.toLp 2 (Z t ω)) j
  have h5 := norm_add_le ((p t ω - WithLp.toLp 2 (Z t ω)) j) (Z t ω j)
  simp only [PiLp.sub_apply, sub_add_cancel] at h4 h5
  simp only [Pi.add_apply, h3]
  linarith

/-- The wealth of an exposure that is square integrable along the paths. -/
private lemma exists_wealth (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hθ : IsStronglyPredictable ℱ θ) (hθΘ : ∀ t ω, ‖θ t ω‖ ≤ Θ)
    (hpL : ∀ j, PredictableMemLp ℱ μ T 2 fun t ω ↦ p t ω j) (x : ℝ) :
    ∃ X, StronglyAdapted ℱ X ∧ (∀ ω, Continuous fun t ↦ X t ω) ∧ (∀ᵐ ω ∂μ, X 0 ω = x) ∧
      HasItoDifferential hB T X (fun t ω ↦ ⟪p t ω, θ t ω⟫) fun j t ω ↦ p t ω j := by
  have hproj (j : J) : Continuous fun v : EuclideanSpace ℝ J ↦ v j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hθL (j : J) : PredictableMemLp ℱ μ T 2 fun t ω ↦ θ t ω j := by
    refine .of_ae h0 ((hproj j).comp_stronglyMeasurable hθ) (ae_of_all _ fun ω ↦ .of_bound
      (((hproj j).measurable.comp (hθ.mono ℱ.predictable_le_prod).measurable).comp
        measurable_prodMk_right).aestronglyMeasurable Θ (ae_of_all _ fun t ↦ ?_))
    exact (PiLp.norm_apply_le (θ t ω) j).trans (hθΘ t ω)
  have hpθ : PredictableMemLp ℱ μ T 1 fun t ω ↦ ⟪p t ω, θ t ω⟫ :=
    (PredictableMemLp.sum Finset.univ fun j ↦ (hθL j).mul (r := 1) (hpL j)).congr
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp [PiLp.inner_apply])
  choose σ hσ hσe using fun j ↦ (hpL j).exists_pathwiseSquareIntegrable
  have hW : HasItoDifferential hB T (fun t ω ↦ x + driftPath (fun t ω ↦ ⟪p t ω, θ t ω⟫) t ω
      + ∑ j, localItoMod (hB.filtered j) (hσ j) t ω) (fun t ω ↦ ⟪p t ω, θ t ω⟫)
      fun j t ω ↦ p t ω j :=
    .of_eq (x := fun _ ↦ x) measurable_const hpθ hσ hσe (ae_of_all _ fun _ _ _ ↦ rfl)
  obtain ⟨X, hXa, hXc, hXe⟩ := hW.exists_version hBc h0
  refine ⟨X, hXa, hXc, ?_, hW.congr (hXe.mono fun ω h t ht ↦ (h t ht).symm)
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  filter_upwards [hXe, ae_all_iff.2 fun j ↦ localItoMod_zero_ae (hB.filtered j) (hBc j) (hσ j)]
    with ω h1 h2
  rw [h1 0 zero_le, Finset.sum_eq_zero fun j _ ↦ h2 j]
  simp [driftPath]

/-- An exposure `p` with values in `C` is admissible if `∫ (p - Z) dB` has bounded mean oscillation,
where `Z` is the noise of a bounded process `Y` with the drift `-G`, and if `e^{-α (X - Y)}` has a
drift of at most `α D` times its value. -/
private lemma exists_isConstrainedStrategy_aux (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α) (hθ : IsStronglyPredictable ℱ θ)
    (hθΘ : ∀ t ω, ‖θ t ω‖ ≤ Θ) {G : ℝ≥0 → Ω → ℝ} (hY : IsBoundedItoProcess hB T Y G Z R)
    (hp : IsStronglyPredictable ℱ p) (hpC : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, p t ω ∈ C t ω) {D K : ℝ}
    (hD : 0 ≤ D) (hpG : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
      α / 2 * ‖p t ω - WithLp.toLp 2 (Z t ω)‖ ^ 2 - ⟪p t ω, θ t ω⟫ ≤ G t ω + D)
    (hK : CondIntegralLE ℱ μ T (fun t ω ↦ ‖p t ω - WithLp.toLp 2 (Z t ω)‖ ^ 2) K) (x : ℝ) :
    ∃ X, IsConstrainedStrategy hB T θ C α x p X := by
  obtain ⟨X, hXa, hXc, hX0, hX⟩ := exists_wealth (hB := hB) h0 hBc hθ hθΘ
    (predictableMemLp_exposure h0 hY hp hK) x
  refine ⟨X, hpC, hX, hX0, ?_⟩
  -- `-α (X - Y)` without the part `q` of its drift is the logarithm of an exponential martingale
  let ζ (j : J) (t : ℝ≥0) (ω : Ω) : ℝ := -α * (p t ω j - Z t ω j)
  have hζ (t : ℝ≥0) (ω : Ω) :
      ∑ j, ζ j t ω ^ 2 = α ^ 2 * ‖p t ω - WithLp.toLp 2 (Z t ω)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [ζ, PiLp.sub_apply]; ring
  have hL : HasItoDifferential hB T (fun t ω ↦ -α * (X t ω - Y t ω))
      (fun t ω ↦ -α * (⟪p t ω, θ t ω⟫ + G t ω)) ζ := by
    have h1 : deriv (fun w ↦ -α * w) = fun _ ↦ -α := by
      ext w
      simp
    have h2 : ContDiff ℝ 2 fun w ↦ -α * w := by fun_prop
    exact ((hX.sub hY.ito hBc).comp_scalar hBc h0 isOpen_univ h2.contDiffOn
      (ae_of_all _ fun _ _ _ ↦ mem_univ _)).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp only [h1, deriv_const]; ring)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp only [h1, ζ]
  let q (t : ℝ≥0) (ω : Ω) : ℝ := -α * (⟪p t ω, θ t ω⟫ + G t ω) + 1 / 2 * ∑ j, ζ j t ω ^ 2
  have hq : PredictableMemLp ℱ μ T 1 q :=
    hL.drift.add (.const_mul _ (.sum _ fun j ↦ ((hL.noise j).mul (r := 1) (hL.noise j)).congr
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ (pow_two _).symm)))
  have hqD : ∀ᵐ ω ∂μ, ∀ t ≤ T, driftPath q t ω ≤ α * (D * T) := by
    obtain ⟨v, -, hv, hve⟩ := hq
    filter_upwards [hpG, hve] with ω h1 h2 t ht
    have h3 : Integrable (fun s ↦ q s ω) (timeMeasureT T) :=
      (memLp_one_iff_integrable.1 (hv ω)).congr h2
    have h4 : timeMeasure.restrict (Ioc 0 t) ≤ timeMeasureT T :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)
    calc driftPath q t ω ≤ driftPath (fun _ _ ↦ α * D) t ω := by
          refine integral_mono_ae (h3.mono_measure h4)
            ((integrable_const (α * D)).mono_measure h4) (ae_mono h4 (h1.mono fun s h5 ↦ ?_))
          have h6 := mul_le_mul_of_nonneg_left h5 hα.le
          simp only [q, hζ]
          linarith
      _ = t * (α * D) := AdaptedDrift.driftPath_const _ _ _
      _ ≤ T * (α * D) := by gcongr
      _ = _ := by ring
  have hM : HasItoDifferential hB T (fun t ω ↦ -α * (X t ω - Y t ω) - driftPath q t ω)
      (fun t ω ↦ -(1 / 2 * ∑ j, ζ j t ω ^ 2)) ζ :=
    (hL.sub (.of_driftPath hB hBc (x := fun _ ↦ 0) measurable_const hq
      (ae_of_all _ fun ω t _ ↦ (zero_add _).symm)) hBc).congr (ae_of_all _ fun _ _ _ ↦ rfl)
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by simp only [q]; ring)
      fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ sub_zero _
  have hK0 : CondIntegralLE ℱ μ T (fun t ω ↦ ∑ j, ζ j t ω ^ 2) (α ^ 2 * max K 0 + 0 * T) :=
    (hK.mono (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ le_rfl) (le_max_left K 0)).of_le_mul
      (le_max_right K 0) (sq_nonneg α) le_rfl
      (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ by rw [hζ, add_zero])
  obtain ⟨N, -, -, hN, hNe⟩ := hM.exists_martingale_exp h0 hBc hK0
  refine hN.of_ae_abs_le (c := Real.exp (α * (D * T + |x| + 2 * R))) ?_ ?_
  · refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t ↦ ?_) fun ω ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_const_mul (-α))).neg).comp_stronglyMeasurable
        ((hXa (min t T)).mono (ℱ.mono (min_le_left _ _)))
    · exact ((Real.continuous_exp.comp (continuous_const_mul (-α))).neg).comp
        ((hXc ω).comp (continuous_id.min continuous_const))
  · filter_upwards [hNe, hX0, hY.bdd, hqD] with ω h1 h2 h3 h4 t
    rw [h1, h2, AdaptedDrift.driftPath_zero, caraUtility, abs_neg, Real.abs_exp, Real.abs_exp,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 := h4 _ (min_le_right t T)
    have h6 := abs_le.1 (h3 _ (min_le_right t T))
    have h7 := abs_le.1 (h3 0 zero_le)
    have h8 : 0 ≤ α * (|x| + 2 * R + x - Y 0 ω + Y (min t T) ω) :=
      mul_nonneg hα.le (by linarith [neg_abs_le x])
    linarith

/-- **Bounded exposures are admissible**: a bounded predictable process with values in `C` is the
exposure of an admissible strategy, from every initial wealth. -/
theorem exists_isConstrainedStrategy_of_norm_le (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α) (hθ : IsStronglyPredictable ℱ θ)
    (hθΘ : ∀ t ω, ‖θ t ω‖ ≤ Θ) (hp : IsStronglyPredictable ℱ p)
    (hpC : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, p t ω ∈ C t ω) {c : ℝ}
    (hpc : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, ‖p t ω‖ ≤ c) (x : ℝ) :
    ∃ X, IsConstrainedStrategy hB T θ C α x p X := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hΘ : 0 ≤ Θ := (norm_nonneg _).trans (hθΘ 0 ω₀)
  have hY : IsBoundedItoProcess hB T (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 :=
    ⟨by simpa using HasItoDifferential.const hB hBc T 0, measurable_const, by simp, by simp⟩
  refine exists_isConstrainedStrategy_aux h0 hBc hα hθ hθΘ hY hp hpC
    (D := α / 2 * c ^ 2 + |c| * Θ) (by positivity) ?_
    (.of_le_const (sq_nonneg c) (hpc.mono fun ω h1 ↦ h1.mono fun t h2 ↦ ?_)) x
  · filter_upwards [hpc] with ω h1
    filter_upwards [h1] with t h2
    have h3 : ‖p t ω‖ * ‖θ t ω‖ ≤ |c| * Θ :=
      mul_le_mul (h2.trans (le_abs_self c)) (hθΘ t ω) (norm_nonneg _) (abs_nonneg c)
    have h4 : α / 2 * ‖p t ω‖ ^ 2 ≤ α / 2 * c ^ 2 := by gcongr
    have h5 := neg_le_of_abs_le (abs_real_inner_le_norm (p t ω) (θ t ω))
    simp only [show WithLp.toLp 2 (0 : J → ℝ) = 0 from rfl, sub_zero]
    linarith
  · simp only [show WithLp.toLp 2 (0 : J → ℝ) = 0 from rfl, sub_zero]
    gcongr

/-- **A predictable projection of `Z + θ/α` on the constraint is the exposure of an admissible
strategy.** Its distance from `Z` is at most `|Z|` plus a constant, so `∫ (p - Z) dB` has bounded
mean oscillation, and Kazamaki's theorem gives the uniform integrability. The mean of `∫ |p|² dt` is
finite. -/
theorem exists_isConstrainedStrategy_of_projection (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α) (hC : IsPredictableConstraint ℱ C r)
    (hθ : IsStronglyPredictable ℱ θ) (hθΘ : ∀ t ω, ‖θ t ω‖ ≤ Θ)
    (hY : IsScalarBSDESolution hB T (constrainedDriver α θ C) F Y Z)
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) (hp : IsStronglyPredictable ℱ p)
    (hpC : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, p t ω ∈ C t ω ∧
      dist (WithLp.toLp 2 (Z t ω) + α⁻¹ • θ t ω) (p t ω)
        = infDist (WithLp.toLp 2 (Z t ω) + α⁻¹ • θ t ω) (C t ω)) (x : ℝ) :
    ∃ X, IsConstrainedStrategy hB T θ C α x p X ∧
      ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖p t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hΘ : 0 ≤ Θ := (norm_nonneg _).trans (hθΘ 0 ω₀)
  have hr : 0 ≤ r := by
    obtain ⟨v, -, hv⟩ := hC.exists_norm_le 0 ω₀
    exact (norm_nonneg v).trans hv
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  let z (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ J := WithLp.toLp 2 (Z t ω)
  have hz2 (t : ℝ≥0) (ω : Ω) : ‖z t ω‖ ^ 2 = ∑ j, Z t ω j ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  set c : ℝ := r + 2 * (α⁻¹ * Θ) with hc
  have hc0 : 0 ≤ c := by positivity
  -- the exposure is near `Z`
  have hpz : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, ‖p t ω - z t ω‖ ≤ ‖z t ω‖ + c := by
    filter_upwards [hpC] with ω h1
    filter_upwards [h1] with t h2
    have h3 : ‖α⁻¹ • θ t ω‖ ≤ α⁻¹ * Θ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hαi]
      gcongr
      exact hθΘ t ω
    have h4 := hC.infDist_le t ω (z t ω + α⁻¹ • θ t ω)
    have h5 := norm_add_le (z t ω) (α⁻¹ • θ t ω)
    have h6 : p t ω - z t ω = α⁻¹ • θ t ω - (z t ω + α⁻¹ • θ t ω - p t ω) := by abel
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, h2.2]
    linarith
  -- bounded mean oscillation
  obtain ⟨K, hK⟩ := exists_isQuadraticDriver_constrainedDriver hα hC hθ hθΘ T
  have hbmo := hY.condIntegralLE_sq_of_quadratic hBc hK hR
  set β := Real.exp ((2 * (K * (2 + R)) + 2) * (2 * R)) * (1 + (2 * (K * (2 + R)) + 2)
    * (K * (2 + R) * T)) with hβ
  have hR0 : 0 ≤ R := by
    obtain ⟨ω, h1⟩ := hR.exists
    exact (abs_nonneg _).trans (h1 0 zero_le)
  have hβ0 : 0 ≤ β := by positivity
  obtain ⟨X, hX⟩ := exists_isConstrainedStrategy_aux (D := 0) (K := 2 * β + 2 * c ^ 2 * T) h0 hBc hα
    hθ hθΘ (hY.isBoundedItoProcess hBc hR) hp (hpC.mono fun ω h1 ↦ h1.mono fun t h2 ↦ h2.1) le_rfl
    (hpC.mono fun ω h1 ↦ h1.mono fun t h2 ↦ by
      rw [add_zero, (constrainedDriver_eq_iff hα (Y t ω) (Z t ω)).2 h2.2])
    (hbmo.of_le_mul hβ0 zero_le_two (by positivity) (hpz.mono fun ω h1 ↦ h1.mono fun t h2 ↦ by
      rw [← hz2]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg (‖z t ω‖ - c)])) x
  refine ⟨X, hX, ?_⟩
  have h1 : CondIntegralLE ℱ μ T (fun t ω ↦ ‖p t ω‖ ^ 2) (8 * β + 2 * c ^ 2 * T) := by
    refine hbmo.of_le_mul hβ0 (by positivity) (by positivity) ?_
    filter_upwards [hpz] with ω h1
    filter_upwards [h1] with t h2
    have h3 : ‖p t ω‖ ≤ 2 * ‖z t ω‖ + c := by linarith [norm_le_norm_sub_add (p t ω) (z t ω)]
    rw [← hz2]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2, sq_nonneg (2 * ‖z t ω‖ - c)]
  have h2 := h1 0 zero_le univ .univ
  rw [Measure.restrict_univ, measure_univ, mul_one] at h2
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) h2)
  refine lintegral_congr fun ω ↦ lintegral_congr fun t ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-! ### The value and the optimal strategies -/

/-- **The value of the problem and the optimal strategies.** Let `(Y, Z)` with a bounded `Y` solve
the backward equation with the driver `constrainedDriver α θ C` and the terminal value `F`. Among
all admissible strategies from the wealth `x` the largest expected utility of `X_T - F` is that of
`x - Y_0`. It is reached by a predictable exposure `p` for which `∫ |p|² dt` has a finite mean. -/
theorem isGreatest_integral_caraUtility (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α) (hC : IsPredictableConstraint ℱ C r)
    (hθ : IsStronglyPredictable ℱ θ) (hθΘ : ∀ t ω, ‖θ t ω‖ ≤ Θ)
    (hY : IsScalarBSDESolution hB T (constrainedDriver α θ C) F Y Z)
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) (x : ℝ) :
    IsGreatest {u | ∃ p X, IsConstrainedStrategy hB T θ C α x p X ∧
        ∫ ω, caraUtility α (X T ω - F ω) ∂μ = u} (∫ ω, caraUtility α (x - Y 0 ω) ∂μ) ∧
      ∃ p X, IsConstrainedStrategy hB T θ C α x p X ∧ IsStronglyPredictable ℱ p ∧
        ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖p t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ ∧
        ∫ ω, caraUtility α (X T ω - F ω) ∂μ = ∫ ω, caraUtility α (x - Y 0 ω) ∂μ := by
  obtain ⟨-, -, -, -, -, hZ, -⟩ := isScalarBSDESolution_iff.1 hY
  have hu : IsStronglyPredictable ℱ fun t ω ↦ WithLp.toLp 2 (Z t ω) + α⁻¹ • θ t ω := by
    refine StronglyMeasurable.add ?_ (hθ.const_smul α⁻¹)
    exact ((PiLp.continuous_toLp 2 _).measurable.comp
      ((@measurable_pi_iff _ _ _ ℱ.predictable _ _).2
        fun j ↦ (hZ j).predictable.measurable)).stronglyMeasurable
  obtain ⟨p, hp, hpC⟩ := hC.exists_projection hu
  obtain ⟨X, hX, hpi⟩ := exists_isConstrainedStrategy_of_projection h0 hBc hα hC hθ hθΘ hY hR hp
    (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ hpC t ω) x
  have h1 := (hX.integral_caraUtility_eq_iff h0 hBc hα hY hR).2
    (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ (hpC t ω).2)
  refine ⟨⟨⟨p, X, hX, h1⟩, ?_⟩, p, X, hX, hp, hpi, h1⟩
  rintro _ ⟨p', X', hX', rfl⟩
  exact hX'.integral_caraUtility_le h0 hBc hα hY hR

/-- **Deterministic coefficients.** If the liability is a constant `c` and the driver at `z = 0` is
a function `g` of time, `Y_t = c + ∫_t^T g ds` and `Z = 0` solve the backward equation. This is so
for a deterministic market price of risk and a deterministic constraint, with
`g = α/2 · dist²(θ/α, C) - |θ|²/(2α)`; an optimal exposure is then a projection of `θ/α` on `C`. -/
theorem isScalarBSDESolution_of_deterministic (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hα : 0 < α) (hC : IsPredictableConstraint ℱ C r) (hθ : IsStronglyPredictable ℱ θ)
    (hθΘ : ∀ t ω, ‖θ t ω‖ ≤ Θ) {g : ℝ≥0 → ℝ}
    (hg : ∀ t ≤ T, ∀ ω y, constrainedDriver α θ C t ω y 0 = g t) (c : ℝ) :
    IsScalarBSDESolution hB T (constrainedDriver α θ C) (fun _ ↦ c)
      (fun t _ ↦ c + ∫ s in Ioc t T, g s ∂timeMeasure) (fun _ _ ↦ 0) ∧
      ∃ R, ∀ t, |c + ∫ s in Ioc t T, g s ∂timeMeasure| ≤ R := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨K, hK⟩ := exists_isQuadraticDriver_constrainedDriver hα hC hθ hθΘ T
  have hgK (t : ℝ≥0) (ht : t ≤ T) : |g t| ≤ K := by
    rw [← hg t ht ω₀ 0]
    exact hK.abs_zero_le t ht ω₀
  have hgT {q : ℝ≥0 → Prop} (h : ∀ t ≤ T, q t) : ∀ᵐ t ∂timeMeasureT T, q t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ h t ht.2
  have hgi : Integrable g (timeMeasureT T) :=
    (integrable_const (K : ℝ)).mono' ((((hK.predictable 0 0).mono
      ℱ.predictable_le_prod).comp_measurable (measurable_prodMk_right
        (y := ω₀))).aestronglyMeasurable.congr (hgT fun t ht ↦ hg t ht ω₀ 0)) (hgT hgK)
  have hY (t : ℝ≥0) : ∫ s in Ioc t T, g s ∂timeMeasure
      = ∫ s in Ioc 0 T, g s ∂timeMeasure - ∫ s in Ioc 0 (min t T), g s ∂timeMeasure := by
    rcases le_total t T with ht | ht
    · rw [min_eq_left ht, ← Ioc_union_Ioc_eq_Ioc zero_le ht, setIntegral_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hgi.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)))
        (hgi.mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_left zero_le)))]
      ring
    · rw [min_eq_right ht, Ioc_eq_empty_of_le ht, setIntegral_empty, sub_self]
  have hYc : Continuous fun t ↦ c + ∫ s in Ioc t T, g s ∂timeMeasure := by
    have h1 : Continuous fun t ↦ ∫ s in Ioc 0 (min t T), g s ∂timeMeasure :=
      (AdaptedDrift.continuousOn_setIntegral_Ioc hgi).comp_continuous
        (continuous_id.min continuous_const) fun t ↦ ⟨zero_le, min_le_right _ _⟩
    exact (continuous_const.add (continuous_const.sub h1)).congr fun t ↦ congrArg _ (hY t).symm
  have hYb (t : ℝ≥0) : |c + ∫ s in Ioc t T, g s ∂timeMeasure| ≤ |c| + ∫ s, |g s| ∂timeMeasureT T :=
    (abs_add_le _ _).trans (add_le_add_right (abs_integral_le_integral_abs.trans
      (setIntegral_mono_set hgi.abs (ae_of_all _ fun s ↦ abs_nonneg _)
        (ae_of_all _ (Ioc_subset_Ioc_left zero_le)))) _)
  have hz (j : J) : PathwiseSquareIntegrable ℱ T fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : J → ℝ) j :=
    ⟨IsStronglyPredictable.const, fun _ ↦ by simp⟩
  refine ⟨isScalarBSDESolution_iff.2 ⟨fun t ↦ stronglyMeasurable_const, fun _ ↦ hYc, ?_, by simp,
    ⟨_, hK.predictable 0 0, fun ω ↦ (memLp_one_iff_integrable.2 hgi).ae_eq (hgT fun t ht ↦
      (hg t ht ω 0).symm), ae_of_all _ fun ω ↦ hgT fun t ht ↦ (hg t ht ω 0).trans
        (hg t ht ω _).symm⟩, hz, ?_⟩, _, hYb⟩
  · set D := |c| + ∫ s, |g s| ∂timeMeasureT T
    refine ne_top_of_le_ne_top (b := ∫⁻ _ : Ω, ∫⁻ _ in Ioc 0 T, ‖D‖ₑ ^ 2 ∂timeMeasure ∂μ) ?_
      (lintegral_mono fun ω ↦ lintegral_mono fun t ↦ ?_)
    · simp only [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top (timeMeasureT T) univ)
    · gcongr
      exact eNorm_le_iff_norm_le.2 ((hYb t).trans (le_abs_self D))
  · filter_upwards [ae_all_iff.2 fun j ↦ CommonIto.localItoMod_eq_zero (hB.filtered j) (hBc j)
      (hz j)] with ω h1 t ht
    simp only [h1 _ _ ht, h1 _ _ le_rfl, sub_zero, Finset.sum_const_zero]
    exact congrArg _ (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hg s hs.2 ω _).symm)

/-- **Fewer admissible exposures, a larger `Y`.** If `C ⊆ C'`, the solution for the constraint `C`
is above the solution for `C'`. -/
theorem ae_le_of_constraint_subset (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α)
    {C' : ℝ≥0 → Ω → Set (EuclideanSpace ℝ J)} {Y' : ℝ≥0 → Ω → ℝ} {Z' : ℝ≥0 → Ω → J → ℝ} {R' : ℝ}
    (hC : IsPredictableConstraint ℱ C r) (hθ : IsStronglyPredictable ℱ θ)
    (hθΘ : ∀ t ω, ‖θ t ω‖ ≤ Θ) (hCC' : ∀ t ω, C t ω ⊆ C' t ω)
    (hY : IsScalarBSDESolution hB T (constrainedDriver α θ C) F Y Z)
    (hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R)
    (hY' : IsScalarBSDESolution hB T (constrainedDriver α θ C') F Y' Z')
    (hR' : ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R') : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y' t ω ≤ Y t ω := by
  obtain ⟨K, hK⟩ := exists_isQuadraticDriver_constrainedDriver hα hC hθ hθΘ T
  refine hY'.ae_le_of_quadratic' hBc hK hY hR' hR (ae_of_all _ fun _ ↦ le_rfl)
    (ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ ?_)
  obtain ⟨v, hv, -⟩ := hC.exists_norm_le t ω
  simp only [constrainedDriver]
  gcongr
  · exact infDist_nonneg
  · exact infDist_le_infDist_of_subset (hCC' t ω) ⟨v, hv⟩

/-! ### The Brownian filtration -/

section Brownian

variable {hBm : ∀ j t, Measurable (B j t)}

omit [Fintype J] in
/-- What the Brownian motions and the null sets tell at the time `0` is constant. -/
theorem exists_ae_eq_const_of_measurable_zero [Finite J]
    (h : IsBrownianFamily B (jointNatFiltration hBm) μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) {G : Ω → ℝ}
    (hG : StronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ 0] G) {M : ℝ}
    (hGM : ∀ᵐ ω ∂μ, |G ω| ≤ M) : ∃ y, ∀ᵐ ω ∂μ, G ω = y := by
  have := Fintype.ofFinite J
  have hG2 : MemLp G 2 μ := .of_bound (hG.mono (Filtration.le _ 0)).aestronglyMeasurable M hGM
  have h1 : G =ᵐ[μ] μ[G | jointNatFiltration hBm 0] := by
    have h2 := condExp_of_stronglyMeasurable ((nullAugmentation (jointNatFiltration hBm) μ).le 0)
      hG (hG2.integrable one_le_two)
    exact (Eq.eventuallyEq h2.symm).trans
      (condExp_sup_nulls ((jointNatFiltration hBm).le 0) (hG2.integrable one_le_two))
  obtain ⟨φ, hφ, -⟩ := existsUnique_sum_itoIntegral_representation h hBc 0 (hG2.toLp G)
    ((stronglyMeasurable_condExp.aestronglyMeasurable.congr h1.symm).congr hG2.coeFn_toLp.symm)
  have h2 (j : J) : φ j = 0 := by
    have h3 : trimMeasureT (μ := μ) 0 (jointNatFiltration hBm) = 0 := by
      simp only [trimMeasureT, timeMeasureT, Ioc_self, Measure.restrict_empty, Measure.zero_prod,
        zero_trim]
    refine Lp.ext ?_
    change _ ∈ ae _
    rw [ae_eq_bot.2 h3]
    exact mem_bot
  refine ⟨∫ ω, hG2.toLp G ω ∂μ, ?_⟩
  filter_upwards [hφ, hG2.coeFn_toLp] with ω h3 h4
  rw [← h4, h3]
  simp [h2]

end Brownian

/-! ### Stocks -/

section Market

variable {ι : Type*} [Fintype ι]

/-- **The exposure to the noise** of the amounts `a` in stocks with the volatility matrix `S`: the
vector `aS`, with the entries `∑ᵢ aᵢ Sᵢⱼ`. -/
def noiseExposure (S : Matrix ι J ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ J :=
  { toFun := fun a ↦ WithLp.toLp 2 (a.ofLp ᵥ* S)
    map_add' := fun a c ↦ by simp [Matrix.add_vecMul]
    map_smul' := fun c a ↦ by simp [Matrix.smul_vecMul] }

omit [Fintype J] in
theorem noiseExposure_apply (S : Matrix ι J ℝ) (a : EuclideanSpace ℝ ι) (j : J) :
    noiseExposure S a j = ∑ i, a i * S i j := by
  simp [noiseExposure, Matrix.vecMul, dotProduct]

private lemma inner_exposure (S : Matrix ι J ℝ) (a c : EuclideanSpace ℝ ι) :
    ⟪noiseExposure S a, noiseExposure S c⟫ = ⟪a, WithLp.toLp 2 ((S * Sᵀ) *ᵥ c.ofLp)⟫ := by
  have h1 (a : EuclideanSpace ℝ ι) : (noiseExposure S a).ofLp = a.ofLp ᵥ* S := rfl
  simp only [EuclideanSpace.inner_eq_star_dotProduct, h1, star_trivial]
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose S c.ofLp,
    Matrix.mulVec_mulVec, dotProduct_comm]

variable [DecidableEq ι]

/-- **The market price of risk** `Sᵀ (S Sᵀ)⁻¹ b` of stocks with the drift `b` and the volatility
matrix `S`: the exposure `θ` of least norm with `S θ = b`, if `S Sᵀ` is invertible; otherwise the
Lean value is `0`. -/
def riskPrice (b : EuclideanSpace ℝ ι) (S : Matrix ι J ℝ) : EuclideanSpace ℝ J :=
  noiseExposure S (WithLp.toLp 2 ((S * Sᵀ)⁻¹ *ᵥ b.ofLp))

/-- The amounts `(S Sᵀ)⁻¹ S p` with the exposure `p`, if there are any. -/
private def amounts (S : Matrix ι J ℝ) (p : EuclideanSpace ℝ J) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((S * Sᵀ)⁻¹ *ᵥ (S *ᵥ p.ofLp))

section Algebra

variable {S : Matrix ι J ℝ} {ε : ℝ}

private lemma isUnit_det (hε : 0 < ε) (h : ∀ a, ε * ‖a‖ ≤ ‖noiseExposure S a‖) :
    IsUnit (S * Sᵀ).det := by
  rw [isUnit_iff_ne_zero]
  intro h1
  obtain ⟨v, hv, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  have h3 : ‖noiseExposure S (WithLp.toLp 2 v)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_exposure, h2]
    simp
  have h4 := h (WithLp.toLp 2 v)
  rw [pow_eq_zero_iff two_ne_zero] at h3
  have h5 : ‖WithLp.toLp 2 v‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (h4.trans_eq h3) hε) (norm_nonneg _)
  exact hv (by simpa using h5)

/-- The market price of risk pays the drift: `aS · θ = a · b`. -/
theorem inner_exposure_riskPrice (h : IsUnit (S * Sᵀ).det) (a b : EuclideanSpace ℝ ι) :
    ⟪noiseExposure S a, riskPrice b S⟫ = ⟪a, b⟫ := by
  rw [riskPrice, inner_exposure, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h,
    Matrix.one_mulVec]

private lemma amounts_exposure (h : IsUnit (S * Sᵀ).det) (a : EuclideanSpace ℝ ι) :
    amounts S (noiseExposure S a) = a := by
  have h1 : (noiseExposure S a).ofLp = Sᵀ *ᵥ a.ofLp := (Matrix.mulVec_transpose S a.ofLp).symm
  rw [amounts, h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]

private lemma norm_riskPrice_le (hε : 0 < ε) (h : ∀ a, ε * ‖a‖ ≤ ‖noiseExposure S a‖)
    (b : EuclideanSpace ℝ ι) : ‖riskPrice b S‖ ≤ ‖b‖ / ε := by
  set c : EuclideanSpace ℝ ι := WithLp.toLp 2 ((S * Sᵀ)⁻¹ *ᵥ b.ofLp)
  have h1 : ‖riskPrice b S‖ * ‖riskPrice b S‖ ≤ ‖c‖ * ‖b‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    exact (inner_exposure_riskPrice (isUnit_det hε h) c b).trans_le (real_inner_le_norm _ _)
  have h2 : ε * ‖c‖ ≤ ‖riskPrice b S‖ := h c
  rw [le_div_iff₀ hε]
  rcases (norm_nonneg (riskPrice b S)).eq_or_lt with h3 | h3
  · rw [← h3, zero_mul]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h3
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg b)]

end Algebra

section Measurability

variable {E : Type*} {m : MeasurableSpace E} {S : E → Matrix ι J ℝ}

omit [Fintype J] in
private lemma measurable_exposure [Finite J] {κ : Type*} [Fintype κ] {S : E → Matrix κ J ℝ}
    (hS : ∀ i j, Measurable fun z ↦ S z i j) {a : E → EuclideanSpace ℝ κ} (ha : Measurable a) :
    Measurable fun z ↦ noiseExposure (S z) (a z) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j ↦ ?_)
  exact Finset.measurable_fun_sum _ fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp ha).mul (hS i j)

/-- **The entries of the inverse matrix are measurable** if the entries of the matrix are. Where the
matrix is not invertible, the inverse is `0`. -/
theorem measurable_matrix_inv_apply {R : E → Matrix ι ι ℝ} (hR : ∀ i k, Measurable fun z ↦ R z i k)
    (i k : ι) : Measurable fun z ↦ (R z)⁻¹ i k := by
  have h1 : Measurable fun z ↦ (fun i k ↦ R z i k : ι → ι → ℝ) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun k ↦ hR i k
  have h2 : Continuous fun s : ι → ι → ℝ ↦ (Matrix.of s : Matrix ι ι ℝ) := continuous_id
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (h2.matrix_det.measurable.comp h1).inv.mul
    ((h2.matrix_adjugate.matrix_elem i k).measurable.comp h1)

private lemma measurable_riskPrice (hS : ∀ i j, Measurable fun z ↦ S z i j)
    {b : E → EuclideanSpace ℝ ι} (hb : Measurable b) : Measurable fun z ↦ riskPrice (b z) (S z) :=
  measurable_exposure hS ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i ↦
    Finset.measurable_fun_sum _ fun k _ ↦ (measurable_matrix_inv_apply (fun i k ↦
      Finset.measurable_fun_sum _ fun j _ ↦ (hS i j).mul (hS k j)) i k).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hb)))

private lemma measurable_amounts (hS : ∀ i j, Measurable fun z ↦ S z i j)
    {p : E → EuclideanSpace ℝ J} (hp : Measurable p) : Measurable fun z ↦ amounts (S z) (p z) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i ↦
    Finset.measurable_fun_sum _ fun k _ ↦ (measurable_matrix_inv_apply (fun i k ↦
      Finset.measurable_fun_sum _ fun j _ ↦ (hS i j).mul (hS k j)) i k).mul
        (Finset.measurable_fun_sum _ fun j _ ↦
          (hS k j).mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hp)))

end Measurability

/-- **Stocks with bounded predictable coefficients and a uniformly elliptic volatility**: the drift
`b` and the volatility matrix `S` are predictable and bounded by `L`, and `|aS| ≥ ε |a|` for all
amounts `a`, which says `S Sᵀ ≥ ε²`. The matrix is that of `dSⁱ/Sⁱ = bⁱ dt + ∑ⱼ Sᵢⱼ dBʲ`, and there
can be more sources of noise than stocks. -/
structure IsEllipticMarket (ℱ : Filtration ℝ≥0 mΩ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (S : ℝ≥0 → Ω → Matrix ι J ℝ) (ε L : ℝ) : Prop where
  /-- The drift is predictable. -/
  drift : IsStronglyPredictable ℱ b
  /-- The volatility is predictable. -/
  volatility : ∀ i j, IsStronglyPredictable ℱ fun t ω ↦ S t ω i j
  /-- The drift is bounded. -/
  norm_drift_le : ∀ t ω, ‖b t ω‖ ≤ L
  /-- The volatility is bounded. -/
  norm_exposure_le : ∀ t ω a, ‖noiseExposure (S t ω) a‖ ≤ L * ‖a‖
  /-- The ellipticity constant is positive. -/
  pos : 0 < ε
  /-- The volatility is elliptic. -/
  le_norm_exposure : ∀ t ω a, ε * ‖a‖ ≤ ‖noiseExposure (S t ω) a‖

/-- **An admissible investment with amounts in `A`**: the amounts `π` held in the stocks lie in `A`,
the wealth `X` satisfies `dX = π · b dt + πS dB` and starts at `x`, and the utility of the wealth,
taken at all stopping times up to `T`, is uniformly integrable. As in `IsConstrainedStrategy`, the
wealth equation says that the exposure `πS` has a predictable version that is square integrable
along the paths, and no finite mean of `∫ |πS|² dt` is asked for. -/
structure IsConstrainedInvestment (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0)
    (b : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (S : ℝ≥0 → Ω → Matrix ι J ℝ) (A : Set (EuclideanSpace ℝ ι))
    (α x : ℝ) (π : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The amounts satisfy the constraint. -/
  mem : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, π t ω ∈ A
  /-- The wealth equation. -/
  wealth : HasItoDifferential hB T X (fun t ω ↦ ⟪π t ω, b t ω⟫)
    fun j t ω ↦ noiseExposure (S t ω) (π t ω) j
  /-- The initial wealth. -/
  initial : ∀ᵐ ω ∂μ, X 0 ω = x
  /-- The utility of the wealth is of class D up to `T`. -/
  classD : ClassD (fun t ω ↦ caraUtility α (X (min t T) ω)) ℱ μ

namespace IsEllipticMarket

variable {b : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {S : ℝ≥0 → Ω → Matrix ι J ℝ}
  {A : Set (EuclideanSpace ℝ ι)} {ε L : ℝ}

/-- The market price of risk is predictable. -/
theorem isStronglyPredictable_riskPrice (hM : IsEllipticMarket ℱ b S ε L) :
    IsStronglyPredictable ℱ fun t ω ↦ riskPrice (b t ω) (S t ω) :=
  (measurable_riskPrice (m := ℱ.predictable) (S := fun z ↦ S z.1 z.2)
    (fun i j ↦ (hM.volatility i j).measurable) hM.drift.measurable).stronglyMeasurable

/-- The market price of risk is bounded. -/
theorem norm_riskPrice_le (hM : IsEllipticMarket ℱ b S ε L) (t : ℝ≥0) (ω : Ω) :
    ‖riskPrice (b t ω) (S t ω)‖ ≤ L / ε :=
  (MathFinLib.norm_riskPrice_le hM.pos (hM.le_norm_exposure t ω) _).trans
    (div_le_div_of_nonneg_right (hM.norm_drift_le t ω) hM.pos.le)

omit [DecidableEq ι] in
/-- The exposures of the amounts in a nonempty closed set are a predictable constraint. -/
theorem isPredictableConstraint (hM : IsEllipticMarket ℱ b S ε L) (hA : IsClosed A)
    {a₀ : EuclideanSpace ℝ ι} (ha₀ : a₀ ∈ A) :
    IsPredictableConstraint ℱ (fun t ω ↦ noiseExposure (S t ω) '' A) (L * ‖a₀‖) := by
  refine ⟨?_, fun t ω ↦ ⟨_, mem_image_of_mem _ ha₀, hM.norm_exposure_le t ω a₀⟩⟩
  have : Nonempty A := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq A
  refine ⟨fun n t ω ↦ noiseExposure (S t ω) (d n), fun n ↦ (measurable_exposure (m := ℱ.predictable)
    (S := fun z ↦ S z.1 z.2) (fun i j ↦ (hM.volatility i j).measurable)
    measurable_const).stronglyMeasurable, fun t ω ↦ ?_⟩
  have h1 : closure (range fun n ↦ (d n : EuclideanSpace ℝ ι)) = A := by
    refine subset_antisymm (closure_minimal (by rintro _ ⟨n, rfl⟩; exact (d n).2) hA) ?_
    have h2 := Subtype.dense_iff.1 hd
    rwa [← range_comp] at h2
  have h3 : LinearMap.ker (noiseExposure (S t ω)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun a ha ↦ ?_
    have h4 := hM.le_norm_exposure t ω a
    rw [ha, norm_zero] at h4
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h4 hM.pos) (norm_nonneg _))
  have h4 := (LinearMap.isClosedEmbedding_of_injective h3).closure_image_eq
    (range fun n ↦ (d n : EuclideanSpace ℝ ι))
  rw [h1, ← range_comp] at h4
  exact h4.symm

/-- The exposure of an admissible investment is an admissible strategy. -/
theorem isConstrainedStrategy (hM : IsEllipticMarket ℱ b S ε L)
    {π : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (h : IsConstrainedInvestment hB T b S A α x π X) :
    IsConstrainedStrategy hB T (fun t ω ↦ riskPrice (b t ω) (S t ω))
      (fun t ω ↦ noiseExposure (S t ω) '' A) α x (fun t ω ↦ noiseExposure (S t ω) (π t ω)) X where
  mem := h.mem.mono fun ω h1 ↦ h1.mono fun t h2 ↦ mem_image_of_mem _ h2
  wealth := by
    simp only [fun t ω ↦ inner_exposure_riskPrice
      (isUnit_det hM.pos (hM.le_norm_exposure t ω)) (π t ω) (b t ω)]
    exact h.wealth
  initial := h.initial
  classD := h.classD

/-- Every admissible strategy with values in the exposures of `A` comes from an investment, and from
a predictable one if the exposure is predictable. -/
theorem exists_isConstrainedInvestment (hM : IsEllipticMarket ℱ b S ε L)
    (h : IsConstrainedStrategy hB T (fun t ω ↦ riskPrice (b t ω) (S t ω))
      (fun t ω ↦ noiseExposure (S t ω) '' A) α x p X) :
    ∃ π, IsConstrainedInvestment hB T b S A α x π X ∧
      (IsStronglyPredictable ℱ p → IsStronglyPredictable ℱ π) ∧
      ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, noiseExposure (S t ω) (π t ω) = p t ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, amounts (S t ω) (p t ω) ∈ A ∧
      noiseExposure (S t ω) (amounts (S t ω) (p t ω)) = p t ω := by
    filter_upwards [h.mem] with ω h2
    filter_upwards [h2] with t h3
    obtain ⟨a, ha, h4⟩ := h3
    rw [← h4, amounts_exposure (isUnit_det hM.pos (hM.le_norm_exposure t ω))]
    exact ⟨ha, rfl⟩
  refine ⟨fun t ω ↦ amounts (S t ω) (p t ω), ⟨h1.mono fun ω h2 ↦ h2.mono fun t h3 ↦ h3.1,
    h.wealth.congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_ fun j ↦ ?_, h.initial, h.classD⟩, fun hp ↦
    (measurable_amounts (m := ℱ.predictable) (S := fun z ↦ S z.1 z.2)
      (fun i j ↦ (hM.volatility i j).measurable) hp.measurable).stronglyMeasurable,
    h1.mono fun ω h2 ↦ h2.mono fun t h3 ↦ h3.2⟩
  · filter_upwards [h1] with ω h2
    filter_upwards [h2] with t h3
    rw [← inner_exposure_riskPrice (isUnit_det hM.pos (hM.le_norm_exposure t ω)), h3.2]
  · filter_upwards [h1] with ω h2
    filter_upwards [h2] with t h3
    rw [h3.2]

omit [DecidableEq ι] in
/-- **Bounded amounts are admissible**: bounded predictable amounts in `A` are an admissible
investment, from every initial wealth. In particular constant amounts are. -/
theorem exists_isConstrainedInvestment_of_norm_le (hM : IsEllipticMarket ℱ b S ε L)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hα : 0 < α)
    {π : ℝ≥0 → Ω → EuclideanSpace ℝ ι} (hπ : IsStronglyPredictable ℱ π)
    (hπA : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, π t ω ∈ A) {c : ℝ}
    (hπc : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, ‖π t ω‖ ≤ c) (x : ℝ) :
    ∃ X, IsConstrainedInvestment hB T b S A α x π X := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hL : 0 ≤ L := (norm_nonneg _).trans (hM.norm_drift_le 0 ω₀)
  have hp : IsStronglyPredictable ℱ fun t ω ↦ noiseExposure (S t ω) (π t ω) :=
    (measurable_exposure (m := ℱ.predictable) (S := fun z ↦ S z.1 z.2)
      (fun i j ↦ (hM.volatility i j).measurable) hπ.measurable).stronglyMeasurable
  obtain ⟨X, hX⟩ := exists_isConstrainedStrategy_of_norm_le (hB := hB) (T := T)
    (C := fun t ω ↦ noiseExposure (S t ω) '' A) h0 hBc hα hM.isStronglyPredictable_riskPrice
    hM.norm_riskPrice_le hp (hπA.mono fun ω h1 ↦ h1.mono fun t h2 ↦ mem_image_of_mem _ h2)
    (c := L * c) (hπc.mono fun ω h1 ↦ h1.mono fun t h2 ↦
      (hM.norm_exposure_le t ω _).trans (by gcongr)) x
  refine ⟨X, hπA, hX.wealth.congr (ae_of_all _ fun _ _ _ ↦ rfl) ?_
    fun j ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦ rfl, hX.initial, hX.classD⟩
  exact ae_of_all _ fun ω ↦ ae_of_all _ fun t ↦
    inner_exposure_riskPrice (isUnit_det hM.pos (hM.le_norm_exposure t ω)) _ _

/-- The optimal investment from the optimal strategy. -/
private lemma isGreatest_of_strategy (hM : IsEllipticMarket ℱ b S ε L) {F : Ω → ℝ} {v : ℝ}
    (h : IsGreatest {u | ∃ p X, IsConstrainedStrategy hB T (fun t ω ↦ riskPrice (b t ω) (S t ω))
        (fun t ω ↦ noiseExposure (S t ω) '' A) α x p X ∧
          ∫ ω, caraUtility α (X T ω - F ω) ∂μ = u} v ∧
      ∃ p X, IsConstrainedStrategy hB T (fun t ω ↦ riskPrice (b t ω) (S t ω))
        (fun t ω ↦ noiseExposure (S t ω) '' A) α x p X ∧ IsStronglyPredictable ℱ p ∧
          ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖p t ω‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ ∧
          ∫ ω, caraUtility α (X T ω - F ω) ∂μ = v) :
    IsGreatest {u | ∃ π X, IsConstrainedInvestment hB T b S A α x π X ∧
        ∫ ω, caraUtility α (X T ω - F ω) ∂μ = u} v ∧
      ∃ π X, IsConstrainedInvestment hB T b S A α x π X ∧ IsStronglyPredictable ℱ π ∧
        ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖noiseExposure (S t ω) (π t ω)‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ ∧
        ∫ ω, caraUtility α (X T ω - F ω) ∂μ = v := by
  obtain ⟨h1, p, X, hX, hp, hpi, h2⟩ := h
  obtain ⟨π, hπ, hπp, hπe⟩ := hM.exists_isConstrainedInvestment hX
  refine ⟨⟨⟨π, X, hπ, h2⟩, ?_⟩, π, X, hπ, hπp hp, ne_of_eq_of_ne (lintegral_congr_ae ?_) hpi, h2⟩
  · rintro _ ⟨π', X', hX', rfl⟩
    exact h1.2 ⟨_, X', hM.isConstrainedStrategy hX', rfl⟩
  · filter_upwards [hπe] with ω h3
    exact lintegral_congr_ae (h3.mono fun t h4 ↦ by simp only [h4])

omit [DecidableEq ι] in
/-- **Merton's problem with trading constraints.** Without a liability, let the largest value `g t`
of `a · b_t - α/2 |a S_t|²` over the amounts `a ∈ A` depend only on the time `t ≤ T`, as it does for
deterministic coefficients. Then the largest expected utility of `X_T` is that of the certain wealth
`x + ∫_0^T g ds`, and an admissible investment reaches it if and only if its amounts have the
largest value at almost all times. A predictable investment with a finite mean of `∫ |πS|² dt`
reaches it. The filtration only has to contain the null sets. Merton's problem for the utilities of
constant relative risk aversion is `MertonPortfolio.isGreatest_integral_utility`; there the
fractions of the wealth are chosen, not the amounts, and neither theorem contains the other. -/
theorem isGreatest_integral_caraUtility_of_deterministic (hM : IsEllipticMarket ℱ b S ε L)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hA : IsClosed A)
    (hα : 0 < α) {g : ℝ≥0 → ℝ} (hg : ∀ t ≤ T, ∀ ω, IsGreatest
      ((fun a ↦ ⟪a, b t ω⟫ - α / 2 * ‖noiseExposure (S t ω) a‖ ^ 2) '' A) (g t)) (x : ℝ) :
    IsGreatest {u | ∃ π X, IsConstrainedInvestment hB T b S A α x π X ∧
        ∫ ω, caraUtility α (X T ω) ∂μ = u}
      (caraUtility α (x + ∫ t in Ioc 0 T, g t ∂timeMeasure)) ∧
    (∃ π X, IsConstrainedInvestment hB T b S A α x π X ∧ IsStronglyPredictable ℱ π ∧
      ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖noiseExposure (S t ω) (π t ω)‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ ∧
      ∫ ω, caraUtility α (X T ω) ∂μ = caraUtility α (x + ∫ t in Ioc 0 T, g t ∂timeMeasure)) ∧
    ∀ π X, IsConstrainedInvestment hB T b S A α x π X →
      (∫ ω, caraUtility α (X T ω) ∂μ = caraUtility α (x + ∫ t in Ioc 0 T, g t ∂timeMeasure) ↔
        ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
          ⟪π t ω, b t ω⟫ - α / 2 * ‖noiseExposure (S t ω) (π t ω)‖ ^ 2 = g t) := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a₀, ha₀, -⟩ := (hg 0 zero_le ω₀).1
  have hC := hM.isPredictableConstraint hA ha₀
  have hθ := hM.isStronglyPredictable_riskPrice
  have hθL := hM.norm_riskPrice_le
  have hi (t : ℝ≥0) (ω : Ω) (a : EuclideanSpace ℝ ι) :
      α / 2 * ‖noiseExposure (S t ω) a - WithLp.toLp 2 (0 : J → ℝ)‖ ^ 2
        - ⟪noiseExposure (S t ω) a, riskPrice (b t ω) (S t ω)⟫
      = -(⟪a, b t ω⟫ - α / 2 * ‖noiseExposure (S t ω) a‖ ^ 2) := by
    rw [inner_exposure_riskPrice (isUnit_det hM.pos (hM.le_norm_exposure t ω)), WithLp.toLp_zero,
      sub_zero]
    ring
  have hd (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) (y : ℝ) :
      constrainedDriver α (fun t ω ↦ riskPrice (b t ω) (S t ω))
        (fun t ω ↦ noiseExposure (S t ω) '' A) t ω y 0 = -g t := by
    refine (isLeast_constrainedDriver hα (hC.isClosed t ω) ⟨_, mem_image_of_mem _ ha₀⟩ y 0).unique
      ?_
    simp only [image_image, hi]
    obtain ⟨⟨a, ha, h1⟩, h2⟩ := hg t ht ω
    refine ⟨⟨a, ha, congrArg _ h1⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact neg_le_neg (h2 (mem_image_of_mem _ hc))
  obtain ⟨hY, R, hR⟩ := isScalarBSDESolution_of_deterministic (hB := hB) (T := T) hBc hα hC hθ hθL
    hd 0
  replace hR : ∀ᵐ ω ∂μ, ∀ t ≤ T, |0 + ∫ s in Ioc t T, -g s ∂timeMeasure| ≤ R :=
    ae_of_all _ fun _ t _ ↦ hR t
  have hv : ∫ _, caraUtility α (x - (0 + ∫ s in Ioc 0 T, -g s ∂timeMeasure)) ∂μ
      = caraUtility α (x + ∫ t in Ioc 0 T, g t ∂timeMeasure) := by
    simp [integral_neg]
  have h1 := hM.isGreatest_of_strategy (isGreatest_integral_caraUtility h0 hBc hα hC hθ hθL hY hR x)
  simp only [sub_zero, hv] at h1
  refine ⟨h1.1, h1.2, fun π X hX ↦ ?_⟩
  have h2 := (hM.isConstrainedStrategy hX).integral_caraUtility_eq_iff h0 hBc hα hY hR
  simp only [sub_zero, hv] at h2
  rw [h2]
  refine eventually_congr (ae_of_all _ fun ω ↦ eventually_congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_))
  refine (constrainedDriver_eq_iff (θ := fun t ω ↦ riskPrice (b t ω) (S t ω))
    (C := fun t ω ↦ noiseExposure (S t ω) '' A) hα 0 0).symm.trans ?_
  rw [hd t ht.2, hi, neg_inj, eq_comm]

/-- **Exponential utility with trading constraints** (Hu, Imkeller, Müller). On the filtration of
finitely many Brownian motions and the null sets let the stocks have bounded predictable
coefficients and a uniformly elliptic volatility, let the amounts lie in a nonempty closed set `A`,
convex or not, and let the liability `F` be bounded and known at `T`. Let `θ` be the market price of
risk and `C_t` the set of exposures of the amounts in `A`. Then the backward equation
`Y_T = F`, `dY = -(α/2 · dist²(Z + θ/α, C) - Z · θ - |θ|²/(2α)) dt + Z dB` has exactly one solution
with a bounded `Y` and a square-integrable `Z`, and `Y_0` is a number `y`. From every initial wealth
`x` the largest expected utility of `X_T - F` is the utility of `x - y`. It is reached by a
predictable investment with a finite mean of `∫ |πS|² dt`, and an admissible investment reaches it
if and only if its exposure is a projection of `Z + θ/α` on `C` at almost all times. -/
theorem exists_isGreatest_integral_caraUtility {hBm : ∀ j t, Measurable (B j t)}
    (h : IsBrownianFamily B (jointNatFiltration hBm) μ) (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hM : IsEllipticMarket (nullAugmentation (jointNatFiltration hBm) μ) b S ε L)
    (hA : IsClosed A) (hA0 : A.Nonempty) (hα : 0 < α)
    (hF : AEStronglyMeasurable[nullAugmentation (jointNatFiltration hBm) μ T] F μ) {M : ℝ}
    (hFM : ∀ᵐ ω ∂μ, |F ω| ≤ M) :
    ∃ Y Z, ∃ y : ℝ, IsScalarBSDESolution h.nullAugmentation T
        (constrainedDriver α (fun t ω ↦ riskPrice (b t ω) (S t ω))
          fun t ω ↦ noiseExposure (S t ω) '' A) F Y Z ∧
      (∃ R, ∀ᵐ ω ∂μ, ∀ t ≤ T, |Y t ω| ≤ R) ∧
      (∀ Y' Z' (R : ℝ), IsScalarBSDESolution h.nullAugmentation T
          (constrainedDriver α (fun t ω ↦ riskPrice (b t ω) (S t ω))
            fun t ω ↦ noiseExposure (S t ω) '' A) F Y' Z' →
        (∀ᵐ ω ∂μ, ∀ t ≤ T, |Y' t ω| ≤ R) → (∀ᵐ ω ∂μ, ∀ t ≤ T, Y' t ω = Y t ω) ∧
          ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T, Z' t ω = Z t ω) ∧
      (∀ᵐ ω ∂μ, Y 0 ω = y) ∧
      ∀ x, IsGreatest {u | ∃ π X, IsConstrainedInvestment h.nullAugmentation T b S A α x π X ∧
          ∫ ω, caraUtility α (X T ω - F ω) ∂μ = u} (caraUtility α (x - y)) ∧
        (∃ π X, IsConstrainedInvestment h.nullAugmentation T b S A α x π X ∧
          IsStronglyPredictable (nullAugmentation (jointNatFiltration hBm) μ) π ∧
          ∫⁻ ω, ∫⁻ t in Ioc 0 T, ‖noiseExposure (S t ω) (π t ω)‖ₑ ^ 2 ∂timeMeasure ∂μ ≠ ∞ ∧
          ∫ ω, caraUtility α (X T ω - F ω) ∂μ = caraUtility α (x - y)) ∧
        ∀ π X, IsConstrainedInvestment h.nullAugmentation T b S A α x π X →
          (∫ ω, caraUtility α (X T ω - F ω) ∂μ = caraUtility α (x - y) ↔
            ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasureT T,
              dist (WithLp.toLp 2 (Z t ω) + α⁻¹ • riskPrice (b t ω) (S t ω))
                  (noiseExposure (S t ω) (π t ω))
                = infDist (WithLp.toLp 2 (Z t ω) + α⁻¹ • riskPrice (b t ω) (S t ω))
                  (noiseExposure (S t ω) '' A)) := by
  obtain ⟨a₀, ha₀⟩ := hA0
  have hC := hM.isPredictableConstraint hA ha₀
  have hθ := hM.isStronglyPredictable_riskPrice
  have hθL := hM.norm_riskPrice_le
  have h0 : nullsAlg mΩ μ ≤ nullAugmentation (jointNatFiltration hBm) μ 0 := le_sup_right
  obtain ⟨K, hK⟩ := exists_isQuadraticDriver_constrainedDriver hα hC hθ hθL T
  obtain ⟨Y, Z, hY, hR, hun⟩ :=
    hK.exists_unique_isScalarBSDESolution_jointNatFiltration h hBc hF hFM
  obtain ⟨y, hy⟩ := exists_ae_eq_const_of_measurable_zero h hBc
    ((isScalarBSDESolution_iff.1 hY).1 0) (hR.mono fun ω h1 ↦ h1 0 zero_le)
  have hv (x : ℝ) : ∫ ω, caraUtility α (x - Y 0 ω) ∂μ = caraUtility α (x - y) := by
    refine (integral_congr_ae (g := fun _ ↦ caraUtility α (x - y)) ?_).trans (by simp)
    exact hy.mono fun ω h1 ↦ by simp only [h1]
  refine ⟨Y, Z, y, hY, ⟨_, hR⟩, hun, hy, fun x ↦ ?_⟩
  have h1 := hM.isGreatest_of_strategy (isGreatest_integral_caraUtility h0 hBc hα hC hθ hθL hY hR x)
  rw [hv] at h1
  refine ⟨h1.1, h1.2, fun π X hX ↦ ?_⟩
  rw [← hv x]
  exact (hM.isConstrainedStrategy hX).integral_caraUtility_eq_iff h0 hBc hα hY hR

end IsEllipticMarket

end Market

end MathFinLib
