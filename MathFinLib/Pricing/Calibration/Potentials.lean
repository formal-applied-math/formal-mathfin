/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.Calibration.CalibratedLaws
import MathFinLib.Probability.Analysis.MarginalIntegrals
import MathFinLib.Probability.Analysis.PrescribedMean
import MathFinLib.Probability.Analysis.SeparatedLimits
import MathFinLib.Probability.Laws.Entropy.MomentConstraints
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Schrödinger potentials of the calibrated law of least entropy

Let `Q` be the calibrated law of least entropy relative to a reference law `R` with the null sets of
a product measure. This file says when `Q` has Schrödinger potentials, that is, when `log dQ/dR` is
the payoff `f(X) + g(V) + h(Y) + p(X, V) (T(Y) - S(X, V))` of a semistatic portfolio, and when this
portfolio has integrable parts.

*Existence.* `Q` has measurable potentials exactly if some calibrated law of finite entropy charges
every event that `μ ⊗ θ ⊗ ν` charges. The content is the step from such a law to potentials; the
converse is immediate. The theorem does not say when such a law exists. The hypothesis corresponds
to Assumption 2.1 of Nutz and Wiesel for two marginals. By Csiszár's inequality `Q` then charges all
these events too. Finitely many constraints give payoffs of bounded strategies that converge to
`log dQ/dR`, and sums of this form are closed under almost everywhere convergence. The theorem says
nothing about integrability.

*Integrability.* Suppose in addition that `μ ⊗ θ ⊗ ν` has finite entropy relative to `R`, and that
`S(X, V)` stays away from the boundary of the body in each of its two variables (`IsInteriorX`,
`IsInteriorV`). Then `f(X)`, `g(V)` and `h(Y)` are integrable, the gain of the dynamic position has
conditional mean zero, and the portfolio solves the dual problem. That the components of the
position are integrable one by one is not claimed. For SPX and VIX, Liu (2026) has theorems about
them: Theorem 3.1, and Theorem 6.1 if the VIX may approach zero.

*A test on the marginals.* A calibrating weight (`IsCalibratingWeight`) is a condition on `μ`, `θ`
and `ν`, and it gives all that these two results ask for: a calibrated law of finite entropy that
charges what `μ ⊗ θ ⊗ ν` charges, and an `S(X, V)` that stays in one compact subset of the body. For
the second point, `S(X, V)` can be moved a little further away from the mean `m` of `T(Y)` without
making the density `1 + ψ(Y) (S(X, V) - m)` negative. The moved point is a weighted mean of `T(Y)`
too, so it is in the body, and `S(X, V)` is a proper convex combination of it and of `m`. For SPX
and VIX with compact smiles this is the test of Liu (2026, Theorem 1.1), whose
preprint is the first public written account.

*Proof of the integrability.* Let `f n`, `g n`, `h n`, `p n` be the approximating potentials. The
sum of their three prices is not negative, and the positive part of the whole payoff has bounded
mean under the product law. Outside a small set everything that converges is bounded uniformly in
`n`. So `h n` is at most the positive part of the payoff plus an integrable function, for `(x, v)`
in a set of positive measure, and the average over this set bounds the mean of the positive part of
`h n`. For `f n` one integrates the payoff against a law of `Y` that has a bounded density, does not
charge the set where `h n` is large, and gives `T(Y)` the mean `S(x, v)`. The dynamic gain drops
out. The same works for `g n`. As the sum of the prices is not negative, bounds for the positive
parts are bounds in `L¹`, and Fatou's lemma gives the claim.

*The opposite.* If a law with potentials moves from a set of values of `(X, V)` to disjoint sets of
values of `Y` much more rarely than the product law does, then `h` is not integrable.

## Main results

* `CalibrationProblem.existsUnique_isMinEntropy`: the calibrated law of least entropy.
* `CalibrationProblem.potentials_tfae`: when potentials exist.
* `CalibrationProblem.IsPotential.unique`: they are unique up to constants and affine functions of
  `T(Y)`.
* `CalibrationProblem.integrable_potentials`: integrable potentials that solve the dual problem.
* `CalibrationProblem.IsCalibratingWeight.integrable_potentials`: the same, with existence and
  uniqueness of `Q`, from a calibrating weight.
* `CalibrationProblem.IsInteriorX.nondegenerate`,
  `CalibrationProblem.isInteriorX_and_isInteriorV_of_ae`,
  `CalibrationProblem.IsCalibratingWeight.exists_isCompact_subset_body`: `S(X, V)` and the body.
* `CalibrationProblem.ae_S_mem_body`: if a calibrated law is equivalent to the product of the
  marginals, `S(X, V)` is in the body almost surely.
* `CalibrationProblem.le_toReal_klDiv_of_mem_dualValues`: weak duality.
* `CalibrationProblem.IsPotential.not_integrable_of_rare`: rare moves make `h` non-integrable.

## References

The question and the case of a martingale with two prescribed marginals are in [Nutz and
Wiesel][NutzWiesel2024]. The least-entropy law is an I-projection in the sense of
[Csiszár][Csiszar1975]. For a martingale in several dimensions whose first marginal has compact
support, [Chen, Xu and Zhang][ChenXuZhang2026] (Proposition 3.6) solve the dual problem if some
martingale coupling has a density that is bounded and bounded away from zero. [Carlier, Malamut and
Sylvestre][CarlierMalamutSylvestre2026] do it for general moment constraints and compact supports.
For the calibration to SPX and VIX the first public written account is a preprint of
[Liu][Liu2026SpxVix].

## Tags

Schrödinger potentials, entropy projection, integrability, semistatic hedging, duality,
Fatou's lemma, MSC 94A17, MSC 91G20, JEL G13
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal

namespace MathFinLib

namespace CalibrationProblem

variable {𝒳 𝒱 𝒴 E : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒱] [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-! ### The price of the log-density, and weak duality -/

section Dual

variable {C : CalibrationProblem 𝒳 𝒱 𝒴 E} {Q Q' R : Measure ((𝒳 × 𝒱) × 𝒴)} {f : 𝒳 → ℝ}
  {g : 𝒱 → ℝ} {h : 𝒴 → ℝ} {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ}

/-- **The price of the log-density**: with integrable static potentials, the dynamic gain is
integrable whenever `log dQ/dR` is, and only the static part contributes to the mean. -/
theorem IsPotential.integral_llr (H : C.IsPotential R Q f g h p) (hf : Integrable f C.μ)
    (hg : Integrable g C.θ) (hh : Integrable h C.ν) (hQ' : Q' ∈ C.laws) (hQP : Q' ≪ C.prior)
    (hi : Integrable (llr Q R) Q') :
    Integrable (C.gain p) Q' ∧
      ∫ ω, llr Q R ω ∂Q' = ∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν := by
  have he : llr Q R =ᵐ[Q'] C.payoff f g h p := by
    filter_upwards [hQP.ae_le H.rnDeriv_eq] with ω hω
    rw [llr, hω, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  have hstat := ((hQ'.1.integrable_X hf).add (hQ'.1.integrable_V hg)).add (hQ'.1.integrable_Y hh)
  have hgain : Integrable (C.gain p) Q' := by
    refine (hi.sub hstat).congr ?_
    filter_upwards [he] with ω hω
    simp only [Pi.sub_apply, Pi.add_apply, hω, payoff]
    ring
  exact ⟨hgain, (integral_congr_ae he).trans
    (C.integrable_and_integral_payoff hQ' hf hg hh H.measurable_p hgain).2⟩

/-- **Weak duality**: a value of the dual problem is at most the entropy of `Q`. -/
theorem le_toReal_klDiv_of_mem_dualValues [IsProbabilityMeasure R] (hQ : Q ∈ C.laws)
    (hfin : klDiv Q R ≠ ∞) {c : ℝ} (hc : c ∈ C.dualValues R Q) : c ≤ (klDiv Q R).toReal := by
  obtain ⟨f, g, h, p, hp, hf, hg, hh, hi, hexp, rfl⟩ := hc
  have := C.isProbabilityMeasure_of_mem_laws hQ
  obtain ⟨h₁, h₂⟩ := C.integrable_and_integral_payoff hQ hf hg hh hp hi
  rw [← h₂, sub_le_iff_le_add]
  exact integral_le_toReal_klDiv_add_log hfin h₁ hexp

omit [FiniteDimensional ℝ E] in
/-- If `R` charges nothing outside the product of the marginals, the exponential of the
potentials is the density, so it has mass one. -/
theorem IsPotential.integral_exp [SigmaFinite R] [IsProbabilityMeasure Q]
    (H : C.IsPotential R Q f g h p) (hRP : R ≪ C.prior) (hQR : Q ≪ R) :
    Integrable (fun ω ↦ Real.exp (C.payoff f g h p ω)) R ∧
      ∫ ω, Real.exp (C.payoff f g h p ω) ∂R = 1 := by
  have he : (fun ω ↦ (Q.rnDeriv R ω).toReal) =ᵐ[R] fun ω ↦ Real.exp (C.payoff f g h p ω) := by
    filter_upwards [hRP.ae_le H.rnDeriv_eq] with ω hω
    rw [hω, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  refine ⟨Measure.integrable_toReal_rnDeriv.congr he, ?_⟩
  rw [← integral_congr_ae he, Measure.integral_toReal_rnDeriv hQR, probReal_univ]

end Dual

variable [BorelSpace E]

/-! ### The conditional mean lies in the body -/

/-- If some calibrated law is equivalent to the product of the marginals, `S(X, V)` lies in the body
almost surely. -/
theorem ae_S_mem_body {C : CalibrationProblem 𝒳 𝒱 𝒴 E} (hC : C.Nondegenerate)
    {Q : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ : Q ∈ C.laws) (hQP : Q ≪ C.prior) (hPQ : C.prior ≪ Q) :
    ∀ᵐ z ∂C.μ.prod C.θ, C.S z ∈ C.body := by
  have := C.isProbabilityMeasure_of_mem_laws hQ
  have : IsProbabilityMeasure C.prior := C.isCoupling_prior.isProbabilityMeasure
  -- the density of `Q`, as a weight
  let k : (𝒳 × 𝒱) × 𝒴 → ℝ := fun ω ↦ (Q.rnDeriv C.prior ω).toReal
  have hk : ∀ᵐ ω ∂C.prior, 0 < k ω := by
    filter_upwards [Measure.rnDeriv_pos' hPQ, Q.rnDeriv_ne_top C.prior] with ω h1 h2
    exact ENNReal.toReal_pos h1.ne' h2
  have hi : Integrable (fun ω ↦ k ω • (C.T ω.2 - C.S ω.1)) ((C.μ.prod C.θ).prod C.ν) :=
    (integrable_rnDeriv_smul_iff hQP).2 (C.integrable_T_sub_S hQ.1)
  have hzero : (fun z ↦ ∫ y, k (z, y) • (C.T y - C.S z) ∂C.ν) =ᵐ[C.μ.prod C.θ] 0 := by
    refine hi.integral_prod_left.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ ↦ ?_
    have h1 := setIntegral_prod (fun ω ↦ k ω • (C.T ω.2 - C.S ω.1)) (s := A) (t := univ)
      hi.integrableOn
    simp only [Measure.restrict_univ] at h1
    rw [← h1, ← hQ.2 A hA, prod_univ]
    exact setIntegral_rnDeriv_smul hQP (measurable_fst hA)
  filter_upwards [hzero, Measure.ae_ae_of_ae_prod hk, hi.prod_right_ae] with z h1 h2 h3
  exact mem_interior_convexHull_support_of_integral_smul_eq_zero C.measurable_T.aemeasurable hC
    h2 h3 h1

/-! ### When `S(X, V)` stays away from the boundary of the body -/

section Interior

variable {C : CalibrationProblem 𝒳 𝒱 𝒴 E}

/-- If `S(X, V)` stays in a compact subset of the body for some set of values of `V` of positive
probability, the law of `T(Y)` is not carried by a hyperplane: the body is not empty. -/
theorem IsInteriorX.nondegenerate (hX : C.IsInteriorX) : C.Nondegenerate := by
  obtain ⟨B, -, hB, N, -, hN, h⟩ := hX
  obtain ⟨v, hv⟩ := nonempty_of_measure_ne_zero hB.ne'
  obtain ⟨x, hx⟩ := h.exists
  exact (affine_ae_eq_zero_iff_interior_convexHull_support_map
    C.measurable_T.aemeasurable).2 ⟨_, hN (hx v hv)⟩

omit [BorelSpace E] in
/-- If `S(X, V)` is almost surely in a compact subset of the body for independent `X` and `V`, it
stays away from the boundary in each of its two variables. -/
theorem isInteriorX_and_isInteriorV_of_ae {N : Set E} (hN : IsCompact N) (hNC : N ⊆ C.body)
    (h : ∀ᵐ z ∂C.μ.prod C.θ, C.S z ∈ N) : C.IsInteriorX ∧ C.IsInteriorV := by
  have := FiniteDimensional.proper_real E
  constructor
  · -- for almost every `x`, `S(x, v)` is in `N` for a dense set of the values `s₂ v`, hence for all
    obtain ⟨B, hB, hBm, hBN⟩ := (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)).exists_measurable_mem
    obtain ⟨c, hc, hcB, hd⟩ := TopologicalSpace.exists_countable_dense_subset (C.s₂ '' B)
    refine ⟨B, hBm, (mem_ae_iff_prob_eq_one hBm).1 hB ▸ zero_lt_one, N, hN, hNC, ?_⟩
    have h₁ : ∀ᵐ x ∂C.μ, ∀ w ∈ c, C.s₁ x + w ∈ N := by
      refine (ae_ball_iff hc).2 fun w hw ↦ ?_
      obtain ⟨v, hv, rfl⟩ := hcB hw
      exact hBN v hv
    filter_upwards [h₁] with x hx v hv
    exact hN.isClosed.closure_subset (map_mem_closure (f := (C.s₁ x + ·))
      (continuous_const_add _) (hd ⟨v, hv, rfl⟩) hx)
  · obtain ⟨A, hA, hAm, hAN⟩ := (Measure.ae_ae_of_ae_prod h).exists_measurable_mem
    exact ⟨A, hAm, (mem_ae_iff_prob_eq_one hAm).1 hA ▸ zero_lt_one, N, hN, hNC, hAN⟩

/-- With a calibrating weight, `S(X, V)` is almost surely in a compact subset of the body. Moving
`S(X, V)` a little further away from the mean `m` of `T(Y)` keeps the density
`1 + ψ(Y) (S(X, V) - m)` positive, so the moved point is a weighted mean of `T(Y)` too. -/
theorem IsCalibratingWeight.exists_isCompact_subset_body {ψ : 𝒴 → E →L[ℝ] ℝ} {δ : ℝ}
    (H : C.IsCalibratingWeight ψ δ) :
    ∃ N, IsCompact N ∧ N ⊆ C.body ∧ ∀ᵐ z ∂C.μ.prod C.θ, C.S z ∈ N := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.completeSpace ℝ E
  have hC := H.nondegenerate
  obtain ⟨K, hK⟩ := H.exists_norm_S_le
  set m : E := ∫ y, C.T y ∂C.ν with hm
  have hm' : m ∈ interior (convexHull ℝ (C.ν.map C.T).support) :=
    integral_mem_interior_convexHull_support C.integrable_T hC
  have hb : Convex ℝ C.body := (convex_convexHull ℝ _).interior
  obtain ⟨t, ht0, ht1, htδ⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t < δ := by
    obtain ⟨t, h₀, h₁⟩ := exists_between (lt_min zero_lt_one H.pos)
    exact ⟨t, h₀, h₁.trans_le (min_le_left _ _), h₁.trans_le (min_le_right _ _)⟩
  have ht : 0 < 1 - t := sub_pos.2 ht1
  -- the point `w` with `S = t m + (1 - t) w`
  let w : 𝒳 × 𝒱 → E := fun z ↦ m + (1 - t)⁻¹ • (C.S z - m)
  have hw (z : 𝒳 × 𝒱) : t • m + (1 - t) • w z = C.S z := by
    simp only [w, smul_add, smul_inv_smul₀ ht.ne', sub_smul, one_smul]
    abel
  refine ⟨(fun u ↦ t • m + (1 - t) • u) '' (closure C.body ∩ Metric.closedBall m ((1 - t)⁻¹ * K)),
    ((isCompact_closedBall _ _).inter_left isClosed_closure).image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    have h₁ := hb.combo_interior_closure_subset_interior ht0 ht.le (by ring)
      (add_mem_add (smul_mem_smul_set (a := t) (show m ∈ interior C.body by
        rwa [body, interior_interior])) (smul_mem_smul_set (a := 1 - t) hu.1))
    exact interior_subset h₁
  · filter_upwards [hK, H.ae_ae_le] with z hz h₁
    refine ⟨w z, ⟨subset_closure ?_, ?_⟩, hw z⟩
    · obtain ⟨h₂, h₃⟩ := H.integral_density_smul (w z)
      refine mem_interior_convexHull_support_of_integral_smul_eq_zero C.measurable_T.aemeasurable
        hC (h₁.mono fun y hy ↦ ?_) h₂ h₃
      have h₄ : 1 + ψ y (w z - m) = (1 - t)⁻¹ * ((1 + ψ y (C.S z - m)) - t) := by
        simp only [w, add_sub_cancel_left, map_smul, smul_eq_mul]
        field_simp
        ring
      rw [h₄]
      have : t < 1 + ψ y (C.S z - m) := htδ.trans_le hy
      exact mul_pos (inv_pos.2 ht) (sub_pos.2 this)
    · rw [mem_closedBall_iff_norm]
      simp only [w, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
      gcongr

/-- With a calibrating weight, `S(X, V)` stays away from the boundary of the body in each
variable. -/
theorem IsCalibratingWeight.isInteriorX_and_isInteriorV {ψ : 𝒴 → E →L[ℝ] ℝ} {δ : ℝ}
    (H : C.IsCalibratingWeight ψ δ) : C.IsInteriorX ∧ C.IsInteriorV :=
  have ⟨_, hN, hNC, h⟩ := H.exists_isCompact_subset_body
  isInteriorX_and_isInteriorV_of_ae hN hNC h

end Interior

/-! ### The limits of approximating potentials are integrable -/

section Integrability

variable {C : CalibrationProblem 𝒳 𝒱 𝒴 E} {f : ℕ → 𝒳 → ℝ} {g : ℕ → 𝒱 → ℝ} {h : ℕ → 𝒴 → ℝ}
  {p : ℕ → 𝒳 × 𝒱 → E →L[ℝ] ℝ} {f' : 𝒳 → ℝ} {g' : 𝒱 → ℝ} {h' : 𝒴 → ℝ} {p' : 𝒳 × 𝒱 → E →L[ℝ] ℝ}

/-- The positive part of an approximating payoff is integrable under the product law. -/
theorem IsApproximation.integrable_posPart (H : C.IsApproximation f g h p f' g' h' p') (n : ℕ) :
    Integrable (fun ω ↦ max (C.payoff (f n) (g n) (h n) (p n) ω) 0) C.prior :=
  (C.integrable_payoff C.isCoupling_prior (H.integrable_f n) (H.integrable_g n) (H.integrable_h n)
    (H.measurable_p n) (H.bounded_p n)).pos_part

/-- The means of the positive parts of `h n` are bounded uniformly in `n`. -/
theorem IsApproximation.bounded_h (H : C.IsApproximation f g h p f' g' h' p') :
    ∃ K, ∀ n, ∫ y, max (h n y) 0 ∂C.ν ≤ K := by
  obtain ⟨K₀, hK₀⟩ := H.bounded_posPart
  -- `f n x + g n v`, `p n (x, v)` and `S (x, v)` are bounded on a set `A` of positive measure
  have hconv : ∀ᵐ z ∂C.μ.prod C.θ, BddAbove (range fun n ↦
      |f n z.1 + g n z.2| + ‖p n z‖ + ‖C.S z‖) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae H.tendsto_f,
      Measure.quasiMeasurePreserving_snd.ae H.tendsto_g, H.tendsto_p] with z h₁ h₂ h₃
    exact (((h₁.add h₂).abs.add h₃.norm).add_const _).bddAbove_range
  obtain ⟨M, hM0, A, hA, hA0, hM⟩ := exists_forall_le_of_ae_bddAbove_of_pos
    (F := fun n z ↦ |f n z.1 + g n z.2| + ‖p n z‖ + ‖C.S z‖) (fun n ↦
    ((((H.measurable_f n).comp measurable_fst).add
      ((H.measurable_g n).comp measurable_snd)).norm.add (H.measurable_p n).norm).add
        C.measurable_S.norm) hconv (B := univ) (by simp)
  rw [univ_inter] at hA0
  have hbi : Integrable (fun y ↦ M + M * (‖C.T y‖ + M)) C.ν :=
    (integrable_const M).add ((C.integrable_T.norm.add (integrable_const M)).const_mul M)
  refine ⟨1 * (((C.μ.prod C.θ).real A)⁻¹ * K₀) + ∫ y, (M + M * (‖C.T y‖ + M)) ∂C.ν, fun n ↦ ?_⟩
  have hi := (H.integrable_posPart n).swap
  refine (integral_posPart_le_of_forall_mem hi (fun z ↦ le_max_right _ _) hbi
    (fun y ↦ by positivity) zero_le_one hA hA0 (measure_ne_top _ _)
    fun z hz ↦ ae_of_all _ fun y ↦ ?_).trans ?_
  · have h₁ := hM n z hz
    have h₂ := neg_abs_le (f n z.1 + g n z.2)
    have h₃ := abs_nonneg (f n z.1 + g n z.2)
    have h₄ : -(M * (‖C.T y‖ + M)) ≤ C.gain (p n) (z, y) := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      refine ((p n z).le_opNorm _).trans (mul_le_mul ?_ ((norm_sub_le _ _).trans ?_)
        (norm_nonneg _) hM0)
      · linarith [norm_nonneg (C.S z)]
      · linarith [norm_nonneg (p n z)]
    have h₅ := le_max_left (C.payoff (f n) (g n) (h n) (p n) (z, y)) 0
    simp only [payoff] at h₅
    simp only [Function.comp_apply, Prod.swap_prod_mk, payoff]
    linarith [norm_nonneg (C.S z), norm_nonneg (p n z)]
  · gcongr
    refine le_trans (le_of_eq ?_) (hK₀ n)
    exact integral_prod_swap (μ := C.μ.prod C.θ) (ν := C.ν)
      fun ω ↦ max (C.payoff (f n) (g n) (h n) (p n) ω) 0

/-- **The kernel bound**: where `S(x, v)` lies in a given compact subset of the body,
`f n x + g n v` is at most `K` times the mean of the positive part of the payoff given `(x, v)`
plus `K`, with one constant `K ≥ 0` for all `n`, `x` and `v`. -/
theorem IsApproximation.exists_kernel_bound (H : C.IsApproximation f g h p f' g' h' p') {N : Set E}
    (hN : IsCompact N) (hNb : N ⊆ C.body) :
    ∃ K, 0 ≤ K ∧ ∀ n z, C.S z ∈ N → f n z.1 + g n z.2 ≤
      K * ∫ y, max (C.payoff (f n) (g n) (h n) (p n) (z, y)) 0 ∂C.ν + K := by
  obtain ⟨η, hη, r, hker⟩ := exists_bounded_density C.measurable_T hN hNb
  -- the densities vanish where some `h n` is large
  obtain ⟨M, hM0, Y', hY', hY'η, hM⟩ := exists_forall_le_of_ae_bddAbove (ρ := C.ν)
    (fun n ↦ (H.measurable_h n).norm) (H.tendsto_h.mono fun y hy ↦ hy.norm.bddAbove_range)
    (ENNReal.ofReal_pos.2 hη)
  obtain ⟨k, -, hkb, hk0, -, hk⟩ := hker Y' hY' hY'η
  refine ⟨max η⁻¹ M, hM0.trans (le_max_right _ _), fun n z hz ↦ ?_⟩
  obtain ⟨hk1, hkT, hkz⟩ := hk _ hz
  set Φ : 𝒴 → ℝ := fun y ↦ max (C.payoff (f n) (g n) (h n) (p n) (z, y)) 0
  have hki : Integrable (k (C.S z)) C.ν := .of_integral_ne_zero (by rw [hk1]; exact one_ne_zero)
  have hTi : Integrable (fun y ↦ p n z (C.T y - C.S z)) C.ν :=
    (p n z).integrable_comp (C.integrable_T.sub (integrable_const _))
  have hΦi : Integrable Φ C.ν :=
    ((((integrable_const (f n z.1 + g n z.2)).add (H.integrable_h n)).add hTi).pos_part)
  -- the gain drops out
  have hgain : Integrable (fun y ↦ p n z (k (C.S z) y • C.T y) - k (C.S z) y * p n z (C.S z)) C.ν ∧
      ∫ y, (p n z (k (C.S z) y • C.T y) - k (C.S z) y * p n z (C.S z)) ∂C.ν = 0 := by
    have h₁ := (p n z).integrable_comp hkT
    refine ⟨h₁.sub (hki.mul_const _), ?_⟩
    rw [integral_sub h₁ (hki.mul_const _), (p n z).integral_comp_comm hkT, hkz, integral_mul_const,
      hk1, one_mul, sub_self]
  have hsum : Integrable (fun y ↦ η⁻¹ * Φ y + k (C.S z) y * M) C.ν :=
    (hΦi.const_mul _).add (hki.mul_const _)
  have hle (y : 𝒴) : k (C.S z) y * (f n z.1 + g n z.2) ≤ η⁻¹ * Φ y + k (C.S z) y * M -
      (p n z (k (C.S z) y • C.T y) - k (C.S z) y * p n z (C.S z)) := by
    obtain ⟨h₀, h₁⟩ := hkb (C.S z) y
    have h₂ : k (C.S z) y * (f n z.1 + g n z.2 + h n y + p n z (C.T y - C.S z)) ≤ η⁻¹ * Φ y :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h₀).trans
        (mul_le_mul_of_nonneg_right h₁ (le_max_right _ _))
    have h₃ : -(k (C.S z) y * h n y) ≤ k (C.S z) y * M := by
      by_cases hy : y ∈ Y'
      · rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hM n y hy)) h₀
      · simp [hk0 _ y hy]
    rw [map_sub] at h₂
    rw [map_smul, smul_eq_mul]
    linarith
  calc f n z.1 + g n z.2 = ∫ y, k (C.S z) y * (f n z.1 + g n z.2) ∂C.ν := by
        rw [integral_mul_const, hk1, one_mul]
    _ ≤ ∫ y, (η⁻¹ * Φ y + k (C.S z) y * M -
          (p n z (k (C.S z) y • C.T y) - k (C.S z) y * p n z (C.S z))) ∂C.ν :=
        integral_mono (hki.mul_const _) (hsum.sub hgain.1) hle
    _ = η⁻¹ * ∫ y, Φ y ∂C.ν + M := by
        rw [integral_sub hsum hgain.1, hgain.2, sub_zero,
          integral_add (hΦi.const_mul _) (hki.mul_const _), integral_const_mul, integral_mul_const,
          hk1, one_mul]
    _ ≤ _ := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _

/-- If `S(X, v)` stays in a compact subset of the body for a set of values `v` of positive
probability, the means of the positive parts of `f n` are bounded uniformly in `n`. -/
theorem IsApproximation.bounded_f (H : C.IsApproximation f g h p f' g' h' p')
    (hX : C.IsInteriorX) : ∃ K, ∀ n, ∫ x, max (f n x) 0 ∂C.μ ≤ K := by
  obtain ⟨B, hB, hB0, N, hN, hNb, hBN⟩ := hX
  obtain ⟨K₀, hK₀⟩ := H.bounded_posPart
  obtain ⟨K, hK, hbound⟩ := H.exists_kernel_bound hN hNb
  obtain ⟨M, hM0, B', hB', hB'0, hM⟩ := exists_forall_le_of_ae_bddAbove_of_pos
    (fun n ↦ (H.measurable_g n).norm) (H.tendsto_g.mono fun v hv ↦ hv.norm.bddAbove_range) hB0
  refine ⟨K * ((C.θ.real (B ∩ B'))⁻¹ * K₀) + ∫ _, (K + M) ∂C.μ, fun n ↦ ?_⟩
  refine (integral_posPart_le_of_forall_mem (H.integrable_posPart n).integral_prod_left
    (fun z ↦ integral_nonneg fun y ↦ le_max_right _ _) (integrable_const (K + M))
    (fun _ ↦ by positivity) hK (hB.inter hB') hB'0 (measure_ne_top _ _)
    fun v hv ↦ ?_).trans ?_
  · filter_upwards [hBN] with x hx
    have h₁ := hbound n (x, v) (hx v hv.1)
    have h₂ := (neg_le_abs _).trans (hM n v hv.2)
    linarith
  · gcongr
    exact (integral_prod _ (H.integrable_posPart n)).symm.le.trans (hK₀ n)

/-- If `S(x, V)` stays in a compact subset of the body for a set of values `x` of positive
probability, the means of the positive parts of `g n` are bounded uniformly in `n`. -/
theorem IsApproximation.bounded_g (H : C.IsApproximation f g h p f' g' h' p')
    (hV : C.IsInteriorV) : ∃ K, ∀ n, ∫ v, max (g n v) 0 ∂C.θ ≤ K := by
  obtain ⟨A, hA, hA0, N, hN, hNb, hAN⟩ := hV
  obtain ⟨K₀, hK₀⟩ := H.bounded_posPart
  obtain ⟨K, hK, hbound⟩ := H.exists_kernel_bound hN hNb
  obtain ⟨M, hM0, A', hA', hA'0, hM⟩ := exists_forall_le_of_ae_bddAbove_of_pos
    (fun n ↦ (H.measurable_f n).norm) (H.tendsto_f.mono fun x hx ↦ hx.norm.bddAbove_range) hA0
  refine ⟨K * ((C.μ.real (A ∩ A'))⁻¹ * K₀) + ∫ _, (K + M) ∂C.θ, fun n ↦ ?_⟩
  refine (integral_posPart_le_of_forall_mem (H.integrable_posPart n).integral_prod_left.swap
    (fun z ↦ integral_nonneg fun y ↦ le_max_right _ _) (integrable_const (K + M))
    (fun _ ↦ by positivity) hK (hA.inter hA') hA'0 (measure_ne_top _ _)
    fun x hx ↦ ?_).trans ?_
  · filter_upwards [hAN x hx.1] with v hv
    have h₁ := hbound n (x, v) hv
    have h₂ := (neg_le_abs _).trans (hM n x hx.2)
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    linarith
  · gcongr
    refine le_trans (le_of_eq ?_) (hK₀ n)
    rw [prior, integral_prod _ (H.integrable_posPart n)]
    exact integral_prod_swap (μ := C.μ) (ν := C.θ)
      fun z ↦ ∫ y, max (C.payoff (f n) (g n) (h n) (p n) (z, y)) 0 ∂C.ν

/-- **The limits of the static potentials are integrable** if `S(X, v)` stays in a compact subset of
the body for a set of values `v` of positive probability, and `S(x, V)` for a set of values `x` of
positive probability. -/
theorem IsApproximation.integrable_limits (H : C.IsApproximation f g h p f' g' h' p')
    (hX : C.IsInteriorX) (hV : C.IsInteriorV) :
    Integrable f' C.μ ∧ Integrable g' C.θ ∧ Integrable h' C.ν := by
  obtain ⟨K₁, h₁⟩ := H.bounded_f hX
  obtain ⟨K₂, h₂⟩ := H.bounded_g hV
  obtain ⟨K₃, h₃⟩ := H.bounded_h
  -- the sum of the prices is not negative, so the three `L¹` norms are bounded together
  have hsum (n : ℕ) : ∫ x, ‖f n x‖ ∂C.μ + ∫ v, ‖g n v‖ ∂C.θ + ∫ y, ‖h n y‖ ∂C.ν ≤
      2 * (K₁ + K₂ + K₃) := by
    simp only [Real.norm_eq_abs, integral_abs_eq_two_mul_integral_posPart_sub_integral,
      H.integrable_f n,
      H.integrable_g n, H.integrable_h n, posPart_def]
    linarith [h₁ n, h₂ n, h₃ n, H.price_nonneg n]
  have h₄ (n : ℕ) : 0 ≤ ∫ x, ‖f n x‖ ∂C.μ := integral_nonneg fun _ ↦ norm_nonneg _
  have h₅ (n : ℕ) : 0 ≤ ∫ v, ‖g n v‖ ∂C.θ := integral_nonneg fun _ ↦ norm_nonneg _
  have h₆ (n : ℕ) : 0 ≤ ∫ y, ‖h n y‖ ∂C.ν := integral_nonneg fun _ ↦ norm_nonneg _
  exact ⟨integrable_of_tendsto_of_integral_norm_le H.integrable_f H.tendsto_f
      (K := 2 * (K₁ + K₂ + K₃)) fun n ↦ by linarith [hsum n, h₅ n, h₆ n],
    integrable_of_tendsto_of_integral_norm_le H.integrable_g H.tendsto_g (K := 2 * (K₁ + K₂ + K₃))
      fun n ↦ by linarith [hsum n, h₄ n, h₆ n],
    integrable_of_tendsto_of_integral_norm_le H.integrable_h H.tendsto_h (K := 2 * (K₁ + K₂ + K₃))
      fun n ↦ by linarith [hsum n, h₄ n, h₅ n]⟩

end Integrability

/-! ### A criterion for a potential that is not integrable -/

/-- **Rare moves make `h` non-integrable.** Let `Q` have potentials relative to the product of the
marginals. Suppose that from a set `A` of values of `(X, V)` of positive probability the law `Q`
reaches pairwise disjoint measurable sets `J m` of values of `Y` with probability at most
`K exp (-s m)`, while `ν (J m) * s m ≥ c` for a constant `c > 0`. Then `h` is not integrable. -/
theorem IsPotential.not_integrable_of_rare {C : CalibrationProblem 𝒳 𝒱 𝒴 E}
    {Q : Measure ((𝒳 × 𝒱) × 𝒴)} {f : 𝒳 → ℝ} {g : 𝒱 → ℝ} {h : 𝒴 → ℝ}
    {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ} (H : C.IsPotential C.prior Q f g h p) {A : Set (𝒳 × 𝒱)}
    (hA0 : 0 < C.μ.prod C.θ A) {J : ℕ → Set 𝒴}
    (hJ : ∀ m, MeasurableSet (J m)) (hJd : Pairwise (Function.onFun Disjoint J)) {s : ℕ → ℝ}
    {K c : ℝ} (hc : 0 < c) (hs : ∀ m, c ≤ C.ν.real (J m) * s m)
    (hQ : ∀ m, Q (A ×ˢ J m) ≤ ENNReal.ofReal (K * Real.exp (-s m))) : ¬Integrable h C.ν := by
  intro hh
  have hφm : Measurable (C.payoff f g h p) :=
    C.measurable_payoff H.measurable_f H.measurable_g H.measurable_h H.measurable_p
  -- on a part `A'` of `A` the payoff is at most `W (Y)` in absolute value
  have hgS : Measurable fun z ↦ p z (C.S z) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.measurable.comp
      (H.measurable_p.prodMk C.measurable_S)
  obtain ⟨M, -, A₀, hA₀, hA'0, hM⟩ := exists_forall_le_of_ae_bddAbove_of_pos
    (ρ := C.μ.prod C.θ) (F := fun (_ : Unit) z ↦ |f z.1 + g z.2 - p z (C.S z)| + ‖p z‖)
    (fun _ ↦ (((H.measurable_f.comp measurable_fst).add (H.measurable_g.comp measurable_snd)).sub
      hgS).norm.add H.measurable_p.norm) (ae_of_all _ fun z ↦ (finite_range _).bddAbove) hA0
  set A' := A ∩ A₀
  set W : 𝒴 → ℝ := fun y ↦ M + |h y| + M * ‖C.T y‖
  have hW : Integrable W C.ν :=
    ((integrable_const M).add hh.abs).add (C.integrable_T.norm.const_mul M)
  have hφW (z) (hz : z ∈ A₀) (y : 𝒴) : |C.payoff f g h p (z, y)| ≤ W y := by
    have h₁ := hM () z hz
    have h₂ : |p z (C.T y)| ≤ M * ‖C.T y‖ := ((p z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (f z.1 + g z.2 - p z (C.S z))])
        (norm_nonneg _))
    have h₃ : C.payoff f g h p (z, y) = (f z.1 + g z.2 - p z (C.S z)) + h y + p z (C.T y) := by
      simp only [payoff, gain, map_sub]; ring
    rw [h₃]
    refine (abs_add_three _ _ _).trans ?_
    linarith [norm_nonneg (p z)]
  set a := (C.μ.prod C.θ).real A'
  have ha : 0 < a := ENNReal.toReal_pos hA'0.ne' (measure_ne_top _ _)
  -- Jensen's inequality on `A' × J m`
  have key (m : ℕ) : c ≤ ∫ y in J m, W y ∂C.ν +
      (C.ν.real (J m) * Real.log (K / a) + Real.negMulLog (C.ν.real (J m))) := by
    set b := C.ν.real (J m)
    have hb : 0 < b := measureReal_nonneg.lt_of_ne fun h0 ↦ by
      have := hs m
      rw [← h0, zero_mul] at this
      exact hc.not_ge this
    set D := A' ×ˢ J m
    have hD : (C.prior.restrict D).real univ = a * b := by
      rw [measureReal_restrict_apply_univ]; exact measureReal_prod_prod _ _
    have : NeZero (C.prior.restrict D) := ⟨fun h0 ↦ (mul_pos ha hb).ne' (by rw [← hD, h0]; simp)⟩
    have hWi : IntegrableOn (fun ω ↦ W ω.2) D C.prior := (hW.comp_snd _).integrableOn
    have hae : ∀ᵐ ω ∂C.prior.restrict D, |C.payoff f g h p ω| ≤ W ω.2 :=
      ae_mono (Measure.restrict_mono (prod_mono_left inter_subset_right) le_rfl)
        ((ae_restrict_mem (hA₀.prod (hJ m))).mono fun ω hω ↦ hφW ω.1 hω.1 ω.2)
    have hφi : IntegrableOn (C.payoff f g h p) D C.prior :=
      hWi.mono' hφm.aestronglyMeasurable hae
    -- the mass of `D` under `Q` bounds the integral of the density
    have hlin : ∫⁻ ω in D, ENNReal.ofReal (Real.exp (C.payoff f g h p ω)) ∂C.prior ≤
        ENNReal.ofReal (K * Real.exp (-s m)) := by
      rw [← lintegral_congr_ae (ae_restrict_of_ae H.rnDeriv_eq)]
      exact (Measure.setLIntegral_rnDeriv_le _).trans
        ((measure_mono (prod_mono_left inter_subset_left)).trans (hQ m))
    have h0 : 0 ≤ᵐ[C.prior.restrict D] fun ω ↦ Real.exp (C.payoff f g h p ω) :=
      ae_of_all _ fun ω ↦ (Real.exp_pos _).le
    have hexpi : IntegrableOn (fun ω ↦ Real.exp (C.payoff f g h p ω)) D C.prior :=
      ⟨hφm.exp.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal h0).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
    have hpos : 0 < ∫ ω in D, Real.exp (C.payoff f g h p ω) ∂C.prior := integral_exp_pos hexpi
    rw [← ofReal_integral_eq_lintegral_ofReal hexpi h0, ENNReal.ofReal_le_ofReal_iff'] at hlin
    have hexp := hlin.resolve_right hpos.not_ge
    have hK : 0 < K := pos_of_mul_pos_left (hpos.trans_le hexp) (Real.exp_pos _).le
    -- the integral of the payoff over `D`, from above and from below
    have h₁ : ∫ ω in D, C.payoff f g h p ω ∂C.prior ≤
        a * b * (Real.log (K / a) - Real.log b - s m) := by
      refine (integral_le_mul_log_integral_exp hφi hexpi).trans ?_
      rw [hD]
      refine mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq ?_) (by positivity)
      rw [← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        ← Real.log_div (by positivity) hb.ne', sub_eq_add_neg]
      congr 2
      field_simp
    have h₂ : -(a * ∫ y in J m, W y ∂C.ν) ≤ ∫ ω in D, C.payoff f g h p ω ∂C.prior := by
      have h₃ : ∫ ω in D, W ω.2 ∂C.prior = a * ∫ y in J m, W y ∂C.ν := by
        rw [prior, ← Measure.prod_restrict, integral_fun_snd, measureReal_restrict_apply_univ,
          smul_eq_mul]
      rw [← h₃, ← integral_neg]
      exact integral_mono_ae hWi.neg hφi (hae.mono fun ω hω ↦ (abs_le.1 hω).1)
    have h₃ : -(∫ y in J m, W y ∂C.ν) ≤ b * (Real.log (K / a) - Real.log b - s m) :=
      le_of_mul_le_mul_left (by linarith) ha
    rw [Real.negMulLog]
    linarith [hs m]
  -- both terms tend to zero, because the `J m` are disjoint
  have hlim {w : 𝒴 → ℝ} (hw : Integrable w C.ν) :
      Tendsto (fun m ↦ ∫ y in J m, w y ∂C.ν) atTop (𝓝 0) :=
    (hasSum_integral_iUnion hJ hJd hw.integrableOn).summable.tendsto_atTop_zero
  have hb : Tendsto (fun m ↦ C.ν.real (J m)) atTop (𝓝 0) := by
    simpa using hlim (integrable_const (1 : ℝ))
  have h₁ := (hlim hW).add ((hb.mul_const (Real.log (K / a))).add
    ((Real.continuous_negMulLog.tendsto 0).comp hb))
  simp only [zero_mul, Real.negMulLog_zero, add_zero] at h₁
  exact hc.not_ge (ge_of_tendsto' h₁ key)

/-! ### Existence, uniqueness and integrability -/

section Main

variable (C : CalibrationProblem 𝒳 𝒱 𝒴 E)

omit [BorelSpace E] in
/-- **The minimiser.** If some calibrated law has finite entropy relative to `R`, exactly one
calibrated law has the least entropy. -/
theorem existsUnique_isMinEntropy {R : Measure ((𝒳 × 𝒱) × 𝒴)} [IsProbabilityMeasure R]
    (h : ∃ Q ∈ C.laws, klDiv Q R ≠ ∞) : ∃! Q, IsMinEntropy C.laws R Q :=
  existsUnique_isMinEntropy_of_isEntropyClosed (fun _ ↦ C.isProbabilityMeasure_of_mem_laws)
    C.convex_laws C.isEntropyClosed_laws h

variable {C}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The tilt does not change the law of least entropy. -/
theorem IsTiltedReference.isMinEntropy {R R' Q : Measure ((𝒳 × 𝒱) × 𝒴)} [IsProbabilityMeasure R]
    {w₁ : 𝒳 → ℝ} {w₂ : 𝒱 → ℝ} {w₃ : 𝒴 → ℝ} (h : C.IsTiltedReference R R' w₁ w₂ w₃)
    (hR : IsEquivProd R) (hPR : C.prior ≪ R) (hQ : IsMinEntropy C.laws R Q) :
    IsMinEntropy C.laws R' Q := by
  have hQP := ac_prior_of_isEquivProd hR hQ.mem.1 hQ.ac
  have hQ' := (h.klDiv_ne_top_iff hPR hQ.mem.1 hQP).2 hQ.klDiv_ne_top
  refine ⟨hQ.mem, hQ', fun Q₁ hQ₁ ↦ ?_⟩
  by_cases hfin : klDiv Q₁ R' = ∞
  · exact hfin ▸ le_top
  have hQ₁P : Q₁ ≪ C.prior := (InformationTheory.klDiv_ne_top_iff.1 hfin).1.trans h.ac_prior
  have hfin' := (h.klDiv_ne_top_iff hPR hQ₁.1 hQ₁P).1 hfin
  rw [← ENNReal.toReal_le_toReal hQ' hfin, h.toReal_klDiv hPR hQ.mem.1 hQP hQ.klDiv_ne_top,
    h.toReal_klDiv hPR hQ₁.1 hQ₁P hfin']
  exact add_le_add_left (ENNReal.toReal_mono hfin' (hQ.klDiv_le _ hQ₁)) _

/-- **The approximation of the potentials**: payoffs whose components converge almost everywhere,
and whose limit is `log dQ/dR'`. If `μ ⊗ θ ⊗ ν` has finite entropy relative to `R'`, they satisfy
the uniform bounds of `IsApproximation`. -/
theorem exists_isApproximation [MeasurableSpace.CountablyGenerated 𝒳]
    [MeasurableSpace.CountablyGenerated 𝒱] [MeasurableSpace.CountablyGenerated 𝒴]
    (hC : C.Nondegenerate) {R R' Q : Measure ((𝒳 × 𝒱) × 𝒴)}
    {w₁ : 𝒳 → ℝ} {w₂ : 𝒱 → ℝ} {w₃ : 𝒴 → ℝ} (h : C.IsTiltedReference R R' w₁ w₂ w₃)
    (hQ : IsMinEntropy C.laws R' Q) (hPQ : C.prior ≪ Q) :
    ∃ (f : ℕ → 𝒳 → ℝ) (g : ℕ → 𝒱 → ℝ) (k : ℕ → 𝒴 → ℝ) (p : ℕ → 𝒳 × 𝒱 → E →L[ℝ] ℝ)
      (f' : 𝒳 → ℝ) (g' : 𝒱 → ℝ) (k' : 𝒴 → ℝ) (p' : 𝒳 × 𝒱 → E →L[ℝ] ℝ),
      (klDiv C.prior R' ≠ ∞ → C.IsApproximation f g k p f' g' k' p') ∧
      Measurable f' ∧ Measurable g' ∧ Measurable k' ∧ Measurable p' ∧
      llr Q R' =ᵐ[C.prior] C.payoff f' g' k' p' := by
  have := h.isProbabilityMeasure
  obtain ⟨u, hu, hlaws⟩ := C.exists_tests
  -- `Q` minimises the entropy under the countably many constraints
  have hmin : IsMinEntropy {Q' | IsProbabilityMeasure Q' ∧ Integrable C.size Q' ∧
      ∀ i, ∫ ω, u i ω ∂Q' = 0} R' Q := by
    have h₁ := C.isProbabilityMeasure_of_mem_laws hQ.mem
    have h₂ := C.integrable_size hQ.mem.1
    exact ⟨⟨h₁, h₂, (hlaws Q h₁ h₂).1 hQ.mem⟩, hQ.klDiv_ne_top,
      fun Q' hQ' ↦ hQ.klDiv_le Q' ((hlaws Q' hQ'.1 hQ'.2.1).2 hQ'.2.2)⟩
  obtain ⟨φ, d, hd, hφ, hexp, hlim⟩ := hmin.exists_tendsto_llr C.size_nonneg h.integrable_exp
    (fun i ↦ C.measurable_of_mem_boundedPayoffs (hu i))
    (fun i ↦ C.abs_le_of_mem_boundedPayoffs (hu i)) (h.ac_prior.trans hPQ)
  -- each `φ n` is a bounded payoff with price `d n`
  have hφm (n : ℕ) : φ n ∈ C.boundedPayoffs := by
    obtain ⟨N, c, hc⟩ := hφ n
    have : φ n = (fun _ ↦ d n) + ∑ i ∈ Finset.range N, c i • u i := by
      ext ω; simp [hc]
    rw [this]
    exact add_mem (C.const_mem_boundedPayoffs _)
      (sum_mem fun i _ ↦ C.boundedPayoffs.smul_mem _ (hu i))
  have hφQ (n : ℕ) : ∫ ω, φ n ω ∂Q = d n := by
    have hQp := C.isProbabilityMeasure_of_mem_laws hQ.mem
    obtain ⟨N, c, hc⟩ := hφ n
    have hi (i : ℕ) : Integrable (u i) Q := by
      obtain ⟨f, g, k, p, H, hE⟩ := hu i
      obtain ⟨a, ha⟩ := H.bounded_f
      obtain ⟨b, hb⟩ := H.bounded_g
      obtain ⟨e, he⟩ := H.bounded_h
      rw [hE]
      exact C.integrable_payoff hQ.mem.1
        (.of_bound H.measurable_f.aestronglyMeasurable a (ae_of_all _ ha))
        (.of_bound H.measurable_g.aestronglyMeasurable b (ae_of_all _ hb))
        (.of_bound H.measurable_h.aestronglyMeasurable e (ae_of_all _ he)) H.measurable_p
        H.bounded_p
    simp_rw [hc]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ ↦ (hi i).const_mul _),
      integral_finsetSum _ fun i _ ↦ (hi i).const_mul _]
    simp [integral_const_mul, hmin.mem.2.2]
  choose f₀ g₀ k₀ p₀ H hE using hφm
  have hlim' : ∀ᵐ ω ∂(C.μ.prod C.θ).prod C.ν, Tendsto (fun n ↦ f₀ n ω.1.1 + g₀ n ω.1.2 + k₀ n ω.2
      + p₀ n ω.1 (C.T ω.2 - (C.s₁ ω.1.1 + C.s₂ ω.1.2))) atTop (𝓝 (llr Q R' ω)) := by
    filter_upwards [h.prior_ac.ae_le hlim] with ω hω
    exact hω.congr fun n ↦ by rw [hE]; rfl
  obtain ⟨α, α', β, f', g', k', p', hf', hg', hk', hp', hf, hg, hk, hp, hL⟩ :=
    exists_change_tendsto_measurable hC C.measurable_T.aemeasurable C.measurable_s₁.aemeasurable
      C.measurable_s₂.aemeasurable (fun n ↦ (H n).measurable_f.aemeasurable)
      (fun n ↦ (H n).measurable_g.aemeasurable) (fun n ↦ (H n).measurable_h.aemeasurable)
      (fun n ↦ (H n).measurable_p.aemeasurable) hlim'
  refine ⟨fun n x ↦ f₀ n x + α n + β n (C.s₁ x), fun n v ↦ g₀ n v + α' n + β n (C.s₂ v),
    fun n y ↦ k₀ n y - α n - α' n - β n (C.T y), fun n z ↦ p₀ n z + β n, f', g', k', p',
    fun hPfin ↦ ?_, hf', hg', hk', hp', hL⟩
  -- the change of the components does not change the payoff
  have hφ' (n : ℕ) : C.payoff (fun x ↦ f₀ n x + α n + β n (C.s₁ x))
      (fun v ↦ g₀ n v + α' n + β n (C.s₂ v)) (fun y ↦ k₀ n y - α n - α' n - β n (C.T y))
      (fun z ↦ p₀ n z + β n) = φ n := by
    rw [hE]
    ext ω
    exact potentials_change (f₀ n) (g₀ n) (k₀ n) (p₀ n) C.s₁ C.s₂ C.T (α n) (α' n) (β n) ω.1.1
      ω.1.2 ω.2
  have hf₁ (n : ℕ) : Integrable (fun x ↦ f₀ n x + α n + β n (C.s₁ x)) C.μ := by
    obtain ⟨a, ha⟩ := (H n).bounded_f
    exact ((Integrable.of_bound (H n).measurable_f.aestronglyMeasurable a (ae_of_all _ ha)).add
      (integrable_const _)).add ((β n).integrable_comp C.integrable_s₁)
  have hg₁ (n : ℕ) : Integrable (fun v ↦ g₀ n v + α' n + β n (C.s₂ v)) C.θ := by
    obtain ⟨a, ha⟩ := (H n).bounded_g
    exact ((Integrable.of_bound (H n).measurable_g.aestronglyMeasurable a (ae_of_all _ ha)).add
      (integrable_const _)).add ((β n).integrable_comp C.integrable_s₂)
  have hk₁ (n : ℕ) : Integrable (fun y ↦ k₀ n y - α n - α' n - β n (C.T y)) C.ν := by
    obtain ⟨a, ha⟩ := (H n).bounded_h
    exact (((Integrable.of_bound (H n).measurable_h.aestronglyMeasurable a (ae_of_all _ ha)).sub
      (integrable_const _)).sub (integrable_const _)).sub ((β n).integrable_comp C.integrable_T)
  have hp₁ (n : ℕ) : Measurable fun z ↦ p₀ n z + β n := (H n).measurable_p.add_const _
  have hpb (n : ℕ) : ∃ K, ∀ z, ‖p₀ n z + β n‖ ≤ K := by
    obtain ⟨a, ha⟩ := (H n).bounded_p
    exact ⟨a + ‖β n‖, fun z ↦ (norm_add_le _ _).trans (by gcongr; exact ha z)⟩
  refine
    { measurable_f := fun n ↦ ((H n).measurable_f.add_const _).add
        ((β n).measurable.comp C.measurable_s₁)
      measurable_g := fun n ↦ ((H n).measurable_g.add_const _).add
        ((β n).measurable.comp C.measurable_s₂)
      measurable_h := fun n ↦ (((H n).measurable_h.sub_const _).sub_const _).sub
        ((β n).measurable.comp C.measurable_T)
      measurable_p := hp₁
      integrable_f := hf₁
      integrable_g := hg₁
      integrable_h := hk₁
      bounded_p := hpb
      tendsto_f := hf
      tendsto_g := hg
      tendsto_h := hk
      tendsto_p := hp
      price_nonneg := fun n ↦ ?_
      bounded_posPart := ⟨(klDiv C.prior R').toReal + Real.log (1 + 1), fun n ↦ ?_⟩ }
  · have h₁ : ∫ ω, C.payoff (fun x ↦ f₀ n x + α n + β n (C.s₁ x))
        (fun v ↦ g₀ n v + α' n + β n (C.s₂ v)) (fun y ↦ k₀ n y - α n - α' n - β n (C.T y))
        (fun z ↦ p₀ n z + β n) ω ∂Q = d n := by rw [hφ', hφQ]
    rw [C.integral_payoff hQ.mem (hf₁ n) (hg₁ n) (hk₁ n) (hp₁ n) (hpb n)] at h₁
    exact h₁ ▸ hd n
  · have h₁ := integral_max_zero_le_toReal_klDiv_add_log hPfin (hexp n).1
    rwa [(hexp n).2, ← hφ'] at h₁

/-- **When potentials exist.** For the calibrated law `Q` of least entropy the following are
equivalent: some calibrated law of finite entropy charges every event that `μ ⊗ θ ⊗ ν` charges; `Q`
does; `Q` has measurable potentials. -/
theorem potentials_tfae (C : CalibrationProblem 𝒳 𝒱 𝒴 E) [MeasurableSpace.CountablyGenerated 𝒳]
    [MeasurableSpace.CountablyGenerated 𝒱] [MeasurableSpace.CountablyGenerated 𝒴]
    (hC : C.Nondegenerate) {R : Measure ((𝒳 × 𝒱) × 𝒴)} [IsProbabilityMeasure R]
    (hR : IsEquivProd R) {Q : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ : IsMinEntropy C.laws R Q) :
    List.TFAE [
      ∃ Q' ∈ C.laws, klDiv Q' R ≠ ∞ ∧ C.prior ≪ Q',
      C.prior ≪ Q,
      ∃ f g h p, C.IsPotential R Q f g h p] := by
  have := C.isProbabilityMeasure_of_mem_laws hQ.mem
  have hPR := prior_ac_of_isEquivProd hR hQ.mem.1 hQ.ac
  tfae_have 1 → 2 := fun ⟨Q', hQ', hfin, hPQ'⟩ ↦ hPQ'.trans
    (have := C.isProbabilityMeasure_of_mem_laws hQ'
    hQ.absolutelyContinuous C.convex_laws hQ' hfin)
  tfae_have 2 → 1 := fun h ↦ ⟨Q, hQ.mem, hQ.klDiv_ne_top, h⟩
  tfae_have 3 → 2 := fun ⟨_, _, _, _, H⟩ ↦ H.prior_ac hPR
  tfae_have 2 → 3 := fun hPQ ↦ by
    obtain ⟨R', w₁, w₂, w₃, h⟩ := exists_isTiltedReference hR hPR
    obtain ⟨_, _, _, _, f, g, k, p, -, hf, hg, hk, hp, hL⟩ :=
      exists_isApproximation hC h (h.isMinEntropy hR hPR hQ) hPQ
    exact ⟨_, _, _, _, h.isPotential hPR (ac_prior_of_isEquivProd hR hQ.mem.1 hQ.ac) hPQ hf hg hk
      hp hL⟩
  tfae_finish

omit [BorelSpace E] in
/-- **Uniqueness up to affine functions.** Two quadruples of potentials of the same law differ by
constants and by an affine function of `T(Y)` that is moved between the static and the dynamic
part. -/
theorem IsPotential.unique (hC : C.Nondegenerate) {R Q : Measure ((𝒳 × 𝒱) × 𝒴)}
    {f f' : 𝒳 → ℝ} {g g' : 𝒱 → ℝ} {h h' : 𝒴 → ℝ} {p p' : 𝒳 × 𝒱 → E →L[ℝ] ℝ}
    (H : C.IsPotential R Q f g h p) (H' : C.IsPotential R Q f' g' h' p') :
    ∃ (α α' : ℝ) (β : E →L[ℝ] ℝ),
      (∀ᵐ x ∂C.μ, f' x = f x + α + β (C.s₁ x)) ∧
      (∀ᵐ v ∂C.θ, g' v = g v + α' + β (C.s₂ v)) ∧
      (∀ᵐ y ∂C.ν, h' y = h y - α - α' - β (C.T y)) ∧
      ∀ᵐ z ∂C.μ.prod C.θ, p' z = p z + β := by
  refine potentials_unique hC ?_
  filter_upwards [H.rnDeriv_eq, H'.rnDeriv_eq] with ω h₁ h₂
  rw [h₁, ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) (Real.exp_nonneg _),
    Real.exp_eq_exp] at h₂
  exact h₂

/-- **Integrable potentials.** Let `μ ⊗ θ ⊗ ν` have finite entropy relative to `R`. For values of
`V` of positive probability let `S(X, V)` stay away from the boundary of `C.body`, and the same for
values of `X`. If the law `Q` of least entropy charges every event that `μ ⊗ θ ⊗ ν` charges, then
for all its potentials

* the static payoffs `f`, `g`, `h` are integrable;
* under every calibrated law of finite entropy the dynamic gain is integrable with conditional mean
  zero, and the mean of `log dQ/dR` is the price `∫ f dμ + ∫ g dθ + ∫ h dν`, which is the least
  entropy;
* if `R` charges nothing that `μ ⊗ θ ⊗ ν` does not charge, that number is the largest value of the
  dual problem, and the potentials attain it.

`hX` implies that the law of `T(Y)` is not carried by a hyperplane. -/
theorem integrable_potentials [MeasurableSpace.CountablyGenerated 𝒳]
    [MeasurableSpace.CountablyGenerated 𝒱] [MeasurableSpace.CountablyGenerated 𝒴]
    {R : Measure ((𝒳 × 𝒱) × 𝒴)} [IsProbabilityMeasure R]
    (hR : IsEquivProd R) (hPR : klDiv C.prior R ≠ ∞) (hX : C.IsInteriorX) (hV : C.IsInteriorV)
    {Q : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ : IsMinEntropy C.laws R Q) (hPQ : C.prior ≪ Q)
    {f : 𝒳 → ℝ} {g : 𝒱 → ℝ} {h : 𝒴 → ℝ} {p : 𝒳 × 𝒱 → E →L[ℝ] ℝ}
    (H : C.IsPotential R Q f g h p) :
    Integrable f C.μ ∧ Integrable g C.θ ∧ Integrable h C.ν ∧
    ∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν = (klDiv Q R).toReal ∧
    (∀ Q' ∈ C.laws, klDiv Q' R ≠ ∞ → Integrable (C.gain p) Q' ∧
      Q'[C.gain p | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q'] 0 ∧
      Integrable (llr Q R) Q' ∧ ∫ ω, llr Q R ω ∂Q' = (klDiv Q R).toReal) ∧
    (R ≪ C.prior → ∫ ω, Real.exp (C.payoff f g h p ω) ∂R = 1 ∧
      IsGreatest (C.dualValues R Q) (klDiv Q R).toReal) := by
  have hC := hX.nondegenerate
  have hQprob := C.isProbabilityMeasure_of_mem_laws hQ.mem
  have hPR' : C.prior ≪ R := (klDiv_ne_top_iff.1 hPR).1
  have hQP := ac_prior_of_isEquivProd hR hQ.mem.1 hQ.ac
  -- the static potentials are integrable for one choice, hence for all
  obtain ⟨hf, hg, hh⟩ : Integrable f C.μ ∧ Integrable g C.θ ∧ Integrable h C.ν := by
    obtain ⟨R', w₁, w₂, w₃, hT⟩ := exists_isTiltedReference hR hPR'
    obtain ⟨_, _, _, _, f', g', k', p', hA, hf', hg', hk', hp', hL⟩ :=
      exists_isApproximation hC hT (hT.isMinEntropy hR hPR' hQ) hPQ
    obtain ⟨h₁, h₂, h₃⟩ := (hA ((hT.klDiv_ne_top_iff hPR' C.isCoupling_prior .rfl).2
      hPR)).integrable_limits hX hV
    obtain ⟨α, α', β, h₄, h₅, h₆, -⟩ :=
      (hT.isPotential hPR' hQP hPQ hf' hg' hk' hp' hL).unique hC H
    refine ⟨?_, ?_, ?_⟩
    · exact (((h₁.sub hT.integrable_w₁).add (integrable_const α)).add
        (β.integrable_comp C.integrable_s₁)).congr (h₄.mono fun x hx ↦ hx.symm)
    · exact (((h₂.sub hT.integrable_w₂).add (integrable_const α')).add
        (β.integrable_comp C.integrable_s₂)).congr (h₅.mono fun x hx ↦ hx.symm)
    · exact ((((h₃.sub hT.integrable_w₃).sub (integrable_const α)).sub
        (integrable_const α')).sub (β.integrable_comp C.integrable_T)).congr
        (h₆.mono fun x hx ↦ hx.symm)
  -- `log dQ/dR` is integrable under every calibrated law of finite entropy
  have hllr {Q' : Measure ((𝒳 × 𝒱) × 𝒴)} (hQ' : Q' ∈ C.laws) (hfin : klDiv Q' R ≠ ∞) :
      Integrable (llr Q R) Q' := by
    have := C.isProbabilityMeasure_of_mem_laws hQ'
    exact hQ.integrable_llr C.convex_laws hQ' hfin
  have hprice : ∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν = (klDiv Q R).toReal := by
    rw [← (H.integral_llr hf hg hh hQ.mem hQP (hllr hQ.mem hQ.klDiv_ne_top)).2,
      toReal_klDiv_of_measure_eq hQ.ac (by simp)]
  refine ⟨hf, hg, hh, hprice, fun Q' hQ' hfin ↦ ?_, fun hRP ↦ ?_⟩
  · have hQ'P := ac_prior_of_isEquivProd hR hQ'.1 (klDiv_ne_top_iff.1 hfin).1
    obtain ⟨h₁, h₂⟩ := H.integral_llr hf hg hh hQ' hQ'P (hllr hQ' hfin)
    exact ⟨h₁, C.condExp_gain hQ' H.measurable_p h₁, hllr hQ' hfin, h₂.trans hprice⟩
  · obtain ⟨h₁, h₂⟩ := H.integral_exp hRP hQ.ac
    refine ⟨h₂, ⟨f, g, h, p, H.measurable_p, hf, hg, hh,
      (H.integral_llr hf hg hh hQ.mem hQP (hllr hQ.mem hQ.klDiv_ne_top)).1, h₁, ?_⟩, fun c hc ↦
      le_toReal_klDiv_of_mem_dualValues hQ.mem hQ.klDiv_ne_top hc⟩
    rw [h₂, Real.log_one, sub_zero, hprice]

/-- **Integrable potentials from conditions on the marginals.** Let `μ ⊗ θ ⊗ ν` have finite entropy
relative to a reference law `R` with the null sets of a product measure, and let there be a
calibrating weight. Then exactly one calibrated law `Q` has the least entropy relative to `R`, `Q`
has potentials, and for all of them the conclusions of `integrable_potentials` hold. -/
theorem IsCalibratingWeight.integrable_potentials [MeasurableSpace.CountablyGenerated 𝒳]
    [MeasurableSpace.CountablyGenerated 𝒱] [MeasurableSpace.CountablyGenerated 𝒴]
    {ψ : 𝒴 → E →L[ℝ] ℝ} {δ : ℝ} (hψ : C.IsCalibratingWeight ψ δ)
    {R : Measure ((𝒳 × 𝒱) × 𝒴)} [IsProbabilityMeasure R]
    (hR : IsEquivProd R) (hPR : klDiv C.prior R ≠ ∞) :
    (∃! Q, IsMinEntropy C.laws R Q) ∧ ∀ Q, IsMinEntropy C.laws R Q →
      (∃ f g h p, C.IsPotential R Q f g h p) ∧ ∀ f g h p, C.IsPotential R Q f g h p →
      Integrable f C.μ ∧ Integrable g C.θ ∧ Integrable h C.ν ∧
      ∫ x, f x ∂C.μ + ∫ v, g v ∂C.θ + ∫ y, h y ∂C.ν = (klDiv Q R).toReal ∧
      (∀ Q' ∈ C.laws, klDiv Q' R ≠ ∞ → Integrable (C.gain p) Q' ∧
        Q'[C.gain p | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[Q'] 0 ∧
        Integrable (llr Q R) Q' ∧ ∫ ω, llr Q R ω ∂Q' = (klDiv Q R).toReal) ∧
      (R ≪ C.prior → ∫ ω, Real.exp (C.payoff f g h p ω) ∂R = 1 ∧
        IsGreatest (C.dualValues R Q) (klDiv Q R).toReal) := by
  have hlaw := hψ.weightedLaw_mem_laws
  have hfin := hψ.klDiv_weightedLaw_ne_top hPR
  obtain ⟨hX, hV⟩ := hψ.isInteriorX_and_isInteriorV
  refine ⟨C.existsUnique_isMinEntropy ⟨_, hlaw, hfin⟩, fun Q hQ ↦ ?_⟩
  have htfae := C.potentials_tfae hψ.nondegenerate hR hQ
  have h : ∃ Q' ∈ C.laws, klDiv Q' R ≠ ∞ ∧ C.prior ≪ Q' := ⟨_, hlaw, hfin, hψ.prior_ac_weightedLaw⟩
  exact ⟨(htfae.out 1 3).1 h, fun f g h' p H ↦
    CalibrationProblem.integrable_potentials hR hPR hX hV hQ ((htfae.out 1 2).1 h) H⟩

end Main

end CalibrationProblem

end MathFinLib
