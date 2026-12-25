/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.FTAP.ConditionalOnePeriod
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fair weights for a one-period market with a drift

One period, with a σ-algebra for today and one for tomorrow. Finitely many assets have increments
`x i` tomorrow, with a finite measure `μ` of scenarios, and besides a drift `b i`, known today, with
its own finite measure `ν`. In continuous time the scenarios are the big jumps of the prices and
the drift is what the prices do between them; both are functions of the time and the scenario.

If no position with bounded losses at the increments has a positive mean, there is a weight `Y > 0`
for the scenarios which makes every position fair: with the increments weighted by `Y`, their
conditional mean cancels the drift, after a scaling `z` which is known today. The weight at most
doubles the mass of each event which is known today.

**The proof** is the theorem of Dalang, Morton and Willinger for a market on three copies of the
space: the increments, the drift, and a copy for the bound on the mass. One more asset pays `1` at
the increments, costs `2` times their intensity on the second copy, and pays `1` on the third. The
hypothesis says that this market has no arbitrage, and its weights are the ones we look for. So no
kernel for the conditional law of the increments and no measurable selection is needed beyond the
one in the one-period theorem.

## Main results

* `exists_drift_weight`: the weights.

## References

* [R. C. Dalang, A. Morton and W. Willinger, *Equivalent martingale measures and no-arbitrage in
  stochastic securities market models*][DalangMortonWillinger1990]
* [F. Delbaen and W. Schachermayer, *The fundamental theorem of asset pricing for unbounded
  stochastic processes*][DelbaenSchachermayer1998], Lemma 3.5 (the same step with kernels)

## Tags

one-period market, no arbitrage, drift, equivalent martingale measure, Dalang–Morton–Willinger,
JEL G13, MSC 91G20, MSC 60G42
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### The market -/

section Market

variable {ι : Type*} [Fintype ι] {E₀ E₁ : Type*} [MeasurableSpace E₀] [MeasurableSpace E₁]
  {π : E₁ → E₀} {μ : Measure E₁} [IsFiniteMeasure μ] {ν : Measure E₀} [IsFiniteMeasure ν]
  {f : E₀ → ℝ} {x : ι → E₁ → ℝ} {b : ι → E₀ → ℝ}

/-- The increments of the market on three copies: on the first the increment `(x, 1)`, on the
second the drift `(b, -2 f)`, on the third `(0, 1)`. -/
private noncomputable def increment (f : E₀ → ℝ) (x : ι → E₁ → ℝ) (b : ι → E₀ → ℝ) :
    E₁ ⊕ E₀ ⊕ E₀ → EuclideanSpace ℝ (Option ι) :=
  Sum.elim (fun e ↦ WithLp.toLp 2 fun o ↦ o.elim 1 fun i ↦ x i e)
    (Sum.elim (fun e ↦ WithLp.toLp 2 fun o ↦ o.elim (-2 * f e) fun i ↦ b i e)
      fun _ ↦ WithLp.toLp 2 fun o ↦ o.elim 1 fun _ ↦ 0)

omit [Fintype ι] in
private lemma measurable_increment (hf : Measurable f) (hx : ∀ i, Measurable (x i))
    (hb : ∀ i, Measurable (b i)) : Measurable (increment f x b) := by
  refine Measurable.sumElim ?_ (Measurable.sumElim ?_ ?_) <;>
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun o ↦ ?_) <;>
    cases o
  · exact measurable_const
  · exact hx _
  · exact hf.const_mul _
  · exact hb _
  · exact measurable_const
  · exact measurable_const

/-- **Fair weights for a one-period market with a drift.** Let `π : E₁ → E₀` be measurable, where
the functions on `E₀` are known today, let `x i` be increments on `E₁` with a finite measure `μ`,
let `b i` be bounded drifts on `E₀` with a finite measure `ν`, and let the image of `μ` under `π`
have the density `f` with respect to `ν`. Suppose that each position `θ` with `|θ i| ≤ 1` and with
losses `∑ i, θ i * x i ≥ -1` has a mean gain at most `0`, drift included. Then there are a weight
`Y > 0` on `E₁` and a weight `z` on `E₀` with values in `(0, 1]` such that

* `z Y x i` is bounded by `1`, and `∫ K z Y x i dμ + ∫ K z b i dν = 0` for bounded measurable `K`
  on `E₀`: with the increments weighted by `Y` no position has a drift;
* `∫ K Y dμ ≤ 2 ∫ K dμ` for measurable `K ≥ 0` on `E₀`: the weight at most doubles the mass of what
  is known today.

In the integrals against `μ` the functions `K` and `z` stand for `K ∘ π` and `z ∘ π`. -/
theorem exists_drift_weight (hπ : Measurable π) (hf : Measurable f) (hf0 : ∀ e, 0 ≤ f e)
    (hfν : μ.map π = ν.withDensity fun e ↦ ENNReal.ofReal (f e))
    (hx : ∀ i, Measurable (x i)) (hb : ∀ i, Measurable (b i)) {c : ℝ} (hbc : ∀ i e, |b i e| ≤ c)
    (hsep : ∀ θ : ι → E₀ → ℝ, (∀ i, Measurable (θ i)) → (∀ i e, |θ i e| ≤ 1) →
      (∀ᵐ e ∂μ, -1 ≤ ∑ i, θ i (π e) * x i e) → Integrable (fun e ↦ ∑ i, θ i (π e) * x i e) μ ∧
        ∫ e, ∑ i, θ i (π e) * x i e ∂μ + ∫ e, ∑ i, θ i e * b i e ∂ν ≤ 0) :
    ∃ (Y : E₁ → ℝ) (z : E₀ → ℝ), Measurable Y ∧ Measurable z ∧ (∀ e, 0 < Y e) ∧
      (∀ e, 0 < z e ∧ z e ≤ 1) ∧ (∀ i e, |z (π e) * Y e * x i e| ≤ 1) ∧
      (∀ i, ∀ K : E₀ → ℝ, Measurable K → (∃ a, ∀ e, |K e| ≤ a) →
        ∫ e, K (π e) * (z (π e) * Y e * x i e) ∂μ + ∫ e, K e * (z e * b i e) ∂ν = 0) ∧
      ∀ K : E₀ → ℝ≥0∞, Measurable K →
        ∫⁻ e, K (π e) * ENNReal.ofReal (Y e) ∂μ ≤ 2 * ∫⁻ e, K (π e) ∂μ := by
  classical
  -- the three copies, "today" and the measure
  set q : E₁ ⊕ E₀ ⊕ E₀ → E₀ := Sum.elim π (Sum.elim id id)
  have hq : Measurable q := hπ.sumElim (measurable_id.sumElim measurable_id)
  set ρ : Measure (E₁ ⊕ E₀ ⊕ E₀) := μ.map Sum.inl
    + ((ν.map Sum.inl).map Sum.inr + ((μ.map π).map Sum.inr).map Sum.inr)
  have hl : Measurable (Sum.inl : E₁ → E₁ ⊕ E₀ ⊕ E₀) := measurable_inl
  have hr1 : Measurable fun e : E₀ ↦ (Sum.inr (Sum.inl e) : E₁ ⊕ E₀ ⊕ E₀) :=
    measurable_inr.comp measurable_inl
  have hr2 : Measurable fun e : E₀ ↦ (Sum.inr (Sum.inr e) : E₁ ⊕ E₀ ⊕ E₀) :=
    measurable_inr.comp measurable_inr
  have hρ : ρ = μ.map Sum.inl + (ν.map (fun e ↦ Sum.inr (Sum.inl e))
      + (μ.map π).map fun e ↦ Sum.inr (Sum.inr e)) := by
    simp only [ρ]
    rw [Measure.map_map measurable_inr measurable_inl,
      Measure.map_map measurable_inr measurable_inr]
    rfl
  have hae {p : E₁ ⊕ E₀ ⊕ E₀ → Prop} (hp : MeasurableSet {e | p e}) : (∀ᵐ e ∂ρ, p e) ↔
      (∀ᵐ e ∂μ, p (Sum.inl e)) ∧ (∀ᵐ e ∂ν, p (Sum.inr (Sum.inl e))) ∧
        ∀ᵐ e ∂μ, p (Sum.inr (Sum.inr (π e))) := by
    rw [hρ, ae_add_measure_iff, ae_add_measure_iff, ae_map_iff hl.aemeasurable hp,
      ae_map_iff hr1.aemeasurable hp, ae_map_iff hr2.aemeasurable hp,
      ae_map_iff hπ.aemeasurable (show MeasurableSet {e | p (Sum.inr (Sum.inr e))} from hr2 hp)]
  have hint {g : E₁ ⊕ E₀ ⊕ E₀ → ℝ} (hg : Measurable g) (hgi : Integrable g ρ) : ∫ e, g e ∂ρ
      = ∫ e, g (Sum.inl e) ∂μ + (∫ e, g (Sum.inr (Sum.inl e)) ∂ν
        + ∫ e, g (Sum.inr (Sum.inr (π e))) ∂μ) := by
    rw [hρ] at hgi ⊢
    rw [integral_add_measure hgi.left_of_add_measure hgi.right_of_add_measure,
      integral_add_measure hgi.right_of_add_measure.left_of_add_measure
        hgi.right_of_add_measure.right_of_add_measure,
      integral_map hl.aemeasurable hg.aestronglyMeasurable,
      integral_map hr1.aemeasurable hg.aestronglyMeasurable,
      integral_map hr2.aemeasurable hg.aestronglyMeasurable,
      integral_map (f := fun e ↦ g (Sum.inr (Sum.inr e))) hπ.aemeasurable
        (hg.comp hr2).aestronglyMeasurable]
  -- the increment, shrunk into the unit ball
  set X := increment f x b
  have hX : Measurable X := measurable_increment hf hx hb
  have hc0 (e : E₁ ⊕ E₀ ⊕ E₀) : 0 < (1 + ‖X e‖)⁻¹ := by positivity
  have hXs : Measurable fun e ↦ shrink (X e) := continuous_shrink.measurable.comp hX
  have hfi : Integrable f ν := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ e, ENNReal.ofReal (f e) ∂ν = μ univ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hfν,
        Measure.map_apply hπ MeasurableSet.univ, preimage_univ]
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hf0), h1]
    exact measure_lt_top _ _
  -- `∫ g f dν` is the integral of `g ∘ π` against `μ`
  have hfπ {g : E₀ → ℝ} (hg : Measurable g) : ∫ e, f e * g e ∂ν = ∫ e, g (π e) ∂μ := by
    rw [← integral_map (f := g) hπ.aemeasurable hg.aestronglyMeasurable, hfν,
      integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun e ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hf0 e), smul_eq_mul]
  have hinner (θ : EuclideanSpace ℝ (Option ι)) (e : E₁ ⊕ E₀ ⊕ E₀) :
      inner ℝ θ (X e) = X e none * θ none + ∑ i, X e (some i) * θ (some i) := by
    rw [PiLp.inner_apply, Fintype.sum_option]
    simp [mul_comm]
  -- there is no arbitrage
  obtain ⟨Z, hZm, hZ1, hZ0, -, hZ⟩ := exists_onePeriodWeight
    (m := MeasurableSpace.comap q inferInstance) hq.comap_le le_rfl (ν := ρ)
    hXs.stronglyMeasurable (fun θ hθ hθ0 ↦ by
      obtain ⟨θ', hθ', rfl⟩ := hθ.exists_eq_measurable_comp
      have hθm : Measurable θ' := hθ'.measurable
      set n : E₀ → ℝ := fun e ↦ (1 + ‖θ' e‖)⁻¹
      have hn (e : E₀) : 0 < n e := by positivity
      have hnm : Measurable n := (measurable_const.add hθm.norm).inv
      have hcoord (o : Option ι) : Measurable fun e ↦ θ' e o :=
        (measurable_pi_apply o).comp ((WithLp.measurable_ofLp 2 _).comp hθm)
      set t : Option ι → E₀ → ℝ := fun o e ↦ n e * θ' e o
      have ht (o : Option ι) : Measurable (t o) := hnm.mul (hcoord o)
      have ht1 (o : Option ι) (e : E₀) : |t o e| ≤ 1 := by
        simp only [t]
        rw [abs_mul, abs_of_pos (hn e), inv_mul_le_iff₀ (by positivity), mul_one]
        exact (PiLp.norm_apply_le (θ' e) o).trans (by linarith)
      have hsgn (e : E₁ ⊕ E₀ ⊕ E₀) : X e none * t none (q e) + ∑ i, X e (some i) * t (some i) (q e)
          = (n (q e) * (1 + ‖X e‖)) * inner ℝ (θ' (q e)) (shrink (X e)) := by
        rw [inner_shrink, hinner]
        have h1 : (1 + ‖X e‖) * (1 + ‖X e‖)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        have h2 : ∑ i, X e (some i) * t (some i) (q e)
            = n (q e) * ∑ i, X e (some i) * θ' (q e) (some i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [t]; ring
        rw [h2]
        simp only [t]
        linear_combination (-(n (q e) * (X e none * θ' (q e) none
          + ∑ i, X e (some i) * θ' (q e) (some i)))) * h1
      have hpos (e : E₁ ⊕ E₀ ⊕ E₀) : 0 < n (q e) * (1 + ‖X e‖) := mul_pos (hn _) (by positivity)
      have hgm : Measurable fun e ↦ inner ℝ (θ' (q e)) (shrink (X e)) :=
        (hθm.comp hq).inner hXs
      obtain ⟨a1, a2, a3⟩ := (hae (p := fun e ↦ 0 ≤ inner ℝ (θ' (q e)) (shrink (X e)))
        (measurableSet_le measurable_const hgm)).1 hθ0
      have b1 : ∀ᵐ e ∂μ, 0 ≤ t none (π e) + ∑ i, t (some i) (π e) * x i e := by
        filter_upwards [a1] with e he
        have h1 := (hsgn (Sum.inl e)).symm.le.trans' (mul_nonneg (hpos _).le he)
        simpa [X, increment, q, mul_comm] using h1
      have b2 : ∀ᵐ e ∂ν, 0 ≤ -2 * f e * t none e + ∑ i, t (some i) e * b i e := by
        filter_upwards [a2] with e he
        have h1 := (hsgn (Sum.inr (Sum.inl e))).symm.le.trans' (mul_nonneg (hpos _).le he)
        simpa [X, increment, q, mul_comm] using h1
      have b3 : ∀ᵐ e ∂μ, 0 ≤ t none (π e) := by
        filter_upwards [a3] with e he
        have h1 := (hsgn (Sum.inr (Sum.inr (π e)))).symm.le.trans' (mul_nonneg (hpos _).le he)
        simpa [X, increment, q, mul_comm] using h1
      obtain ⟨hi1, hle⟩ := hsep (fun i ↦ t (some i)) (fun i ↦ ht _) (fun i e ↦ ht1 _ e)
        (b1.mono fun e he ↦ by linarith [(abs_le.1 (ht1 none (π e))).2])
      have hs1 : Integrable (fun e ↦ t none (π e)) μ :=
        .of_bound ((ht none).comp hπ).aestronglyMeasurable 1 (.of_forall fun e ↦ ht1 none (π e))
      have hs2 : Integrable (fun e ↦ -2 * f e * t none e) ν :=
        (hfi.const_mul (-2)).mul_bdd (c := 1) (ht none).aestronglyMeasurable
          (.of_forall fun e ↦ ht1 none e)
      have hs3 : Integrable (fun e ↦ ∑ i, t (some i) e * b i e) ν :=
        integrable_finsetSum _ fun i _ ↦ Integrable.of_bound
          ((ht _).mul (hb i)).aestronglyMeasurable c (.of_forall fun e ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (ht1 _ e) (hbc i e) (abs_nonneg _) zero_le_one).trans_eq (one_mul c))
      have e2 : ∫ e, -2 * f e * t none e ∂ν = -2 * ∫ e, t none (π e) ∂μ := by
        rw [← hfπ (ht none), ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun e ↦ by ring)
      have c1 := integral_nonneg_of_ae b1
      have c2 := integral_nonneg_of_ae b2
      have c3 := integral_nonneg_of_ae b3
      have d1 := integral_add hs1 hi1
      have d2 := integral_add hs2 hs3
      rw [e2] at d2
      have z1 := (integral_eq_zero_iff_of_nonneg_ae b1 (hs1.add hi1)).1 (by linarith)
      have z2 := (integral_eq_zero_iff_of_nonneg_ae b2 (hs2.add hs3)).1 (by linarith)
      have z3 := (integral_eq_zero_iff_of_nonneg_ae b3 hs1).1 (by linarith)
      refine (hae (p := fun e ↦ inner ℝ (θ' (q e)) (shrink (X e)) = 0)
        (measurableSet_eq_fun hgm measurable_const)).2 ⟨?_, ?_, ?_⟩
      · filter_upwards [z1] with e he
        refine (mul_eq_zero.1 ((hsgn (Sum.inl e)).symm.trans ?_)).resolve_left (hpos _).ne'
        simpa [X, increment, q, mul_comm] using he
      · filter_upwards [z2] with e he
        refine (mul_eq_zero.1 ((hsgn (Sum.inr (Sum.inl e))).symm.trans ?_)).resolve_left
          (hpos _).ne'
        simpa [X, increment, q, mul_comm] using he
      · filter_upwards [z3] with e he
        refine (mul_eq_zero.1 ((hsgn (Sum.inr (Sum.inr (π e)))).symm.trans ?_)).resolve_left
          (hpos _).ne'
        simpa [X, increment, q, mul_comm] using he)
  -- the weight for the increments themselves
  set W : E₁ ⊕ E₀ ⊕ E₀ → ℝ := fun e ↦ Z e * (1 + ‖X e‖)⁻¹
  have hWm : Measurable W := hZm.measurable.mul (measurable_const.add hX.norm).inv
  have hW0 (e : E₁ ⊕ E₀ ⊕ E₀) : 0 < W e := mul_pos (hZ0 e) (hc0 e)
  have hW1 (e : E₁ ⊕ E₀ ⊕ E₀) : W e ≤ 1 := (mul_le_mul (hZ1 e).2
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))) (hc0 e).le
      zero_le_one).trans_eq (one_mul 1)
  have hWX (e : E₁ ⊕ E₀ ⊕ E₀) (o : Option ι) : |W e * X e o| ≤ 1 := by
    have h1 : W e * X e o = Z e * (shrink (X e)) o := by
      simp only [W, shrink, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1, abs_mul, abs_of_pos (hZ0 e)]
    exact (mul_le_mul (hZ1 e).2 ((PiLp.norm_apply_le (shrink (X e)) o).trans (norm_shrink_le _))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hXo (o : Option ι) : Measurable fun e ↦ X e o :=
    (measurable_pi_apply o).comp ((WithLp.measurable_ofLp 2 _).comp hX)
  have hfair (o : Option ι) {K : E₀ → ℝ} (hK : Measurable K) {a : ℝ} (ha : ∀ e, |K e| ≤ a) :
      ∫ e, K (π e) * (W (Sum.inl e) * X (Sum.inl e) o) ∂μ
        + (∫ e, K e * (W (Sum.inr (Sum.inl e)) * X (Sum.inr (Sum.inl e)) o) ∂ν
          + ∫ e, K (π e) * (W (Sum.inr (Sum.inr (π e))) * X (Sum.inr (Sum.inr (π e))) o) ∂μ)
        = 0 := by
    have hm1 : Measurable fun e ↦ K (q e) * (W e * X e o) :=
      (hK.comp hq).mul (hWm.mul (hXo o))
    have hi : Integrable (fun e ↦ K (q e) * (W e * X e o)) ρ :=
      Integrable.of_bound hm1.aestronglyMeasurable (a * 1) (.of_forall fun e ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (ha _) (hWX e o) (abs_nonneg _) ((abs_nonneg _).trans (ha (q e))))
    refine (hint hm1 hi).symm.trans ?_
    have hKq : Measurable[MeasurableSpace.comap q inferInstance] fun e ↦ K (q e) :=
      hK.comp (comap_measurable q)
    have h1 := hZ (fun e ↦ K (q e)) hKq.stronglyMeasurable ⟨a, fun e ↦ ha (q e)⟩
    have hi2 : Integrable (fun e ↦ K (q e) • (Z e • shrink (X e))) ρ := by
      refine Integrable.of_bound ((hK.comp hq).smul (hZm.measurable.smul hXs)).aestronglyMeasurable
        (a * 1) (.of_forall fun e ↦ ?_)
      rw [norm_smul, norm_smul]
      refine mul_le_mul (ha _) ?_ (by positivity) ((abs_nonneg _).trans (ha (q e)))
      rw [Real.norm_eq_abs, abs_of_pos (hZ0 e)]
      exact (mul_le_mul (hZ1 e).2 (norm_shrink_le _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have h2 :=
      (EuclideanSpace.proj o : EuclideanSpace ℝ (Option ι) →L[ℝ] ℝ).integral_comp_comm hi2
    rw [h1, map_zero] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun e ↦ ?_)
    simp only [W, shrink, map_smul, smul_eq_mul]
    change _ = K (q e) * (Z e * ((1 + ‖X e‖)⁻¹ * X e o))
    ring
  have hπ0 (e : E₀) : W (Sum.inr (Sum.inl e)) ≠ 0 := (hW0 _).ne'
  refine ⟨fun e ↦ W (Sum.inl e) / W (Sum.inr (Sum.inl (π e))), fun e ↦ W (Sum.inr (Sum.inl e)),
    (hWm.comp hl).div ((hWm.comp hr1).comp hπ), hWm.comp hr1, fun e ↦ div_pos (hW0 _) (hW0 _),
    fun e ↦ ⟨hW0 _, hW1 _⟩, fun i e ↦ ?_, fun i K hK ⟨a, ha⟩ ↦ ?_, fun K hK ↦ ?_⟩
  · beta_reduce
    rw [mul_div_cancel₀ _ (hπ0 _)]
    exact hWX (Sum.inl e) (some i)
  · have h1 := hfair (some i) hK ha
    simp only [mul_div_cancel₀ _ (hπ0 _)]
    simpa [X, increment] using h1
  · -- the bound for sets
    have hb1 : Measurable fun e ↦ ENNReal.ofReal (W (Sum.inl e)) := (hWm.comp hl).ennreal_ofReal
    have hb2 : Measurable fun e ↦ ENNReal.ofReal (W (Sum.inr (Sum.inl (π e)))) :=
      ((hWm.comp hr1).comp hπ).ennreal_ofReal
    have hle : (μ.withDensity fun e ↦ ENNReal.ofReal (W (Sum.inl e))).map π
        ≤ (2 : ℝ≥0∞) •
          (μ.withDensity fun e ↦ ENNReal.ofReal (W (Sum.inr (Sum.inl (π e))))).map π := by
      refine Measure.le_iff.2 fun S hS ↦ ?_
      have hSm : MeasurableSet (π ⁻¹' S) := hπ hS
      rw [smul_apply, Measure.map_apply hπ hS, Measure.map_apply hπ hS,
        withDensity_apply _ hSm, withDensity_apply _ hSm]
      have hK : Measurable (S.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hS
      have hK1 (e : E₀) : |S.indicator (fun _ ↦ (1 : ℝ)) e| ≤ 1 := by
        by_cases he : e ∈ S <;> simp [he]
      have h1 := hfair none hK hK1
      have hI (g : E₁ → ℝ) : ∫ e, S.indicator (fun _ ↦ (1 : ℝ)) (π e) * g e ∂μ
          = ∫ e in π ⁻¹' S, g e ∂μ := by
        rw [← integral_indicator hSm]
        refine integral_congr_ae (.of_forall fun e ↦ ?_)
        by_cases he : π e ∈ S <;> simp [he, indicator]
      have h2 : ∫ e, S.indicator (fun _ ↦ (1 : ℝ)) e
          * (W (Sum.inr (Sum.inl e)) * X (Sum.inr (Sum.inl e)) none) ∂ν
          = -2 * ∫ e in π ⁻¹' S, W (Sum.inr (Sum.inl (π e))) ∂μ := by
        rw [← hI]
        refine Eq.trans ?_ (congrArg (-2 * ·) (hfπ (hK.mul (hWm.comp hr1))))
        beta_reduce
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun e ↦ ?_)
        simp [X, increment]
        ring
      rw [h2, hI, hI] at h1
      have h3 : 0 ≤ ∫ e in π ⁻¹' S,
          W (Sum.inr (Sum.inr (π e))) * X (Sum.inr (Sum.inr (π e))) none ∂μ :=
        integral_nonneg fun e ↦ by simpa [X, increment] using (hW0 (Sum.inr (Sum.inr (π e)))).le
      have h4 : ∫ e in π ⁻¹' S, W (Sum.inl e) * X (Sum.inl e) none ∂μ
          = ∫ e in π ⁻¹' S, W (Sum.inl e) ∂μ := by simp [X, increment]
      have hbd {g : E₁ → E₁ ⊕ E₀ ⊕ E₀} (hg : Measurable g) :
          Integrable (fun e ↦ W (g e)) (μ.restrict (π ⁻¹' S)) :=
        Integrable.of_bound (hWm.comp hg).aestronglyMeasurable 1 (.of_forall fun e ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (hW0 _)]
          exact hW1 _)
      rw [← ofReal_integral_eq_lintegral_ofReal (hbd hl) (.of_forall fun e ↦ (hW0 _).le),
        ← ofReal_integral_eq_lintegral_ofReal
          (f := fun e ↦ W (Sum.inr (Sum.inl (π e)))) (hbd (hr1.comp hπ))
          (.of_forall fun e ↦ (hW0 _).le),
        smul_eq_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h4] at h1
      linarith
    -- from sets to functions
    have hWr : Measurable fun e ↦ ENNReal.ofReal (W (Sum.inr (Sum.inl e))) :=
      (hWm.comp hr1).ennreal_ofReal
    have hG : Measurable fun e ↦ K e / ENNReal.ofReal (W (Sum.inr (Sum.inl e))) := hK.div hWr
    have hne (e : E₀) : ENNReal.ofReal (W (Sum.inr (Sum.inl e))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (hW0 _)).ne'
    have h1 := lintegral_mono' hle (le_refl fun e ↦ K e / ENNReal.ofReal (W (Sum.inr (Sum.inl e))))
    rw [lintegral_smul_measure, lintegral_map hG hπ, lintegral_map hG hπ] at h1
    have h2 := lintegral_withDensity_eq_lintegral_mul μ hb1 (hG.comp hπ)
    have h3 := lintegral_withDensity_eq_lintegral_mul μ hb2 (hG.comp hπ)
    simp only [Function.comp_apply] at h2 h3
    rw [h2, h3] at h1
    refine (lintegral_congr fun e ↦ ?_).trans_le (h1.trans_eq ?_)
    · simp only [Pi.mul_apply, Function.comp_apply]
      rw [ENNReal.ofReal_div_of_pos (hW0 _), ← mul_div_assoc, ← mul_div_assoc, mul_comm]
    · rw [smul_eq_mul]
      congr 1
      refine lintegral_congr fun e ↦ ?_
      simp only [Pi.mul_apply, Function.comp_apply]
      exact ENNReal.mul_div_cancel (hne _) ENNReal.ofReal_ne_top

end Market

end MathFinLib
