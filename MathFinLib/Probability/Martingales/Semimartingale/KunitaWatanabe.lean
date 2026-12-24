/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.CondExpAgree
public import MathFinLib.Probability.Analysis.Pythagoras
public import MathFinLib.Probability.Discrete.L2MartingaleConvergence
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.PredictableBracketIntegral
public import MathFinLib.Probability.Martingales.Semimartingale.VectorIntegralClosed

/-!
# The decomposition of Galtchouk, Kunita and Watanabe

Let `S¹, …, Sᵈ` be locally square-integrable local martingales and `V` a square-integrable
martingale. Then `V t = V 0 + ∫₀ᵗ H dS + L t`, where the vector integral `Y = ∫ H dS` is a
square-integrable martingale and `L` is a square-integrable martingale whose products `L Sⁱ` are
local martingales (`exists_isKunitaWatanabeDecomposition`). Jumps are allowed. The processes `Y` and
`L` are unique, and for one integrator `M` the integrand is `d⟨V, M⟩ / d⟨M⟩`.

The proof is a projection in the Hilbert space `L²`: the variables `y ∈ L²` for which the martingale
`E[y | 𝓕 t]` is an integral against `S` form a closed subspace (`isClosed_integralSpace`). A Cauchy
sequence of such variables gives, by Doob's inequality, a Cauchy sequence of integrals in the
semimartingale topology, and the integrals are complete there. Since this is true for vectors,
nothing has to be assumed about the brackets of the `Sⁱ`.

In finance `S` is the price under a martingale measure, `V` the value of a claim and `H` the hedge
with the smallest mean square error; `L` is the risk which trading cannot remove
(`IsKunitaWatanabeDecomposition.integral_sq_sub_eq`).

"Square integrable" is bounded in `L²` over the whole time axis, as in `IsSquareIntegrable`. For a
claim due at `T` one takes the martingale stopped at `T`.

## Main definitions

* `integralSpace`: the variables in `L²` whose martingales are integrals against `S`.
* `IsKunitaWatanabeDecomposition`: the decomposition.

## Main results

* `lintegral_supUpTo_simpleInt_sq_le`: an `L²` bound for elementary integrals.
* `isClosed_integralSpace`: the integrals form a closed subspace of `L²`.
* `exists_memLp_ae_eq_condExp`: a square-integrable martingale has a final value in `L²`.
* `isSquareIntegrable_of_ae_eq_condExp`, `exists_isSquareIntegrable_ae_eq_condExp`: the martingale
  of a variable in `L²`.
* `IsCadlagIncreasing.ae_eq_of_forall_integral_eq`: densities along a path are unique.
* `exists_isKunitaWatanabeDecomposition`: existence.
* `IsVectorIntegral.isLocalMartingale_mul`, `IsKunitaWatanabeDecomposition.martingale_mul`:
  orthogonality to `S` is orthogonality to the integrals.
* `IsKunitaWatanabeDecomposition.ae_eq_of_isKunitaWatanabeDecomposition`: uniqueness.
* `IsKunitaWatanabeDecomposition.isVectorIntegral_bracket`: `⟨V, Sʲ⟩ = ∑ᵢ ∫ Hⁱ d⟨Sⁱ, Sʲ⟩`.
* `IsKunitaWatanabeDecomposition.forall_eq_integral_iff`,
  `exists_isKunitaWatanabeDecomposition_iff`: `ξ = d⟨V, M⟩ / d⟨M⟩` for one integrator.
* `IsKunitaWatanabeDecomposition.iSup_lintegral_sq_lt_top`: `E ∫ ξ² d⟨M⟩ < ∞`.
* `IsKunitaWatanabeDecomposition.integral_sq_sub_eq`,
  `IsKunitaWatanabeDecomposition.integral_sq_le`:
  the least squares property.

## References

* [H. Kunita and S. Watanabe, *On square integrable martingales*][KunitaWatanabe1967]
* [L. Galtchouk, *Représentation des martingales engendrées par un processus à accroissements
  indépendants*][Galtchouk1976]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], section IV.3
* [H. Föllmer and D. Sondermann, *Hedging of non-redundant contingent
  claims*][FollmerSondermann1986]

## Tags

Kunita-Watanabe decomposition, Galtchouk-Kunita-Watanabe decomposition, orthogonal martingales,
stable subspace, predictable bracket, quadratic hedging, MSC 60G44, MSC 60H05, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology InnerProductSpace

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B D L M N V Y Y' Z : ℝ≥0 → Ω → ℝ} {K : ℝ≥0 × Ω → ℝ}
  {S : ι → ℝ≥0 → Ω → ℝ} {H G : ι → ℝ≥0 × Ω → ℝ}

/-! ### Square-integrable integrals form a closed space -/

section Space

variable [IsFiniteMeasure P]

variable [𝓕.IsComplete P]

/-- **Elementary integrals of a square-integrable martingale**:
`E sup_{t ≤ T} (V • D)_t² ≤ 4 E D_T²` for a simple `V` with `|V| ≤ 1` and a càdlàg martingale `D`
from `0` with values in `L²`, for a finite measure and a complete filtration. -/
theorem lintegral_supUpTo_simpleInt_sq_le (hD : Martingale D 𝓕 P) (hDc : ∀ ω, IsCadlag (D · ω))
    (h2 : ∀ t, MemLp (D t) 2 P) (h0 : ∀ᵐ ω ∂P, D 0 ω = 0) (V : SimpleProcess ℝ 𝓕)
    (hV : ∀ t ω, |V t ω| ≤ 1) (T : ℝ≥0) :
    ∫⁻ ω, supUpTo T (simpleInt V D) ω ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖D T ω‖ₑ ^ 2 ∂P := by
  have hDl : IsLocalMartingale D 𝓕 P := Locally.of_prop ⟨hD, hDc⟩
  have hDi := isIntegrator_of_isLocalMartingale hDl hD.stronglyAdapted hDc
  have hI := hDi.isIntegralOperator_stochInt
  obtain ⟨A, hA, h⟩ := exists_isCadlagIncreasing_covariation_self hI hD.stronglyAdapted hDc
  have hAD (T : ℝ≥0) : ∫⁻ ω, ENNReal.ofReal (A T ω) ∂P = ∫⁻ ω, ‖D T ω‖ₑ ^ 2 ∂P :=
    (lintegral_sq_eq_of_martingale hDl h0 hA (isLocalMartingale_sq_sub hDl hD.stronglyAdapted hDc
      h0 hI hA h) hD (fun ω ↦ (hDc ω).isRightContinuous) T).symm
  have hZ : IsVectorIntegral 𝓕 P (fun _ : Unit ↦ D) (fun _ ↦ uncurry ⇑V) (simpleInt V D) := by
    simpa using isVectorIntegral_simple (P := P) (S := fun _ : Unit ↦ D) (fun _ ↦ hDi) fun _ ↦ V
  have hle (T : ℝ≥0) : ∫⁻ ω, ∫⁻ s, ‖uncurry (⇑V) (s, ω)‖ₑ ^ 2 ∂hA.pathMeasure T ω ∂P
      ≤ ∫⁻ ω, ‖D T ω‖ₑ ^ 2 ∂P := by
    rw [← hAD]
    refine lintegral_mono fun ω ↦ ?_
    rw [← hA.pathMeasure_univ, ← lintegral_one]
    refine lintegral_mono fun s ↦ ?_
    rw [uncurry_apply_pair, Real.eNorm_eq_ofReal_abs]
    exact pow_le_one₀ zero_le (ENNReal.ofReal_le_one.2 (hV s ω))
  have hm := (hZ.martingale_of_lintegral_ne_top (isSigmaMartingale_of_isLocalMartingale hDl
    hD.stronglyAdapted hDc) hI hA h fun T ↦ ne_top_of_le_ne_top
      ((memLp_two_iff_lintegral (h2 T).aestronglyMeasurable).1 (h2 T)) (hle T)).1
  refine (lintegral_supUpTo_sq_le_of_martingale hm
    (fun ω ↦ (hZ.cadlag ω).isRightContinuous) T).trans ?_
  rw [hZ.lintegral_sq_eq_of_martingale hI hA h hm]
  exact mul_le_mul_right (hle T) 4

variable (P) in
/-- The random variables `y` in `L²` for which the martingale `E[y | 𝓕 t]` is a stochastic integral
`∫ H dS`. -/
def integralSpace (hS : ∀ i, IsIntegrator 𝓕 P (S i)) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {y | ∃ H Y, IsVectorIntegral 𝓕 P S H Y ∧ ∀ t, Y t =ᵐ[P] P[y | 𝓕 t]}
  zero_mem' := by
    refine ⟨_, _, isVectorIntegral_simple hS 0, fun t ↦ ?_⟩
    have h1 := condExp_congr_ae (m := 𝓕 t) (Lp.coeFn_zero ℝ 2 P)
    rw [condExp_zero] at h1
    filter_upwards [h1] with ω h1
    rw [h1]
    simp [simpleInt]
  add_mem' := by
    rintro y z ⟨H, Y, hY, hy⟩ ⟨G, Z, hZ, hz⟩
    refine ⟨H + (1 : ℝ) • G, Y + (1 : ℝ) • Z, hY.add_smul hZ 1, fun t ↦ ?_⟩
    have h1 := condExp_congr_ae (m := 𝓕 t) (Lp.coeFn_add y z)
    have h2 := condExp_add (μ := P) (m := 𝓕 t) ((Lp.memLp y).integrable one_le_two)
      ((Lp.memLp z).integrable one_le_two)
    filter_upwards [h1, h2, hy t, hz t] with ω h1 h2 h3 h4
    rw [h1, h2]
    simp [h3, h4]
  smul_mem' := by
    rintro c y ⟨H, Y, hY, hy⟩
    obtain ⟨G, hZ⟩ := hY.exists_smul c
    refine ⟨G, _, hZ, fun t ↦ ?_⟩
    have h1 := condExp_congr_ae (m := 𝓕 t) (Lp.coeFn_smul c y)
    have h2 := condExp_smul (μ := P) (m := 𝓕 t) c y
    filter_upwards [h1, h2, hy t] with ω h1 h2 h3
    rw [h1, h2]
    simp [h3]

/-- **Square-integrable integrals form a closed subspace of `L²`**, for finitely many
semimartingales `S¹, …, Sᵈ`, a finite measure and a complete filtration. -/
theorem isClosed_integralSpace (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    IsClosed (integralSpace P hS : Set (Lp ℝ 2 P)) := by
  refine IsSeqClosed.isClosed fun y y₀ hy hlim ↦ ?_
  choose H Y hY hYe using hy
  have hm (n : ℕ) : Martingale (Y n) 𝓕 P :=
    (martingale_condExp (y n) 𝓕 P).congr_ae (hY n).adapted fun t ↦ (hYe n t).symm
  -- the values are Cauchy in `L²`, uniformly in time
  have hD (k l : ℕ) (T : ℝ≥0) :
      ∫⁻ ω, ‖(Y k - Y l) T ω‖ₑ ^ 2 ∂P ≤ ‖y k - y l‖ₑ ^ 2 := by
    have e : (Y k - Y l) T =ᵐ[P] P[y k - y l | 𝓕 T] := by
      filter_upwards [hYe k T, hYe l T, condExp_sub (μ := P) (m := 𝓕 T)
        ((Lp.memLp (y k)).integrable one_le_two) ((Lp.memLp (y l)).integrable one_le_two)]
        with ω h1 h2 h3
      rw [h3]
      simp [h1, h2]
    have h2 : eLpNorm ((Y k - Y l) T) 2 P ^ 2 = ∫⁻ ω, ‖(Y k - Y l) T ω‖ₑ ^ 2 ∂P := by
      simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
        (((hm k).sub (hm l)).integrable T).1
    rw [← h2, eLpNorm_congr_ae e, Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub (y k) (y l))]
    gcongr
    exact eLpNorm_condExp_le_eLpNorm _ one_le_two
  have h2 (k l : ℕ) (T : ℝ≥0) : MemLp ((Y k - Y l) T) 2 P :=
    (memLp_two_iff_lintegral (((hm k).sub (hm l)).integrable T).1).2
      (ne_top_of_le_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (hD k l T))
  have hcauchy (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      emerySup 𝓕 P T ε (Y m - Y n) ≤ ε := by
    set a : ℝ≥0∞ := min ε 1 with ha
    have ha0 : a ≠ 0 := (lt_min hε one_pos).ne'
    have ha1 : a ≤ 1 := min_le_right _ _
    have hat : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hlim.cauchySeq (a ^ 2 / 2)
      (ENNReal.half_pos (pow_ne_zero 2 ha0))
    refine ⟨N, fun k hk l hl ↦ (emerySup_anti T (min_le_left ε 1) _).trans
      ((emerySup_le_iff.2 fun V hV ↦ ?_).trans (min_le_left ε 1))⟩
    have h1 := lintegral_supUpTo_simpleInt_sq_le ((hm k).sub (hm l))
      (fun ω ↦ ((hY k).cadlag ω).sub ((hY l).cadlag ω)) (h2 k l) (by
        filter_upwards [(hY k).zero_ae_eq, (hY l).zero_ae_eq] with ω h1 h2
        simp [h1, h2]) V hV T
    have h3 : ‖y k - y l‖ₑ ≤ a ^ 2 / 2 := by
      rw [← eDist_eq_eNorm_sub]
      exact (hN k hk l hl).le
    have hsup : AEMeasurable (fun ω ↦ supUpTo T (simpleInt V (Y k - Y l)) ω ^ 2) P :=
      (measurable_supUpTo (stronglyAdapted_simpleInt V ((hm k).sub (hm l)).stronglyAdapted)
        (fun ω ↦ (isCadlag_simpleInt V
          (((hY k).cadlag ω).sub ((hY l).cadlag ω))).isRightContinuous) T).mono (𝓕.le T) le_rfl
        |>.pow_const 2 |>.aemeasurable
    calc P {ω | a ≤ supUpTo T (simpleInt V (Y k - Y l)) ω}
        ≤ P {ω | a ^ 2 ≤ supUpTo T (simpleInt V (Y k - Y l)) ω ^ 2} :=
          measure_mono fun ω hω ↦ pow_le_pow_left' hω 2
      _ ≤ (4 * (a ^ 2 / 2) ^ 2) / a ^ 2 := by
          refine (meas_ge_le_lintegral_div hsup (pow_ne_zero 2 ha0)
            (ENNReal.pow_ne_top hat)).trans ?_
          gcongr
          refine h1.trans (mul_le_mul_right ((hD k l T).trans ?_) 4)
          gcongr
      _ = a ^ 2 := by
          have h4 : 4 * (a ^ 2 / 2) ^ 2 = a ^ 2 * a ^ 2 := by
            rw [ENNReal.div_eq_inv_mul, mul_pow, ← mul_assoc,
              show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul, sq (a ^ 2)]
          rw [h4, ENNReal.mul_div_cancel_right (pow_ne_zero 2 ha0) (ENNReal.pow_ne_top hat)]
      _ ≤ a := by
          rw [sq]
          exact mul_le_of_le_one_left zero_le ha1
  obtain ⟨G, Z, hZ, hYZ⟩ := exists_isVectorIntegral_tendstoEmery_of_cauchy
    (fun n ↦ ⟨H n, hY n⟩) hcauchy
  refine ⟨G, Z, hZ, fun t ↦ ?_⟩
  -- both limits hold in measure
  have h3 : TendstoInMeasure P (fun n ↦ Y n t) atTop (Z t) := fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hYZ.tendstoUcp t ε hε)
      (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ le_trans
        (show ε ≤ ‖(Y n - Z) t ω‖ₑ by simpa [eDist_eq_eNorm_sub] using hω)
        (enorm_le_supUpTo _ le_rfl ω)
  refine tendstoInMeasure_ae_unique h3 (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_)
  have h4 := tendsto_iff_edist_tendsto_0.1 hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
    fun n ↦ ?_
  have e : Y n t - P[y₀ | 𝓕 t] =ᵐ[P] P[y n - y₀ | 𝓕 t] := by
    filter_upwards [hYe n t, condExp_sub (μ := P) (m := 𝓕 t)
      ((Lp.memLp (y n)).integrable one_le_two) ((Lp.memLp y₀).integrable one_le_two)]
      with ω h1 h3
    rw [h3]
    simp [h1]
  rw [eDist_eq_eNorm_sub, Lp.eNorm_def, eLpNorm_congr_ae e, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  exact eLpNorm_condExp_le_eLpNorm _ one_le_two

end Space

/-! ### Densities along a path -/

/-- Two integrands along the path of an increasing process whose integrals over `[0, T]` are finite
and agree for all `T` are equal almost everywhere along the path. -/
theorem IsCadlagIncreasing.ae_eq_of_forall_integral_eq (hB : IsCadlagIncreasing 𝓕 B) {ω : Ω}
    {f g : ℝ≥0 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : ∀ T, ∫⁻ s, ‖f s‖ₑ ∂hB.pathMeasure T ω ≠ ∞)
    (hgi : ∀ T, ∫⁻ s, ‖g s‖ₑ ∂hB.pathMeasure T ω ≠ ∞)
    (h : ∀ T, ∫ s, f s ∂hB.pathMeasure T ω = ∫ s, g s ∂hB.pathMeasure T ω) (T : ℝ≥0) :
    f =ᵐ[hB.pathMeasure T ω] g := by
  have hi {f : ℝ≥0 → ℝ} (hf : Measurable f) (hfi : ∀ T, ∫⁻ s, ‖f s‖ₑ ∂hB.pathMeasure T ω ≠ ∞)
      (T : ℝ≥0) : Integrable f (hB.pathMeasure T ω) := ⟨hf.aestronglyMeasurable, (hfi T).lt_top⟩
  set u := fun s ↦ f s - g s with hu
  have hum : Measurable u := hf.sub hg
  have hui (T : ℝ≥0) : Integrable u (hB.pathMeasure T ω) := (hi hf hfi T).sub (hi hg hgi T)
  have h0 (T : ℝ≥0) : ∫ s, u s ∂hB.pathMeasure T ω = 0 := by
    rw [integral_sub (hi hf hfi T) (hi hg hgi T), h T, sub_self]
  have hfin (T : ℝ≥0) : ∫⁻ s, ENNReal.ofReal (u s) ∂hB.pathMeasure T ω ≠ ∞ :=
    ne_top_of_le_ne_top (hui T).2.ne (lintegral_mono fun s ↦ Real.ofReal_le_eNorm _)
  have hfin' (T : ℝ≥0) : ∫⁻ s, ENNReal.ofReal (-u s) ∂hB.pathMeasure T ω ≠ ∞ :=
    ne_top_of_le_ne_top (hui T).neg.2.ne (lintegral_mono fun s ↦ Real.ofReal_le_eNorm _)
  have hIic (a : ℝ≥0) : ∫⁻ s in Iic a, ENNReal.ofReal (u s) ∂hB.pathMeasure T ω
      = ∫⁻ s in Iic a, ENNReal.ofReal (-u s) ∂hB.pathMeasure T ω := by
    have h1 := h0 (min a T)
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hui _), sub_eq_zero,
      ENNReal.toReal_eq_toReal_iff' (hfin _) (hfin' _)] at h1
    have h2 : (hB.pathMeasure T ω).restrict (Iic a) = hB.pathMeasure (min a T) ω := by
      refine Measure.ext_of_Iic _ _ fun x ↦ ?_
      rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, hB.pathMeasure_Iic,
        hB.pathMeasure_Iic, min_assoc]
    rw [h2, h1]
  have h3 : (hB.pathMeasure T ω).withDensity (fun s ↦ ENNReal.ofReal (u s))
      = (hB.pathMeasure T ω).withDensity fun s ↦ ENNReal.ofReal (-u s) := by
    have := isFiniteMeasure_withDensity (hfin T)
    refine Measure.ext_of_Iic _ _ fun a ↦ ?_
    rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic, hIic]
  filter_upwards [(withDensity_eq_iff hum.ennreal_ofReal.aemeasurable
    hum.neg.ennreal_ofReal.aemeasurable (hfin T)).1 h3] with s h4
  change ENNReal.ofReal (u s) = ENNReal.ofReal (-u s) at h4
  rcases le_total 0 (u s) with h5 | h5
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h5), ENNReal.ofReal_eq_zero] at h4
    exact sub_eq_zero.1 (le_antisymm h4 h5)
  · rw [ENNReal.ofReal_of_nonpos h5, eq_comm, ENNReal.ofReal_eq_zero] at h4
    exact sub_eq_zero.1 (le_antisymm h5 (neg_nonpos.1 h4))

/-! ### The decomposition -/

section Decomposition

variable [IsFiniteMeasure P]

/-- **A square-integrable martingale has a final value in `L²`**: it is the process of conditional
expectations of a variable in `L²`. The measure is finite. BrownianMotion states this for its
`limitProcess`, and its proof there is not complete yet. -/
theorem exists_memLp_ae_eq_condExp (hV : IsSquareIntegrable V 𝓕 P) :
    ∃ v : Ω → ℝ, MemLp v 2 P ∧ ∀ t, V t =ᵐ[P] P[v | 𝓕 t] := by
  let 𝓖 : Filtration ℕ mΩ :=
    ⟨fun n ↦ 𝓕 n, fun _ _ h ↦ 𝓕.mono (Nat.cast_le.2 h), fun n ↦ 𝓕.le n⟩
  have hm : Martingale (fun n : ℕ ↦ V n) 𝓖 P :=
    ⟨fun n ↦ hV.martingale.stronglyAdapted n, fun _ _ h ↦ hV.martingale.2 _ _ (Nat.cast_le.2 h)⟩
  have hle (n : ℕ) : eLpNorm (V n) 2 P ≤ (⨆ t, eLpNorm (V t) 2 P).toNNReal := by
    rw [ENNReal.coe_toNNReal hV.bounded.ne]
    exact le_iSup (fun t ↦ eLpNorm (V t) 2 P) (n : ℝ≥0)
  set v := 𝓖.limitProcess (fun n : ℕ ↦ V n) P with hv
  have h2 : MemLp v 2 P :=
    Filtration.memLp_limitProcess_of_eLpNorm_bdd (fun n ↦ (hV.memLp_two n).aestronglyMeasurable)
      ((iSup_le hle).trans_lt ENNReal.coe_lt_top)
  have h1 : Tendsto (fun n : ℕ ↦ eLpNorm (V n - v) 1 P) atTop (𝓝 0) := by
    have h3 := (martingale_ae_tendsto_and_eLpNorm_two_tendsto hm hle).2
    have h4 := ENNReal.Tendsto.mul_const (b := P univ ^ (1 / (1 : ℝ≥0∞).toReal
      - 1 / (2 : ℝ≥0∞).toReal)) h3 (.inr (ENNReal.rpow_ne_top_of_nonneg
        (by norm_num) (measure_ne_top P _)))
    rw [zero_mul] at h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        ((hV.memLp_two n).aestronglyMeasurable.sub h2.aestronglyMeasurable)
  refine ⟨v, h2, fun t ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have h5 := hm.eq_condExp_of_tendsto_eLpNorm (h2.integrable one_le_two) h1 n
  exact ((hV.martingale.2 t n hn).symm.trans (condExp_congr_ae h5)).trans
    (condExp_condExp_of_le (𝓕.mono hn) (𝓕.le n))

/-- **An adapted càdlàg version of the conditional expectations of a variable in `L²` is a
square-integrable martingale**, for every linearly ordered set of times and values in a Banach
space. The measure is finite. -/
theorem isSquareIntegrable_of_ae_eq_condExp {κ E : Type*} [LinearOrder κ] [TopologicalSpace κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {𝓖 : Filtration κ mΩ}
    {X : κ → Ω → E} {y : Ω → E} (hy : MemLp y 2 P) (ha : StronglyAdapted 𝓖 X)
    (hc : ∀ ω, IsCadlag (X · ω)) (h : ∀ t, X t =ᵐ[P] P[y | 𝓖 t]) : IsSquareIntegrable X 𝓖 P where
  martingale := (martingale_condExp y 𝓖 P).congr_ae ha fun t ↦ (h t).symm
  cadlag := hc
  bounded := (iSup_le fun t ↦ (eLpNorm_congr_ae (h t)).trans_le
    (eLpNorm_condExp_le_eLpNorm y one_le_two)).trans_lt hy

/-- **Every variable in `L²` is the final value of a square-integrable martingale**: the process
`E[y | 𝓕 t]` has a version which is a square-integrable martingale with càdlàg paths. The measure is
finite and the filtration complete and right-continuous. -/
theorem exists_isSquareIntegrable_ae_eq_condExp [𝓕.IsComplete P] [𝓕.IsRightContinuous] {y : Ω → ℝ}
    (hy : MemLp y 2 P) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsSquareIntegrable V 𝓕 P ∧ ∀ t, V t =ᵐ[P] P[y | 𝓕 t] := by
  have h := martingale_condExp y 𝓕 P
  exact ⟨_, isSquareIntegrable_of_ae_eq_condExp hy
    (stronglyAdapted_cadlagModifReal h.isRealQuasimartingale) isCadlag_cadlagModifReal
    h.cadlagModifReal_ae_eq, h.cadlagModifReal_ae_eq⟩

/-- A **decomposition of Galtchouk, Kunita and Watanabe** of the process `V` with respect to
`S¹, …, Sᵈ`: `V t = V 0 + ∫₀ᵗ H dS + L t`, where the integral `Y = ∫ H dS` and `L` are
square-integrable martingales and `L` is **orthogonal** to every `Sⁱ`, that is, the products `L Sⁱ`
are local martingales. The integral starts from `0`, so `L 0 = 0` almost surely. -/
structure IsKunitaWatanabeDecomposition (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (S : ι → ℝ≥0 → Ω → ℝ) (V : ℝ≥0 → Ω → ℝ) (H : ι → ℝ≥0 × Ω → ℝ) (Y L : ℝ≥0 → Ω → ℝ) :
    Prop where
  isVectorIntegral : IsVectorIntegral 𝓕 P S H Y
  isSquareIntegrable_integral : IsSquareIntegrable Y 𝓕 P
  isSquareIntegrable_orthogonal : IsSquareIntegrable L 𝓕 P
  isLocalMartingale_mul : ∀ i, IsLocalMartingale (fun t ω ↦ L t ω * S i t ω) 𝓕 P
  ae_eq : ∀ᵐ ω ∂P, ∀ t, V t ω = V 0 ω + Y t ω + L t ω

variable [𝓕.IsComplete P]

/-- A square-integrable martingale whose final value is orthogonal in `L²` to all square-integrable
integrals `∫ H dS` is orthogonal to `Sⁱ`, if `Sⁱ` is locally square integrable. -/
private theorem isLocalMartingale_mul_of_mem_orthogonal
    (hS : ∀ i, IsLocallySquareIntegrable (S i) 𝓕 P) (hSi : ∀ i, IsIntegrator 𝓕 P (S i))
    {z : Lp ℝ 2 P} (hz : z ∈ (integralSpace P hSi)ᗮ) (hL : ∀ t, L t =ᵐ[P] P[z | 𝓕 t])
    (hLa : StronglyAdapted 𝓕 L) (hLc : ∀ ω, IsCadlag (L · ω)) (i : ι) :
    IsLocalMartingale (fun t ω ↦ L t ω * S i t ω) 𝓕 P := by
  classical
  obtain ⟨τ, hτ, h⟩ := hS i
  refine ⟨τ, hτ, fun n ↦ ?_⟩
  set X := stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator (S i t)) (τ n) with hX
  have hXs : IsSquareIntegrable X 𝓕 P := h n
  have hXp (u : ℝ≥0) {ω : Ω} (h4 : ⊥ < τ n ω) : X u ω = stoppedProcess (S i) (τ n) u ω :=
    indicator_of_mem (s := {ω | ⊥ < τ n ω}) h4 _
  have hXn (u : ℝ≥0) {ω : Ω} (h4 : ¬⊥ < τ n ω) : X u ω = 0 :=
    indicator_of_notMem (s := {ω | ⊥ < τ n ω}) h4 _
  have hz2 := Lp.memLp z
  have hLs := isSquareIntegrable_of_ae_eq_condExp hz2 hLa hLc hL
  -- the increments of the stopped price are orthogonal to `z`
  have hortho {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
      ∫ ω, A.indicator (fun ω ↦ X t ω - X s ω) ω * z ω ∂P = 0 := by
    have h2 : MemLp (A.indicator fun ω ↦ X t ω - X s ω) 2 P :=
      ((hXs.memLp_two t).sub (hXs.memLp_two s)).indicator (𝓕.le s _ hA).nullMeasurableSet
    obtain ⟨G, Z, hZ, hZe⟩ := ((isVectorIntegral_single hSi i).stoppedProcess
      (hτ.isStoppingTime n)).exists_between hst hA
    have hZX : ∀ᵐ ω ∂P, ∀ u, Z u ω = A.indicator (fun _ ↦ (1 : ℝ)) ω
        * (X (min t u) ω - X (min s u) ω) := by
      filter_upwards [hZe] with ω h3 u
      rw [h3 u]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, indicator_of_mem hω, one_mul, min_comm u, min_comm u]
        by_cases h4 : ⊥ < τ n ω
        · rw [hXp _ h4, hXp _ h4]
          exact sub_sub_sub_cancel_right _ _ _
        · have h5 : τ n ω = 0 := not_bot_lt_iff.1 h4
          simp [hXn _ h4, stoppedProcess, h5]
      · simp [hω]
    have hZm : Martingale Z 𝓕 P := by
      refine (martingale_mul_increment hXs.martingale hst
        (Y := A.indicator fun _ ↦ (1 : ℝ)) (stronglyMeasurable_const.indicator hA) (C := 1)
        fun ω ↦ ?_).congr_ae hZ.adapted fun u ↦ ?_
      · exact (norm_indicator_le_norm_self _ _).trans (by simp)
      · filter_upwards [hZX] with ω h3 using (h3 u).symm
    have hmem : h2.toLp _ ∈ integralSpace P hSi := by
      refine ⟨G, Z, hZ, fun u ↦ ?_⟩
      refine (hZm.2 u (max u t) (le_max_left _ _)).symm.trans (condExp_congr_ae ?_)
      filter_upwards [hZX, h2.coeFn_toLp] with ω h3 h4
      rw [h3, h4, min_eq_left (le_max_right _ _), min_eq_left (hst.trans (le_max_right _ _))]
      by_cases hω : ω ∈ A <;> simp [hω]
    have h5 := (Submodule.mem_orthogonal _ _).1 hz _ hmem
    rw [L2.inner_def] at h5
    rw [← h5]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with ω h3
    rw [h3]
    simp [mul_comm]
  have hLX : Martingale (fun t ω ↦ L t ω * X t ω) 𝓕 P := by
    refine martingale_iff_setIntegral_eq.2 ⟨fun t ↦ (hLa t).mul (hXs.martingale.stronglyAdapted t),
      fun t ↦ (hLs.memLp_two t).integrable_mul (hXs.memLp_two t), fun s t hst A hA ↦ ?_⟩
    have hAm := (𝓕.le s _ hA)
    have h3 (u v : ℝ≥0) (hu : s ≤ v) (huv : u ≤ v) : ∫ ω, A.indicator (X u) ω * z ω ∂P
        = ∫ ω in A, L v ω * X u ω ∂P := by
      rw [← integral_mul_condExp_of_integrable (𝓕.le v) (hz2.integrable one_le_two)
        (((hXs.martingale.stronglyAdapted u).mono (𝓕.mono huv)).indicator
          (𝓕.mono hu _ hA)).measurable
        (((hXs.memLp_two u).indicator hAm.nullMeasurableSet).integrable_mul hz2),
        ← integral_indicator hAm]
      refine integral_congr_ae ((hL v).mono fun ω h4 ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω, h4, mul_comm]
    have h4 := hortho hst hA
    have h5 (ω : Ω) : A.indicator (fun ω ↦ X t ω - X s ω) ω * z ω
        = A.indicator (X t) ω * z ω - A.indicator (X s) ω * z ω := by
      by_cases hω : ω ∈ A <;> simp [hω, sub_mul]
    simp only [h5] at h4
    have h6 := (integral_sub (((hXs.memLp_two t).indicator hAm.nullMeasurableSet).integrable_mul
      hz2) (((hXs.memLp_two s).indicator hAm.nullMeasurableSet).integrable_mul hz2)).symm.trans h4
    exact ((h3 t t hst le_rfl).symm.trans ((sub_eq_zero.1 h6).trans (h3 s s le_rfl le_rfl))).symm
  have h6 := isStable_martingale _ ⟨hLX, fun ω ↦ (hLc ω).mul (hXs.cadlag ω)⟩ (τ n)
    (hτ.isStoppingTime n)
  have e : stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator fun ω ↦ L t ω * X t ω) (τ n)
      = stoppedProcess (fun t ↦ {ω | ⊥ < τ n ω}.indicator fun ω ↦ L t ω * S i t ω) (τ n) := by
    funext t ω
    by_cases hω : ⊥ < τ n ω
    · have h7 := hXp (min (t : WithTop ℝ≥0) (τ n ω)).untopA hω
      simp only [stoppedProcess] at h7 ⊢
      rw [indicator_of_mem (s := {ω | ⊥ < τ n ω}) hω, indicator_of_mem (s := {ω | ⊥ < τ n ω}) hω,
        h7, WithTop.coe_untopA (min_lt_of_left_lt (WithTop.coe_lt_top t)).ne,
        min_eq_left (min_le_right _ _)]
    · simp only [stoppedProcess]
      rw [indicator_of_notMem (s := {ω | ⊥ < τ n ω}) hω,
        indicator_of_notMem (s := {ω | ⊥ < τ n ω}) hω]
  exact e ▸ h6

/-- **The decomposition of Galtchouk, Kunita and Watanabe exists**: for locally square-integrable
local martingales `S¹, …, Sᵈ`, adapted and càdlàg, every square-integrable martingale `V` is
`V 0 + ∫ H dS + L` with a square-integrable martingale `∫ H dS` and a square-integrable martingale
`L` orthogonal to every `Sⁱ`. The measure is finite and the filtration is complete. -/
theorem exists_isKunitaWatanabeDecomposition (hS : ∀ i, IsLocallySquareIntegrable (S i) 𝓕 P)
    (hSa : ∀ i, StronglyAdapted 𝓕 (S i)) (hSc : ∀ i ω, IsCadlag (S i · ω))
    (hV : IsSquareIntegrable V 𝓕 P) :
    ∃ H Y L, IsKunitaWatanabeDecomposition 𝓕 P S V H Y L := by
  have hSi (i : ι) : IsIntegrator 𝓕 P (S i) := isIntegrator_of_isLocalMartingale
    ((hS i).mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) (hSa i) (hSc i)
  obtain ⟨v, hv, hvV⟩ := exists_memLp_ae_eq_condExp hV
  have hw : MemLp (v - V 0) 2 P := hv.sub (hV.memLp_two 0)
  have := (isClosed_integralSpace (P := P) hSi).completeSpace_coe
  obtain ⟨y, ⟨H, Y, hY, hYe⟩, z, hz, hyz⟩ :=
    (integralSpace P hSi).exists_add_mem_mem_orthogonal (hw.toLp _)
  have hV0 (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (V 0) :=
    (hV.martingale.stronglyAdapted 0).mono (𝓕.mono zero_le)
  set L : ℝ≥0 → Ω → ℝ := fun t ↦ V t - V 0 - Y t with hLdef
  have hLa : StronglyAdapted 𝓕 L := fun t ↦
    ((hV.martingale.stronglyAdapted t).sub (hV0 t)).sub (hY.adapted t)
  have hLc (ω : Ω) : IsCadlag (L · ω) := ((hV.cadlag ω).sub .const).sub (hY.cadlag ω)
  have hLe (t : ℝ≥0) : L t =ᵐ[P] P[z | 𝓕 t] := by
    have h1 : (z : Ω → ℝ) =ᵐ[P] v - V 0 - y := by
      have h2 : z = hw.toLp _ - y := by rw [hyz, add_sub_cancel_left]
      filter_upwards [hw.coeFn_toLp, Lp.coeFn_sub (hw.toLp _) y] with ω h3 h4
      rw [h2, h4, Pi.sub_apply, h3, Pi.sub_apply (v - V 0)]
    have h2 := condExp_sub (m := 𝓕 t) (hw.integrable one_le_two)
      ((Lp.memLp y).integrable one_le_two)
    have h3 := condExp_sub (m := 𝓕 t) (hv.integrable one_le_two)
      ((hV.memLp_two 0).integrable one_le_two)
    have h4 := condExp_of_stronglyMeasurable (𝓕.le t) (hV0 t)
      ((hV.memLp_two 0).integrable one_le_two)
    filter_upwards [condExp_congr_ae (m := 𝓕 t) h1, h2, h3, hvV t, hYe t] with ω h1 h2 h3 h5 h6
    rw [h1, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, ← h5, ← h6]
    rfl
  exact ⟨H, Y, L, hY, isSquareIntegrable_of_ae_eq_condExp (Lp.memLp y) hY.adapted hY.cadlag hYe,
    isSquareIntegrable_of_ae_eq_condExp (Lp.memLp z) hLa hLc hLe,
    isLocalMartingale_mul_of_mem_orthogonal hS hSi hz hLe hLa hLc,
    .of_forall fun ω t ↦ by simp [hLdef]⟩

omit [𝓕.IsComplete P] in
/-- The product of two square-integrable martingales is a martingale if it is a local martingale. -/
theorem martingale_mul_of_isLocalMartingale (hM : IsSquareIntegrable M 𝓕 P)
    (hN : IsSquareIntegrable N 𝓕 P) (h : IsLocalMartingale (fun t ω ↦ M t ω * N t ω) 𝓕 P) :
    Martingale (fun t ω ↦ M t ω * N t ω) 𝓕 P := by
  refine Locally.martingale_of_dominated h.left
    (fun t ↦ (hM.martingale.stronglyAdapted t).mul (hN.martingale.stronglyAdapted t)) fun T ↦
      ⟨_, (memLp_toReal_supUpTo_of_martingale hM.martingale hM.cadlag
        (hM.memLp_two T)).integrable_mul (memLp_toReal_supUpTo_of_martingale hN.martingale hN.cadlag
          (hN.memLp_two T)), .of_forall fun ω t ht ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (norm_le_toReal_supUpTo (hM.cadlag ω) ht)
    (norm_le_toReal_supUpTo (hN.cadlag ω) ht) (norm_nonneg _) ENNReal.toReal_nonneg

/-- The orthogonal part starts from `0`. -/
theorem IsKunitaWatanabeDecomposition.zero_ae_eq
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) : ∀ᵐ ω ∂P, L 0 ω = 0 := by
  filter_upwards [h.ae_eq, h.isVectorIntegral.zero_ae_eq] with ω h1 h2
  linarith [h1 0]

section RightContinuous

variable [𝓕.IsRightContinuous]

/-- **Orthogonality passes to the integrals**: if the local martingale `L` is orthogonal to the
local martingales `S¹, …, Sᵈ`, it is orthogonal to `Y = ∫ H dS`, as long as `L` and `Y` are locally
square integrable. All processes are adapted and càdlàg, the measure is finite and the filtration is
complete and right-continuous. -/
theorem IsVectorIntegral.isLocalMartingale_mul (hY : IsVectorIntegral 𝓕 P S H Y)
    (hYs : IsLocallySquareIntegrable Y 𝓕 P) (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P)
    (hSa : ∀ i, StronglyAdapted 𝓕 (S i)) (hSc : ∀ i ω, IsCadlag (S i · ω))
    (hL : IsLocallySquareIntegrable L 𝓕 P) (hLa : StronglyAdapted 𝓕 L)
    (hLc : ∀ ω, IsCadlag (L · ω))
    (hLS : ∀ i, IsLocalMartingale (fun t ω ↦ L t ω * S i t ω) 𝓕 P) :
    IsLocalMartingale (fun t ω ↦ L t ω * Y t ω) 𝓕 P := by
  have hLl : IsLocalMartingale L 𝓕 P := hL.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  have hYl : IsLocalMartingale Y 𝓕 P := hYs.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  obtain ⟨D, hD⟩ := exists_isPredictableBracket hYs hY.adapted hY.cadlag hL hLa hLc
  have h1 := IsPredictableBracket.isVectorIntegral (B := fun _ ↦ 0)
    (fun i ↦ ((isPredictableBracket_zero_iff ((hLa 0).mul (hSa i 0))).2 (hLS i)).swap) hD hS hSa hSc
    hLl hLa hLc hY hYl
  have h2 : IsVectorIntegral 𝓕 P (fun _ ↦ 0) H ((0 : ℝ) • D) := by
    have h := h1.const_smul_integrator 0
    rwa [show (0 : ℝ) • (fun _ : ι ↦ (0 : ℝ≥0 → Ω → ℝ)) = fun _ ↦ 0 from smul_zero _] at h
  have h3 : IsLocalMartingale (D - 0) 𝓕 P :=
    isLocalMartingale_of_ae_eq_zero (h1.adapted.sub fun _ ↦ stronglyMeasurable_const)
      (fun ω ↦ (h1.cadlag ω).sub .const) (by
        filter_upwards [h1.ae_eq h2] with ω h t
        simpa using h t)
  have h4 := isLocalMartingale_add hD.isLocalMartingale (isLocalMartingale_add h3
    (isLocalMartingale_const (P := P) ((hY.adapted 0).mul (hLa 0))))
  convert h4 using 1
  ext t ω
  simp only [Pi.sub_apply, Pi.zero_apply, Pi.mul_apply]
  ring

/-- **The orthogonal part is orthogonal to the integrals**: `L Z` is a martingale for every
square-integrable martingale `Z = ∫ G dS`. -/
theorem IsKunitaWatanabeDecomposition.martingale_mul
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P)
    (hSa : ∀ i, StronglyAdapted 𝓕 (S i)) (hSc : ∀ i ω, IsCadlag (S i · ω))
    (hZ : IsVectorIntegral 𝓕 P S G Z) (hZs : IsSquareIntegrable Z 𝓕 P) :
    Martingale (fun t ω ↦ L t ω * Z t ω) 𝓕 P :=
  martingale_mul_of_isLocalMartingale h.isSquareIntegrable_orthogonal hZs
    (hZ.isLocalMartingale_mul hZs.isLocallySquareIntegrable hS hSa hSc
      h.isSquareIntegrable_orthogonal.isLocallySquareIntegrable
      h.isSquareIntegrable_orthogonal.martingale.stronglyAdapted
      h.isSquareIntegrable_orthogonal.cadlag h.isLocalMartingale_mul)

/-- `E[L_T Z_T] = 0` for the orthogonal part `L` and every square-integrable martingale
`Z = ∫ G dS`. -/
theorem IsKunitaWatanabeDecomposition.integral_mul_eq_zero
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P)
    (hSa : ∀ i, StronglyAdapted 𝓕 (S i)) (hSc : ∀ i ω, IsCadlag (S i · ω))
    (hZ : IsVectorIntegral 𝓕 P S G Z) (hZs : IsSquareIntegrable Z 𝓕 P) (T : ℝ≥0) :
    ∫ ω, L T ω * Z T ω ∂P = 0 := by
  have h1 := (h.martingale_mul hS hSa hSc hZ hZs).setIntegral_eq (zero_le (a := T))
    MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h1
  rw [← h1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hZ.zero_ae_eq] with ω h2
  simp [h2]

/-- **The decomposition is unique**: the integral and the orthogonal part are determined up to
indistinguishability. -/
theorem IsKunitaWatanabeDecomposition.ae_eq_of_isKunitaWatanabeDecomposition
    {L' : ℝ≥0 → Ω → ℝ} (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L)
    (h' : IsKunitaWatanabeDecomposition 𝓕 P S V G Y' L') (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P)
    (hSa : ∀ i, StronglyAdapted 𝓕 (S i)) (hSc : ∀ i ω, IsCadlag (S i · ω)) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Y' t ω ∧ L t ω = L' t ω := by
  have hD : IsVectorIntegral 𝓕 P S (H + (-1 : ℝ) • G) (Y + (-1 : ℝ) • Y') :=
    h.isVectorIntegral.add_smul h'.isVectorIntegral (-1)
  have hDe (t : ℝ≥0) (ω : Ω) : (Y + (-1 : ℝ) • Y') t ω = Y t ω - Y' t ω := by
    simp [sub_eq_add_neg]
  have hDs : IsSquareIntegrable (Y + (-1 : ℝ) • Y') 𝓕 P := by
    have h1 := h.isSquareIntegrable_integral.sub h'.isSquareIntegrable_integral
    rwa [show Y - Y' = Y + (-1 : ℝ) • Y' by module] at h1
  have h1 (T : ℝ≥0) : Y T =ᵐ[P] Y' T := by
    have h2 := h.integral_mul_eq_zero hS hSa hSc hD hDs T
    have h3 := h'.integral_mul_eq_zero hS hSa hSc hD hDs T
    have h4 : ∫ ω, (Y T ω - Y' T ω) ^ 2 ∂P = 0 := by
      rw [← sub_zero 0]
      nth_rewrite 1 [← h3]
      rw [← h2, ← integral_sub]
      · refine integral_congr_ae ?_
        filter_upwards [h.ae_eq, h'.ae_eq] with ω h5 h6
        rw [hDe]
        linear_combination (Y T ω - Y' T ω) * (h6 T - h5 T)
      · exact (h'.isSquareIntegrable_orthogonal.memLp_two T).integrable_mul (hDs.memLp_two T)
      · exact (h.isSquareIntegrable_orthogonal.memLp_two T).integrable_mul (hDs.memLp_two T)
    have h5 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((h.isSquareIntegrable_integral.memLp_two T).sub
        (h'.isSquareIntegrable_integral.memLp_two T)).integrable_sq).1 h4
    exact h5.mono fun ω h5 ↦ sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  filter_upwards [ae_forall_mem_eq_of_isRightContinuousOn (s := univ)
    (.of_forall fun ω ↦
      (h.isSquareIntegrable_integral.cadlag ω).isRightContinuous.isRightContinuousOn)
    (.of_forall fun ω ↦
      (h'.isSquareIntegrable_integral.cadlag ω).isRightContinuous.isRightContinuousOn)
    fun T _ ↦ h1 T, h.ae_eq, h'.ae_eq] with ω h2 h3 h4 t
  have h5 := h2 t (mem_univ t)
  exact ⟨h5, by linarith [h5, h3 t, h4 t]⟩

/-! ### The brackets of the decomposition -/

omit [𝓕.IsComplete P] [𝓕.IsRightContinuous] in
/-- `⟨V, N⟩ = ⟨∫ H dS, N⟩` for every local martingale `N` to which `L` is orthogonal. -/
theorem IsKunitaWatanabeDecomposition.isPredictableBracket_iff
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hN : IsLocalMartingale N 𝓕 P) (hNa : StronglyAdapted 𝓕 N) (hNc : ∀ ω, IsCadlag (N · ω))
    (hLN : IsLocalMartingale (fun t ω ↦ L t ω * N t ω) 𝓕 P) :
    IsPredictableBracket 𝓕 P V N B ↔ IsPredictableBracket 𝓕 P Y N B := by
  have hV0 := hV.martingale.stronglyAdapted 0
  have hY0 := h.isVectorIntegral.adapted 0
  have h1 : IsLocalMartingale ((fun t ω ↦ V t ω * N t ω - V 0 ω * N 0 ω)
      - fun t ω ↦ Y t ω * N t ω - Y 0 ω * N 0 ω) 𝓕 P := by
    refine isLocalMartingale_congr_ae (isLocalMartingale_sub (isLocalMartingale_add
      (hN.mul_of_measurable_bot (g := V 0) hV0.measurable) hLN)
        (isLocalMartingale_const ((hV0.mul (hNa 0)).sub (hY0.mul (hNa 0)))))
      (fun t ↦ ?_) (fun ω ↦ ?_) ?_
    · exact (((hV.martingale.stronglyAdapted t).mul (hNa t)).sub ((hV0.mul (hNa 0)).mono
        (𝓕.mono zero_le))).sub (((h.isVectorIntegral.adapted t).mul (hNa t)).sub
          ((hY0.mul (hNa 0)).mono (𝓕.mono zero_le)))
    · exact (((hV.cadlag ω).mul (hNc ω)).sub .const).sub
        (((h.isVectorIntegral.cadlag ω).mul (hNc ω)).sub .const)
    · filter_upwards [h.ae_eq] with ω h2 t
      simp only [Pi.sub_apply, Pi.mul_apply]
      linear_combination (- N t ω) * h2 t
  refine ⟨fun h2 ↦ IsCompensator.of_isLocalMartingale_sub h2 ?_,
    fun h2 ↦ IsCompensator.of_isLocalMartingale_sub h2 h1⟩
  convert h1.mul_of_measurable_bot (g := fun _ ↦ -1) measurable_const using 1
  ext t ω
  simp

omit [𝓕.IsRightContinuous] in
/-- **The brackets determine the integrand**: `⟨V, Sʲ⟩ = ∑ᵢ ∫ Hⁱ d⟨Sⁱ, Sʲ⟩`, as a vector
integral. -/
theorem IsKunitaWatanabeDecomposition.isVectorIntegral_bracket
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) {j : ι} {C : ι → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i, IsPredictableBracket 𝓕 P (S i) (S j) (C i))
    (hD : IsPredictableBracket 𝓕 P V (S j) D) : IsVectorIntegral 𝓕 P C H D :=
  IsPredictableBracket.isVectorIntegral hC ((h.isPredictableBracket_iff hV (hS j) (hSa j) (hSc j)
    (h.isLocalMartingale_mul j)).1 hD) hS hSa hSc (hS j) (hSa j) (hSc j) h.isVectorIntegral
    (Martingale.IsLocalMartingale h.isSquareIntegrable_integral.martingale
      h.isSquareIntegrable_integral.cadlag)

section OnePrice

variable (h : IsKunitaWatanabeDecomposition 𝓕 P (fun _ : Unit ↦ M) V (fun _ ↦ K) Y L)
  (hB : IsPredictableBracket 𝓕 P M M B) (hBi : IsCadlagIncreasing 𝓕 B)
  (hM : IsLocalMartingale M 𝓕 P) (hMa : StronglyAdapted 𝓕 M) (hMc : ∀ ω, IsCadlag (M · ω))

include h hB hM hMa hMc

/-- `E ∫₀ᵀ ξ² d⟨M⟩ = E[(∫₀ᵀ ξ dM)²]` for the integrand `ξ` of the decomposition. -/
theorem IsKunitaWatanabeDecomposition.lintegral_sq_eq (T : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ∂P = ∫⁻ ω, ‖Y T ω‖ₑ ^ 2 ∂P :=
  (hB.lintegral_sq_eq hBi hM hMa hMc h.isVectorIntegral h.isSquareIntegrable_integral.martingale
    T).symm

/-- `E ∫ ξ² d⟨M⟩ < ∞` over the whole time axis for the integrand `ξ` of the decomposition. -/
theorem IsKunitaWatanabeDecomposition.iSup_lintegral_sq_lt_top :
    ⨆ T, ∫⁻ ω, ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω ∂P < ∞ := by
  refine (iSup_le fun T ↦ ?_).trans_lt
    (ENNReal.pow_lt_top (n := 2) h.isSquareIntegrable_integral.bounded)
  have h1 : eLpNorm (Y T) 2 P ^ 2 = ∫⁻ ω, ‖Y T ω‖ₑ ^ 2 ∂P := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
      (h.isSquareIntegrable_integral.memLp_two T).aestronglyMeasurable
  rw [h.lintegral_sq_eq hB hBi hM hMa hMc, ← h1]
  gcongr
  exact le_iSup (fun t ↦ eLpNorm (Y t) 2 P) T

/-- **The integrand is the density of the brackets**, `ξ = d⟨V, M⟩ / d⟨M⟩`: a predictable `G`
satisfies `⟨V, M⟩_T = ∫₀ᵀ G d⟨M⟩` for all `T`, with finite integrals, iff it is equal to the
integrand `ξ` of the decomposition almost everywhere for `d⟨M⟩`, on almost every path. -/
theorem IsKunitaWatanabeDecomposition.forall_eq_integral_iff {G : ℝ≥0 × Ω → ℝ}
    (hV : IsSquareIntegrable V 𝓕 P) (hD : IsPredictableBracket 𝓕 P V M D)
    (hG : StronglyMeasurable[𝓕.predictable] G) :
    (∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖G (s, ω)‖ₑ ∂hBi.pathMeasure T ω ≠ ∞ ∧
        D T ω = ∫ s, G (s, ω) ∂hBi.pathMeasure T ω)
      ↔ ∀ᵐ ω ∂P, ∀ T, ∀ᵐ s ∂hBi.pathMeasure T ω, G (s, ω) = K (s, ω) := by
  have hYl := Martingale.IsLocalMartingale h.isSquareIntegrable_integral.martingale
    h.isSquareIntegrable_integral.cadlag
  have hK := h.isVectorIntegral.predictable ()
  have hKω (ω : Ω) : Measurable fun s ↦ K (s, ω) :=
    ((hK.mono 𝓕.predictable_le_prod).measurable).comp measurable_prodMk_right
  have hGω (ω : Ω) : Measurable fun s ↦ G (s, ω) :=
    ((hG.mono 𝓕.predictable_le_prod).measurable).comp measurable_prodMk_right
  have h1 : ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖K (s, ω)‖ₑ ∂hBi.pathMeasure T ω ≠ ∞ ∧
      D T ω = ∫ s, K (s, ω) ∂hBi.pathMeasure T ω := by
    obtain ⟨C, -, hC⟩ := exists_isCadlagIncreasing_isPredictableBracket
      h.isSquareIntegrable_integral.isLocallySquareIntegrable h.isVectorIntegral.adapted
      h.isVectorIntegral.cadlag
    filter_upwards [hB.ae_lintegral_sq_eq hBi hM hMa hMc h.isVectorIntegral hYl hC,
      IsPredictableBracket.ae_eq_integral hB ((h.isPredictableBracket_iff hV hM hMa hMc
        (h.isLocalMartingale_mul ())).1 hD) hM hMa hMc hM hMa hMc h.isVectorIntegral hYl]
      with ω h2 h3 T
    refine ⟨ne_top_of_le_ne_top (b := hBi.pathMeasure T ω univ
      + ∫⁻ s, ‖K (s, ω)‖ₑ ^ 2 ∂hBi.pathMeasure T ω) ?_ ?_, (h3 T).2.trans
        (hBi.integral_eq_pathIntegral K T ω)⟩
    · rw [h2 T]
      exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    · rw [← lintegral_one, ← lintegral_add_left measurable_const]
      refine lintegral_mono fun s ↦ ?_
      rcases le_total ‖K (s, ω)‖ₑ 1 with h4 | h4
      · exact h4.trans le_self_add
      · exact (le_self_pow₀ h4 two_ne_zero).trans le_add_self
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · filter_upwards [h1, h2] with ω h3 h4 T
    exact hBi.ae_eq_of_forall_integral_eq (hGω ω) (hKω ω) (fun T ↦ (h4 T).1) (fun T ↦ (h3 T).1)
      (fun T ↦ (h4 T).2.symm.trans (h3 T).2) T
  · filter_upwards [h1, h2] with ω h3 h4 T
    rw [integral_congr_ae (h4 T), lintegral_congr_ae ((h4 T).mono fun s hs ↦ by rw [hs])]
    exact h3 T

omit h in
/-- **The hedge ratio is the density of the brackets**: for a predictable `G`, the square-integrable
martingale `V` has a decomposition with the integrand `G` against `M` iff
`⟨V, M⟩_T = ∫₀ᵀ G d⟨M⟩` for all `T`, with finite integrals, almost surely. -/
theorem exists_isKunitaWatanabeDecomposition_iff {G : ℝ≥0 × Ω → ℝ} (hV : IsSquareIntegrable V 𝓕 P)
    (hMs : IsLocallySquareIntegrable M 𝓕 P) (hD : IsPredictableBracket 𝓕 P V M D)
    (hG : StronglyMeasurable[𝓕.predictable] G) :
    (∃ Y L, IsKunitaWatanabeDecomposition 𝓕 P (fun _ : Unit ↦ M) V (fun _ ↦ G) Y L) ↔
      ∀ᵐ ω ∂P, ∀ T, ∫⁻ s, ‖G (s, ω)‖ₑ ∂hBi.pathMeasure T ω ≠ ∞ ∧
        D T ω = ∫ s, G (s, ω) ∂hBi.pathMeasure T ω := by
  refine ⟨fun ⟨Y, L, h⟩ ↦ (h.forall_eq_integral_iff hB hBi hM hMa hMc hV hD hG).2
    (.of_forall fun _ _ ↦ .of_forall fun _ ↦ rfl), fun h1 ↦ ?_⟩
  obtain ⟨K, Y, L, h⟩ := exists_isKunitaWatanabeDecomposition (fun _ : Unit ↦ hMs) (fun _ ↦ hMa)
    (fun _ ↦ hMc) hV
  have h2 := (h.forall_eq_integral_iff (K := K ()) hB hBi hM hMa hMc hV hD hG).1 h1
  exact ⟨Y, L, hB.isVectorIntegral_congr hBi hM hMa hMc h.isVectorIntegral hG h2,
    h.isSquareIntegrable_integral, h.isSquareIntegrable_orthogonal, h.isLocalMartingale_mul,
    h.ae_eq⟩

end OnePrice

/-! ### The least squares property -/

/-- **The decomposition splits the mean square error of every hedge**: for a square-integrable
martingale `Z = ∫ G dS` and `ξ ∈ L²` known at the time `0`,
`E(V_T - ξ - Z_T)² = E(V_0 - ξ)² + E(Y_T - Z_T)² + E L_T²`, where `Y = ∫ H dS` and `L` come from the
decomposition of `V`. -/
theorem IsKunitaWatanabeDecomposition.integral_sq_sub_eq
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) (hZ : IsVectorIntegral 𝓕 P S G Z)
    (hZs : IsSquareIntegrable Z 𝓕 P) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 0] ξ)
    (hξ2 : MemLp ξ 2 P) (T : ℝ≥0) :
    ∫ ω, (V T ω - ξ ω - Z T ω) ^ 2 ∂P
      = ∫ ω, (V 0 ω - ξ ω) ^ 2 ∂P + ∫ ω, (Y T ω - Z T ω) ^ 2 ∂P + ∫ ω, L T ω ^ 2 ∂P := by
  have hD : IsVectorIntegral 𝓕 P S (H + (-1 : ℝ) • G) (Y - Z) := by
    simpa [sub_eq_add_neg] using h.isVectorIntegral.add_smul hZ (-1)
  have hDs := h.isSquareIntegrable_integral.sub hZs
  have hLs := h.isSquareIntegrable_orthogonal
  have ha := (hV.martingale.stronglyAdapted 0).sub hξ
  have ha2 : MemLp (V 0 - ξ) 2 P := (hV.memLp_two 0).sub hξ2
  have hb2 := hDs.memLp_two T
  have hc2 := hLs.memLp_two T
  -- a martingale from `0` is orthogonal to the variables known at the time `0`
  have key {N : ℝ≥0 → Ω → ℝ} (hN : IsSquareIntegrable N 𝓕 P) (h0 : ∀ᵐ ω ∂P, N 0 ω = 0) :
      ∫ ω, (V 0 - ξ) ω * N T ω ∂P = 0 := by
    rw [← integral_mul_condExp_of_integrable (𝓕.le 0) ((hN.memLp_two T).integrable one_le_two)
      ha.measurable (ha2.integrable_mul (hN.memLp_two T))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hN.martingale.2 0 T zero_le, h0] with ω h1 h2
    simp [h1, h2]
  -- the first two terms are orthogonal to each other, and both to the third
  have h1 : ∫ ω, ((V 0 - ξ) ω + (Y - Z) T ω) * L T ω ∂P = 0 := by
    simp only [add_mul]
    refine (integral_add (ha2.integrable_mul hc2) (hb2.integrable_mul hc2)).trans ?_
    exact (congrArg₂ (· + ·) (key hLs h.zero_ae_eq) ((integral_congr_ae (.of_forall fun ω ↦
      mul_comm _ _)).trans (h.integral_mul_eq_zero hS hSa hSc hD hDs T))).trans (add_zero 0)
  have h2 := integral_add_sq_of_integral_mul_eq_zero (ha2.add hb2) hc2 h1
  simp only [Pi.add_apply] at h2
  rw [integral_add_sq_of_integral_mul_eq_zero ha2 hb2 (key hDs hD.zero_ae_eq)] at h2
  refine (integral_congr_ae ?_).trans h2
  filter_upwards [h.ae_eq] with ω h4
  simp only [Pi.sub_apply, h4 T]
  ring

/-- **No hedge has a smaller mean square error than `E L_T²`**: with the notation of
`IsKunitaWatanabeDecomposition.integral_sq_sub_eq`, `E L_T² ≤ E(V_T - ξ - Z_T)²`. The value is
attained for `ξ = V 0` and `Z = Y`. -/
theorem IsKunitaWatanabeDecomposition.integral_sq_le
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) (hZ : IsVectorIntegral 𝓕 P S G Z)
    (hZs : IsSquareIntegrable Z 𝓕 P) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 0] ξ)
    (hξ2 : MemLp ξ 2 P) (T : ℝ≥0) :
    ∫ ω, L T ω ^ 2 ∂P ≤ ∫ ω, (V T ω - ξ ω - Z T ω) ^ 2 ∂P := by
  rw [h.integral_sq_sub_eq hV hS hSa hSc hZ hZs hξ hξ2 T]
  exact le_add_of_nonneg_left (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _))

end RightContinuous

end Decomposition

end MathFinLib
