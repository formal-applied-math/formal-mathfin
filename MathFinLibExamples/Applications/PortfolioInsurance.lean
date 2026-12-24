/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Portfolio insurance when the price jumps

A fund promises that its wealth `V` does not fall below a floor `F`. It keeps `m` times the cushion
`V - F` in a stock and the rest in the money market, but it never holds more than `b` times its
wealth in the stock. The position depends on the fund's own wealth, which depends on the position.
Is the strategy well defined if the stock jumps? Does the floor hold? How much does an error in the
model of the stock matter?

All amounts are discounted, so the money market earns nothing, and `R` are the returns of the
discounted stock. The wealth solves `V = v₀ + ∫ e(V₋) dR` with the exposure
`e(v) = max(0, min(m (v - F), b v⁺))` (`exposure`). The position is the one before the jump. This is
a stochastic differential equation driven by a semimartingale, with a Lipschitz coefficient. It is
not linear, so the stochastic exponential does not solve it.

* **The strategy is well defined**: for every semimartingale `R`, a finite measure and a complete
  filtration there is exactly one wealth process, for all times (`exists_fund`, `IsFund.ae_eq`).
* **The floor holds** at all times if the stock never falls by the fraction `1 / m` or more at one
  jump (`IsFund.floor_lt`). Where the cap binds the fund can bear more than that. For a stock with
  random crashes it is enough that no crash of the model has that size (`floor_lt_jumpDiffusion`).
* **Gap risk**: a larger fall at one jump takes the fund below the floor, if the cap does not bind
  (`IsFund.lt_floor_of_jump`).
* **Model error**: if the returns in the model tend to the true ones in the semimartingale topology,
  so does the wealth (`tendsto_fund`). For a stock with crashes this covers errors in the estimates
  of the volatility and the drift (`tendsto_fund_jumpDiffusion`).

With wealth `100`, floor `90` and cap `3/2`, a crash of `20%` leaves `92` for the multiplier `4` and
`88` for the multiplier `6` (`wealth_after_crash`). With the multiplier `4` the floor holds with
probability one if all crashes are of `20%` (`floor_lt_multiplier_four`).

## Scope

Trading is continuous and free, and the fund buys and sells at the market price. The floor is
constant in units of the money market. If the model prices are only uniformly close to the true
price, the wealth may be far off; closeness in the semimartingale topology is what is needed. There
is no rate for the error. The error in the size of the crashes is not treated.

## What the library supplies

* `MathFinLib.exists_isSemimartingaleEquationSolution`,
  `MathFinLib.IsSemimartingaleEquationSolution.ae_eq`: existence and uniqueness.
* `MathFinLib.IsSemimartingaleEquationSolution.tendstoEmery`: stability.
* `MathFinLib.ae_stochasticExp_pos_iff`: the sign of a stochastic exponential, for the floor.
* `MathFinLib.JumpDiffusionDrivers`: the stock with crashes.

## References

* [F. Black and A. F. Perold, *Theory of constant proportion portfolio insurance*][BlackPerold1992]
* [R. Cont and P. Tankov, *Constant proportion portfolio insurance in the presence of jumps in asset
  prices*][ContTankov2009]
* [P. Protter, *Stochastic Integration and Differential Equations*][Protter2005], chapter V

## Tags

portfolio insurance, constant proportion, leverage cap, gap risk, model error, stochastic
differential equation, semimartingale, jump, JEL G11, MSC 91G10, MSC 60H10
-/

@[expose] public section

namespace MathFinLib.Examples.PortfolioInsurance

open MeasureTheory ProbabilityTheory Filter Set MathFinLib
open scoped NNReal ENNReal Topology

/-- The amount in the stock at the wealth `v`: `m` times the cushion `v - F`, but at most `b` times
the wealth, and nothing at the floor or below. -/
noncomputable def exposure (m b : ℝ≥0) (F v : ℝ) : ℝ := max 0 (min (m * (v - F)) (b * max v 0))

/-- The rule without the restriction to positive amounts. Above the floor it is `exposure`. -/
private noncomputable def rawExposure (m b : ℝ≥0) (F v : ℝ) : ℝ := min (m * (v - F)) (b * max v 0)

private lemma lipschitzWith_rawExposure (m b : ℝ≥0) (F : ℝ) :
    LipschitzWith (max m b) (rawExposure m b F) := by
  refine LipschitzWith.min (.of_dist_le_mul fun x y ↦ ?_) (.of_dist_le_mul fun x y ↦ ?_)
  · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, NNReal.abs_eq]
  · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, NNReal.abs_eq]
    exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y 0) b.coe_nonneg

/-- The rule buys at most `m` times the cushion. -/
private lemma rawExposure_div_mem (m b : ℝ≥0) (F v : ℝ) :
    rawExposure m b F v / (v - F) ∈ Icc (0 : ℝ) m := by
  have hb : 0 ≤ b * max v 0 := mul_nonneg b.coe_nonneg (le_max_right _ _)
  rcases lt_trichotomy v F with h | rfl | h
  · have h1 : v - F < 0 := sub_neg.2 h
    rw [rawExposure, min_eq_left ((mul_nonpos_of_nonneg_of_nonpos m.coe_nonneg h1.le).trans hb),
      mul_div_cancel_right₀ _ h1.ne]
    exact ⟨m.coe_nonneg, le_rfl⟩
  · simp
  · have h1 : 0 < v - F := sub_pos.2 h
    exact ⟨div_nonneg (le_min (mul_nonneg m.coe_nonneg h1.le) hb) h1.le,
      (div_le_iff₀ h1).2 (min_le_left _ _)⟩

private lemma rawExposure_div_mul (m b : ℝ≥0) (F v : ℝ) :
    (v - F) * (rawExposure m b F v / (v - F)) = rawExposure m b F v := by
  rcases eq_or_ne v F with rfl | h
  · simp [rawExposure, mul_nonneg b.coe_nonneg (le_max_right v 0)]
  · exact mul_div_cancel₀ _ (sub_ne_zero.2 h)

/-- The exposure is a Lipschitz function of the wealth. -/
theorem lipschitzWith_exposure (m b : ℝ≥0) (F : ℝ) : LipschitzWith (max m b) (exposure m b F) :=
  (lipschitzWith_rawExposure m b F).const_max 0

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {R V : ℝ≥0 → Ω → ℝ} {m b : ℝ≥0} {F v₀ : ℝ}

/-- `V` is the **wealth of the insured fund** with the multiplier `m`, the cap `b`, the floor `F`
and the initial wealth `v₀`, if the discounted stock has the returns `R`: an adapted process with
càdlàg paths and `V_t = v₀ + ∫₀ᵗ e(V₋) dR` for all `t`, almost surely. If `R` is not an integrator
the integral is `0` and the constant `v₀` is a fund; the theorems ask for an integrator. -/
structure IsFund (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (R : ℝ≥0 → Ω → ℝ) (m b : ℝ≥0) (F v₀ : ℝ)
    (V : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : StronglyAdapted 𝓕 V
  cadlag : ∀ ω, IsCadlag (V · ω)
  equation : ∀ᵐ ω ∂P, ∀ t,
    V t ω = v₀ + stochInt 𝓕 P R (fun z ↦ exposure m b F (leftProcess V z)) t ω

/-- A rule `g` for the amount in the stock gives a stochastic differential equation. -/
private lemma solution_iff {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    IsSemimartingaleEquationSolution 𝓕 P (fun _ : Unit ↦ R) (fun _ : Unit ↦ fun _ _ ↦ v₀)
        (fun V _ _ t ω ↦ g (V () t ω)) (fun _ ↦ V) ↔
      StronglyAdapted 𝓕 V ∧ (∀ ω, IsCadlag (V · ω)) ∧
        ∀ᵐ ω ∂P, ∀ t, V t ω = v₀ + stochInt 𝓕 P R (fun z ↦ g (leftProcess V z)) t ω := by
  refine (isSemimartingaleEquationSolution_unit_iff (G := fun V t ω ↦ g (V t ω))).trans
    (and_congr_right fun _ ↦ and_congr_right fun hc ↦ ?_)
  rw [leftProcess_comp hc hg.continuous]

private lemma isLipschitz {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    IsFunctionalLipschitz 𝓕 P (fun _ _ ↦ L)
      fun (V : Unit → ℝ≥0 → Ω → ℝ) (_ _ : Unit) t ω ↦ g (V () t ω) :=
  isFunctionalLipschitz_of_lipschitzWith (g := fun _ _ x ↦ g (x ())) fun _ _ ↦
    (hg.comp (LipschitzWith.eval ())).weaken (mul_one L).le

/-- The wealth of the fund solves a stochastic differential equation. -/
theorem isFund_iff : IsFund 𝓕 P R m b F v₀ V ↔
    IsSemimartingaleEquationSolution 𝓕 P (fun _ : Unit ↦ R) (fun _ : Unit ↦ fun _ _ ↦ v₀)
      (fun V _ _ t ω ↦ exposure m b F (V () t ω)) (fun _ ↦ V) :=
  ⟨fun h ↦ (solution_iff (lipschitzWith_exposure m b F)).2 ⟨h.1, h.2, h.3⟩, fun h ↦
    have h' := (solution_iff (lipschitzWith_exposure m b F)).1 h
    ⟨h'.1, h'.2.1, h'.2.2⟩⟩

section

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- **The strategy is well defined**: for a finite measure, a complete filtration, every integrator
`R`, jumps allowed, and all `m`, `b`, `F` and `v₀` there is a wealth process for all times. -/
theorem exists_fund (hR : IsIntegrator 𝓕 P R) (m b : ℝ≥0) (F v₀ : ℝ) :
    ∃ V, IsFund 𝓕 P R m b F v₀ V := by
  obtain ⟨V, hV⟩ := exists_isSemimartingaleEquationSolution (ι := Unit) (κ := Unit)
    (Z := fun _ ↦ R) (J := fun _ _ _ ↦ v₀) (fun _ ↦ hR) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ .const) (isLipschitz (lipschitzWith_exposure m b F))
  exact ⟨V (), isFund_iff.2 hV⟩

/-- The wealth is unique, up to indistinguishability. -/
theorem IsFund.ae_eq {V' : ℝ≥0 → Ω → ℝ} (hR : IsIntegrator 𝓕 P R)
    (hV : IsFund 𝓕 P R m b F v₀ V) (hV' : IsFund 𝓕 P R m b F v₀ V') :
    ∀ᵐ ω ∂P, ∀ t, V t ω = V' t ω :=
  ((isFund_iff.1 hV).ae_eq (isFund_iff.1 hV') (fun _ ↦ hR)
    (isLipschitz (lipschitzWith_exposure m b F))).mono fun _ h ↦ h ()

/-- **The wealth at a jump**: it changes by the exposure before the jump times the return. -/
theorem IsFund.jump (hR : IsIntegrator 𝓕 P R) (hV : IsFund 𝓕 P R m b F v₀ V) :
    ∀ᵐ ω ∂P, ∀ t, V t ω = leftProcess V (t, ω)
      + exposure m b F (leftProcess V (t, ω)) * (R t ω - leftProcess R (t, ω)) := by
  set I := stochInt 𝓕 P R
  have hI : IsIntegralOperator 𝓕 P R I := hR.isIntegralOperator_stochInt
  have hc := (lipschitzWith_exposure m b F).continuous
  have hE : StronglyAdapted 𝓕 fun t ω ↦ exposure m b F (V t ω) := fun t ↦
    hc.comp_stronglyMeasurable (hV.adapted t)
  have hEc ω : IsCadlag fun t ↦ exposure m b F (V t ω) := (hV.cadlag ω).continuous_comp hc
  have hH := stronglyMeasurable_leftProcess hE hEc
  have hHb : IsLocallyBounded 𝓕 P _ := isLocallyBounded_leftProcess hE hEc
  rw [leftProcess_comp hV.cadlag hc] at hH hHb
  filter_upwards [hI.jump_ae_eq hH hHb, hV.equation] with ω h1 h2 t
  have e : leftProcess V (t, ω) = v₀ + leftProcess (I _) (t, ω) :=
    (congrArg (Function.leftLim · t) (funext h2)).trans
      (congrFun (leftProcess_comp (hI.cadlag _ hH hHb) (continuous_const_add v₀)) (t, ω))
  have h3 : I (fun z ↦ exposure m b F (leftProcess V z)) t ω - leftProcess (I _) (t, ω)
      = exposure m b F (leftProcess V (t, ω)) * (R t ω - leftProcess R (t, ω)) := h1 t
  linear_combination h2 t - e + h3

/-- **The floor holds.** Let the initial wealth be above the floor `F`, and let the stock almost
surely never fall by the fraction `1 / m` or more at one jump. Then almost surely the wealth stays
above the floor at all times. The cushion of a fund which would sell short below the floor is a
stochastic exponential with jumps above `-1`. So that fund stays above the floor, where the two
rules agree, and by uniqueness it is the insured fund. -/
theorem IsFund.floor_lt (hR : IsIntegrator 𝓕 P R) (hv : F < v₀)
    (hV : IsFund 𝓕 P R m b F v₀ V)
    (hjump : ∀ᵐ ω ∂P, ∀ t, -1 < m * (R t ω - leftProcess R (t, ω))) :
    ∀ᵐ ω ∂P, ∀ t, F < V t ω := by
  -- the fund which would go short below the floor
  set e := rawExposure m b F with he
  have hel : LipschitzWith (max m b) e := lipschitzWith_rawExposure m b F
  obtain ⟨U, hU⟩ := exists_isSemimartingaleEquationSolution (ι := Unit) (κ := Unit)
    (Z := fun _ ↦ R) (J := fun _ _ _ ↦ v₀) (fun _ ↦ hR) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ .const) (isLipschitz hel)
  obtain ⟨hUa, hUc, hUe⟩ := (solution_iff (V := U ()) hel).1 hU
  set I := stochInt 𝓕 P R
  have hI : IsIntegralOperator 𝓕 P R I := hR.isIntegralOperator_stochInt
  -- its cushion is a stochastic exponential
  let C : ℝ≥0 → Ω → ℝ := fun t ω ↦ U () t ω - F
  let H : ℝ≥0 × Ω → ℝ := fun z ↦ e (leftProcess (U ()) z) / (leftProcess (U ()) z - F)
  have hCa : StronglyAdapted 𝓕 C := fun t ↦ (hUa t).sub stronglyMeasurable_const
  have hCc ω : IsCadlag (C · ω) := (hUc ω).sub .const
  have hC : leftProcess C = fun z ↦ leftProcess (U ()) z - F :=
    leftProcess_comp hUc (continuous_sub_right F)
  have hUm := stronglyMeasurable_leftProcess hUa hUc
  have hHm : StronglyMeasurable[𝓕.predictable] H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact ((hel.continuous.comp_stronglyMeasurable hUm).measurable.div
      (hUm.measurable.sub_const F)).stronglyMeasurable
  have hH z : H z ∈ Icc (0 : ℝ) m := rawExposure_div_mem m b F _
  have hHb : IsLocallyBounded 𝓕 P H :=
    isLocallyBounded_of_bounded fun z ↦ (abs_of_nonneg (hH z).1).trans_le (hH z).2
  have hCH : leftProcess C * H = fun z ↦ e (leftProcess (U ()) z) := by
    ext z
    rw [Pi.mul_apply, hC]
    exact rawExposure_div_mul m b F _
  have hY := hI.assoc hHm hHb
  have hYa := hI.adapted H hHm hHb
  have hYc := hI.cadlag H hHm hHb
  have h0 : ∀ᵐ ω ∂P, U () 0 ω = v₀ := by
    have hHC : IsLocallyBounded 𝓕 P (leftProcess C) := isLocallyBounded_leftProcess hCa hCc
    filter_upwards [hUe, hI.zero_ae_eq ((stronglyMeasurable_leftProcess hCa hCc).mul hHm)
      (hHC.mul hHb)] with ω h1 h2
    rw [h1 0, ← hCH, h2, add_zero]
  have hpos : ∀ᵐ ω ∂P, ∀ t, F < U () t ω := by
    filter_upwards [(eq_add_integral_iff_eq_mul_stochasticExp hY hYa hYc hCa hCc).1 (by
        filter_upwards [hUe, h0] with ω h1 h2 t
        simp only [C, hCH, h1 t, h2]
        ring), h0, ae_stochasticExp_pos_iff hY hYa hYc, hI.jump_ae_eq hHm hHb, hjump]
      with ω h1 h2 h3 h4 h5 t
    have h6 := (h3.1.2 fun t ↦ ?_) t
    · have h7 := h1 t
      simp only [C, h2] at h7
      exact sub_pos.1 (h7 ▸ mul_pos (sub_pos.2 hv) h6)
    · refine lt_of_lt_of_eq ?_ (h4 t).symm
      rcases le_total 0 (R t ω - leftProcess R (t, ω)) with h7 | h7
      · exact neg_one_lt_zero.trans_le (mul_nonneg (hH _).1 h7)
      · exact (h5 t).trans_le (mul_le_mul_of_nonpos_right (hH _).2 h7)
  -- above the floor the two rules agree, so this fund is the insured one
  have hE : IsFund 𝓕 P R m b F v₀ (U ()) := by
    refine ⟨hUa, hUc, ?_⟩
    have hc := (lipschitzWith_exposure m b F).continuous
    have h1 := hI.leftProcess_ae_eq (Z := fun t ω ↦ e (U () t ω))
      (W := fun t ω ↦ exposure m b F (U () t ω))
      (fun t ↦ hel.continuous.comp_stronglyMeasurable (hUa t))
      (fun ω ↦ (hUc ω).continuous_comp hel.continuous)
      (fun t ↦ hc.comp_stronglyMeasurable (hUa t)) (fun ω ↦ (hUc ω).continuous_comp hc) (by
        filter_upwards [hpos] with ω h t
        refine (max_eq_right (le_min ?_ ?_)).symm
        · exact mul_nonneg m.coe_nonneg (sub_nonneg.2 (h t).le)
        · exact mul_nonneg b.coe_nonneg (le_max_right _ _))
    rw [leftProcess_comp hUc hel.continuous, leftProcess_comp hUc hc] at h1
    filter_upwards [hUe, h1] with ω h2 h3 t
    rw [h2 t, h3 t]
  filter_upwards [hV.ae_eq hR hE, hpos] with ω h1 h2 t
  exact (h2 t).trans_eq (h1 t).symm

/-- **The gap risk.** Almost surely, for all `t`: if the wealth is above the floor just before `t`
and the cap does not bind, then a fall of the price at `t` by more than the fraction `1 / m` takes
the wealth below the floor. -/
theorem IsFund.lt_floor_of_jump (hR : IsIntegrator 𝓕 P R) (hV : IsFund 𝓕 P R m b F v₀ V) :
    ∀ᵐ ω ∂P, ∀ t, F < leftProcess V (t, ω) →
      m * (leftProcess V (t, ω) - F) ≤ b * leftProcess V (t, ω) →
      m * (R t ω - leftProcess R (t, ω)) < -1 → V t ω < F := by
  filter_upwards [hV.jump hR] with ω h t h1 h2 h3
  have h4 : 0 < leftProcess V (t, ω) - F := sub_pos.2 h1
  have h5 : exposure m b F (leftProcess V (t, ω)) = m * (leftProcess V (t, ω) - F) := by
    rw [exposure, min_eq_left (h2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      b.coe_nonneg)), max_eq_right (mul_nonneg m.coe_nonneg h4.le)]
  rw [h t, h5]
  nlinarith

/-- **Small errors of the model make small errors of the wealth.** If the returns `Rn a` tend to `R`
in the semimartingale topology, all of them integrators, then so do the wealth processes. In
particular the largest difference of the wealths up to a date tends to `0` in probability. -/
theorem tendsto_fund {α : Type*} {l : Filter α} {Rn Vn : α → ℝ≥0 → Ω → ℝ}
    (hR : IsIntegrator 𝓕 P R) (hRn : ∀ a, IsIntegrator 𝓕 P (Rn a))
    (h : TendstoEmery 𝓕 P Rn l R) (hV : IsFund 𝓕 P R m b F v₀ V)
    (hVn : ∀ a, IsFund 𝓕 P (Rn a) m b F v₀ (Vn a)) : TendstoEmery 𝓕 P Vn l V := by
  have hL := isLipschitz (𝓕 := 𝓕) (P := P) (lipschitzWith_exposure m b F)
  have hV' := isFund_iff.1 hV
  exact hV'.tendstoEmery (fun _ ↦ hR) (fun a _ ↦ hRn a) (fun _ ↦ hL)
    (fun a ↦ isFund_iff.1 (hVn a)) (hL.adapted _ hV'.adapted hV'.cadlag)
    (hL.cadlag _ hV'.adapted hV'.cadlag) (fun _ ↦ tendstoEmery_const _) (fun _ ↦ h)
    (fun _ _ ↦ tendstoUcp_const _) ()

end

/-- **The numbers**: wealth `100`, floor `90`, cap `3/2` and a crash of `20%`. With the multiplier
`4` the fund holds `40` in the stock and has `92` after the crash. With the multiplier `6` it holds
`60` and has `88`, less than the floor. The formula is the one of `IsFund.jump`. -/
theorem wealth_after_crash : 100 + exposure 4 (3 / 2) 90 100 * (-1 / 5) = 92 ∧
    100 + exposure 6 (3 / 2) 90 100 * (-1 / 5) = 88 := by
  constructor <;> norm_num [exposure]

/-! ### A stock with crashes -/

section JumpDiffusion

variable [𝓕.IsComplete P] {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {Λ : ℝ≥0}
  {ν : Measure ℝ} {r σ k : ℝ}

private lemma returns_eq (r σ k : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) :
    jumpDiffusionReturns r σ k W N J = (r - k) • (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) + σ • W
      + fun t ↦ compoundSum (N t) fun i ω ↦ Real.exp (J i ω) - 1 := rfl

/-- **The floor holds if no crash is too large.** The discounted stock follows a jump-diffusion,
whose jumps have the relative size `e^x - 1` with `x` drawn from `ν`. If `ν` gives no weight to
falls by the fraction `1 / m` or more, and the initial wealth is above the floor `F`, then
almost surely the wealth stays above the floor at all times. The volatility and the drift do not
matter. -/
theorem floor_lt_jumpDiffusion [IsProbabilityMeasure ν] (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hv : F < v₀) (hν : ν {x | m * (Real.exp x - 1) ≤ -1} = 0)
    (hV : IsFund 𝓕 P (jumpDiffusionReturns r σ k W N J) m b F v₀ V) :
    ∀ᵐ ω ∂P, ∀ t, F < V t ω := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hR := h.isIntegrator_returns r σ k
  refine hV.floor_lt hR hv ?_
  have hmR := hR.const_smul (m : ℝ)
  have hI := hmR.isIntegralOperator_stochInt
  have e : (m : ℝ) • jumpDiffusionReturns r σ k W N J = fun t ω ↦ m * (r - k) * t + m * σ * W t ω
      + compoundSum (N t) (fun i ω ↦ m * (Real.exp (J i ω) - 1)) ω := by
    ext t ω
    simp only [Pi.smul_apply, smul_eq_mul, jumpDiffusionReturns, compoundSum, ← Finset.mul_sum]
    ring
  -- the leveraged position `m R` is never ruined
  have h1 (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0),
      0 < stochasticExp (stochInt 𝓕 P ((m : ℝ) • jumpDiffusionReturns r σ k W N J))
        ((m : ℝ) • jumpDiffusionReturns r σ k W N J) t ω := by
    have h2 := h.measure_exists_stochasticExp_nonpos (f := fun x ↦ m * (Real.exp x - 1))
      (by fun_prop) e hI n
    rw [measureReal_def, hν] at h2
    simpa [ae_iff] using h2
  filter_upwards [ae_all_iff.2 h1, ae_stochasticExp_pos_iff hI hmR.adapted hmR.cadlag]
    with ω h2 h3 t
  have h4 := h3.1.1 (fun t ↦ have ⟨n, hn⟩ := exists_nat_ge t; h2 n t hn) t
  have h5 : leftProcess ((m : ℝ) • jumpDiffusionReturns r σ k W N J) (t, ω)
      = m * leftProcess (jumpDiffusionReturns r σ k W N J) (t, ω) :=
    congrFun (leftProcess_comp hR.cadlag (continuous_const_mul (m : ℝ))) (t, ω)
  rw [h5] at h4
  exact h4.trans_eq (mul_sub _ _ _).symm

/-- **Errors in the volatility and in the drift.** The discounted stock follows a jump-diffusion. If
the estimates `σn a` and `kn a` tend to the true volatility `σ` and the true drift correction `k`,
then the largest difference up to `T` between the wealth in the model and the true wealth tends to
`0` in probability. -/
theorem tendsto_fund_jumpDiffusion {α : Type*} {l : Filter α} {σn kn : α → ℝ}
    {Vn : α → ℝ≥0 → Ω → ℝ} (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (hσ : Tendsto σn l (𝓝 σ)) (hk : Tendsto kn l (𝓝 k))
    (hV : IsFund 𝓕 P (jumpDiffusionReturns r σ k W N J) m b F v₀ V)
    (hVn : ∀ a, IsFund 𝓕 P (jumpDiffusionReturns r (σn a) (kn a) W N J) m b F v₀ (Vn a))
    (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun a ↦ P {ω | ε ≤ supUpTo T (Vn a - V) ω}) l (𝓝 0) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 : IsIntegrator 𝓕 P fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) := isIntegrator_time
  have h2 : IsIntegrator 𝓕 P W := by
    simpa using isIntegrator_drift_brownian h.brownian h.continuous 0 1
  refine (tendsto_fund (h.isIntegrator_returns r σ k) (fun a ↦ h.isIntegrator_returns r _ _) ?_ hV
    hVn).tendstoUcp T ε hε
  simp only [returns_eq]
  exact ((h1.tendstoEmery_smul (hk.const_sub r)).add (h2.tendstoEmery_smul hσ)).add
    (tendstoEmery_const _)

/-- The law of a jump of the log-price: each crash takes `20%` off the price. -/
noncomputable def crash : Measure ℝ := Measure.dirac (Real.log (4 / 5))

instance : IsProbabilityMeasure crash := by unfold crash; infer_instance

/-- **Multiplier four and crashes of `20%`**: the floor holds almost surely at all times. -/
theorem floor_lt_multiplier_four (h : JumpDiffusionDrivers P 𝓕 W N J Λ crash)
    (hv : F < v₀) (hV : IsFund 𝓕 P (jumpDiffusionReturns r σ k W N J) 4 b F v₀ V) :
    ∀ᵐ ω ∂P, ∀ t, F < V t ω := by
  refine floor_lt_jumpDiffusion h hv ?_ hV
  rw [crash, Measure.dirac_apply' _ (measurableSet_le (by fun_prop) measurable_const)]
  refine indicator_of_notMem (fun h' ↦ ?_) _
  rw [mem_ofPred_eq, Real.exp_log (by norm_num)] at h'
  norm_num at h'

/-- **The model exists**, for all rates of the crashes, volatilities and drifts: a stock with
crashes of `20%` and an insured fund which holds it. -/
theorem exists_fund_jumpDiffusion (Λ : ℝ≥0) (r σ k : ℝ) (m b : ℝ≥0) (F v₀ : ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) (V : ℝ≥0 → Ω → ℝ),
      𝓕.IsComplete P ∧ JumpDiffusionDrivers P 𝓕 W N J Λ crash ∧
        IsFund 𝓕 P (jumpDiffusionReturns r σ k W N J) m b F v₀ V := by
  obtain ⟨Ω, mΩ, P, 𝓕, W, N, J, hP, hc, h⟩ := exists_jumpDiffusionDrivers Λ crash
  obtain ⟨V, hV⟩ := exists_fund (h.isIntegrator_returns r σ k) m b F v₀
  exact ⟨Ω, mΩ, P, 𝓕, W, N, J, V, hc, h, hV⟩

end JumpDiffusion

end MathFinLib.Examples.PortfolioInsurance
