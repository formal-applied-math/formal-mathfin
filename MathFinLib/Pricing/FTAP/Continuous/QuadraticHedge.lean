/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Pricing.VarianceOptimalHedge
public import MathFinLib.Probability.Martingales.Semimartingale.KunitaWatanabe

/-!
# Variance-optimal hedging under a martingale measure

Let the prices `S¹, …, Sᵈ` be locally square-integrable local martingales for the probability `P`.
The paths may jump. A strategy is admitted if its gain `∫ H dS` is a square-integrable martingale,
that is, bounded in `L²` over all times. This is no restriction for a claim due at `T`: a gain which
is a martingale up to `T` with a value in `L²` is admitted after it is stopped at `T`
(`mem_squareIntegrableGains_iff`). Which initial capital and which strategy leave the smallest mean
square error `E(X - c - ∫₀ᵀ H dS)²` for a claim `X ∈ L²`?

* **There is exactly one best capital and one best gain for every claim in `L²`**
  (`exists_forall_isVarianceOptimal_iff`), and the claim need not be known at `T`. Several
  strategies can have the same gain.
* **It is read off the decomposition of Galtchouk, Kunita and Watanabe**: if
  `V t = V 0 + ∫₀ᵗ H dS + L t` is the decomposition of the value process, then the capital `E[V T]`
  and the gain `∫₀ᵀ H dS` are optimal, and nothing else is
  (`IsKunitaWatanabeDecomposition.isVarianceOptimal_iff`).
* **The remaining risk** is `Var(V 0) + E L_T²`
  (`IsKunitaWatanabeDecomposition.integral_sq_hedgingError_eq`). The first term is `0` if `𝓕 0` is
  trivial.
* **The hedge ratio for one price** is `d⟨V, S⟩ / d⟨S⟩` (`exists_isVarianceOptimal_of_bracket`).

The predicate `IsVarianceOptimal` is the one of `Pricing/VarianceOptimalHedge`, which treats finite
state spaces. `BrownianHedge` has the same theorem for prices which are Brownian integrals, with a
family of prices of any size. Here the prices are finitely many and the filtration is any one with
the usual conditions.

`P` has to be a pricing law: if the prices have a drift under the measure which defines the error,
the best hedge is in general a different one. The local risk minimisation of Föllmer and Schweizer,
which allows for a drift, is not covered.

## Main definitions

* `squareIntegrableGains`: the gains at `T` of the strategies whose gain is a square-integrable
  martingale.

## Main results

* `mem_squareIntegrableGains_iff`: the gains are the integrals which are martingales up to `T` with
  a value in `L²` at `T`.
* `IsKunitaWatanabeDecomposition.integral_sq_hedgingError_eq`: the error of each hedge.
* `IsKunitaWatanabeDecomposition.isVarianceOptimal_iff`: the optimal hedges.
* `isVarianceOptimal_iff_of_ae_eq_condExp`: only the part of the claim known at `T` matters.
* `exists_forall_isVarianceOptimal_iff`: existence and uniqueness for every claim in `L²`.
* `exists_isVarianceOptimal_of_bracket`: the hedge ratio for one price.

## References

* [H. Föllmer and D. Sondermann, *Hedging of non-redundant contingent
  claims*][FollmerSondermann1986]
* [H. Kunita and S. Watanabe, *On square integrable martingales*][KunitaWatanabe1967]

## Tags

variance-optimal hedging, mean-variance hedging, quadratic hedging, incomplete market, hedge ratio,
Galtchouk-Kunita-Watanabe decomposition, jumps, JEL G11, JEL G13, MSC 91G20, MSC 60G44, MSC 60H05
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B D L M V Y : ℝ≥0 → Ω → ℝ} {S : ι → ℝ≥0 → Ω → ℝ}
  {H : ι → ℝ≥0 × Ω → ℝ} {T : ℝ≥0} {X g : Ω → ℝ} {c : ℝ}

section Gains

variable [IsFiniteMeasure P] [𝓕.IsComplete P]

/-- The **square-integrable gains** at `T` of trading in the integrators `S i`: the final values
`∫₀ᵀ H dS` of the vector integrals which are square-integrable martingales. -/
def squareIntegrableGains (hS : ∀ i, IsIntegrator 𝓕 P (S i)) (T : ℝ≥0) :
    Submodule ℝ (Ω → ℝ) where
  carrier := {g | ∃ H Z, IsVectorIntegral 𝓕 P S H Z ∧ IsSquareIntegrable Z 𝓕 P ∧ g = Z T}
  zero_mem' := by
    have h := isVectorIntegral_simple hS 0
    have h1 : ∑ i, simpleInt ((0 : ι → SimpleProcess ℝ 𝓕) i) (S i) = fun _ _ ↦ 0 := by
      ext t ω
      simp [simpleInt]
    rw [h1] at h
    exact ⟨_, _, h, .const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨H, Y, hY, hYs, rfl⟩ ⟨G, Z, hZ, hZs, rfl⟩
    exact ⟨_, _, hY.add_smul hZ 1, hYs.add (hZs.smul 1), by simp⟩
  smul_mem' := by
    rintro a _ ⟨H, Y, hY, hYs, rfl⟩
    obtain ⟨G, hG⟩ := hY.exists_smul a
    exact ⟨G, _, hG, hYs.smul a, rfl⟩

/-- **The square-integrable gains are the values at `T` of the integrals which are martingales up to
`T` with a value in `L²`**: `Z t = E[Z T | 𝓕 t]` for `t ≤ T`. Nothing more is asked of the integral
after `T`, because the strategy can be stopped at `T`. -/
theorem mem_squareIntegrableGains_iff (hS : ∀ i, IsIntegrator 𝓕 P (S i)) :
    g ∈ squareIntegrableGains hS T ↔ ∃ H Z, IsVectorIntegral 𝓕 P S H Z ∧
      (∀ t ≤ T, Z t =ᵐ[P] P[Z T | 𝓕 t]) ∧ MemLp (Z T) 2 P ∧ g = Z T := by
  refine ⟨fun ⟨H, Z, hZ, hZs, h⟩ ↦
    ⟨H, Z, hZ, fun t ht ↦ (hZs.martingale.2 t T ht).symm, hZs.memLp_two T, h⟩,
    fun ⟨H, Z, hZ, hm, h2, h⟩ ↦ ?_⟩
  have hZT := hZ.stoppedProcess (isStoppingTime_const 𝓕 T)
  have e (t : ℝ≥0) : stoppedProcess Z (fun _ ↦ (T : WithTop ℝ≥0)) t = Z (min t T) := by
    ext ω
    simp only [stoppedProcess, ← WithTop.coe_min, coe_untopA]
  refine ⟨_, _, hZT, isSquareIntegrable_of_ae_eq_condExp h2 hZT.adapted hZT.cadlag fun t ↦ ?_, by
    rw [e, min_self, h]⟩
  rw [e]
  rcases le_total t T with ht | ht
  · rw [min_eq_left ht]
    exact hm t ht
  · rw [min_eq_right ht, condExp_of_stronglyMeasurable (𝓕.le t) ((hZ.adapted T).mono (𝓕.mono ht))
      (h2.integrable one_le_two)]

/-- A square-integrable gain is in `L²`. -/
theorem memLp_two_of_mem_squareIntegrableGains (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hg : g ∈ squareIntegrableGains hS T) : MemLp g 2 P := by
  obtain ⟨-, Z, -, hZ, rfl⟩ := hg
  exact hZ.memLp_two T

/-- **Only the part of a claim that is known at `T` matters for the hedge**: a claim `X ∈ L²` has
the same variance-optimal hedges as its conditional expectation `U = E[X | 𝓕 T]`. -/
theorem isVarianceOptimal_iff_of_ae_eq_condExp (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hX : MemLp X 2 P) {U : Ω → ℝ} (hU : U =ᵐ[P] P[X | 𝓕 T]) :
    IsVarianceOptimal P (squareIntegrableGains hS T) X c g ↔
      IsVarianceOptimal P (squareIntegrableGains hS T) U c g := by
  have key (a : ℝ) {f : Ω → ℝ} (hf : f ∈ squareIntegrableGains hS T) :
      ∫ ω, (X ω - (a + f ω)) ^ 2 ∂P
        = ∫ ω, (X ω - P[X | 𝓕 T] ω) ^ 2 ∂P + ∫ ω, (U ω - (a + f ω)) ^ 2 ∂P := by
    obtain ⟨G, Z, hZ, hZs, rfl⟩ := hf
    refine (integral_sq_sub_eq_add_condExp (𝓕.le T) hX (f := fun ω ↦ a + Z T ω)
      (stronglyMeasurable_const.add (hZ.adapted T))
      ((memLp_const a).add (hZs.memLp_two T))).trans ?_
    exact congrArg _ (integral_congr_ae (hU.mono fun ω h1 ↦ by simp [h1]))
  refine and_congr_right fun hg ↦ forall_congr' fun a ↦ forall₂_congr fun f hf ↦ ?_
  rw [key c hg, key a hf]
  exact add_le_add_iff_left _

end Gains

section Hedge

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]

/-- **The mean square error of every hedge**: for a capital `c` and a square-integrable gain `g`,
`E(V_T - (c + g))² = Var(V 0) + (E[V_T] - c)² + E(Y_T - g)² + E L_T²`, where
`V t = V 0 + Y t + L t` is the decomposition of the value process. -/
theorem IsKunitaWatanabeDecomposition.integral_sq_hedgingError_eq
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) (c : ℝ)
    (hg : g ∈ squareIntegrableGains h.isVectorIntegral.integrator T) :
    ∫ ω, (V T ω - (c + g ω)) ^ 2 ∂P = Var[V 0; P] + (∫ ω, V T ω ∂P - c) ^ 2
      + ∫ ω, (Y T ω - g ω) ^ 2 ∂P + ∫ ω, L T ω ^ 2 ∂P := by
  obtain ⟨G, Z, hZ, hZs, rfl⟩ := hg
  have h0 := hV.memLp_two 0
  have h1 : ∫ ω, V T ω ∂P = ∫ ω, V 0 ω ∂P := by
    simpa using (hV.martingale.setIntegral_eq (zero_le (a := T)) MeasurableSet.univ).symm
  have h2 : ∫ ω, (V 0 ω - c) ^ 2 ∂P = Var[V 0; P] + (∫ ω, V T ω ∂P - c) ^ 2 := by
    have h3 := variance_eq_sub (h0.sub (memLp_const c))
    have h4 : Var[V 0 - fun _ ↦ c; P] = Var[V 0; P] :=
      variance_sub_const h0.aestronglyMeasurable c
    have h5 : ∫ ω, (V 0 ω - c) ∂P = ∫ ω, V 0 ω ∂P - c := by
      rw [integral_sub (h0.integrable one_le_two) (integrable_const c)]
      simp
    simp only [h4, Pi.sub_apply, Pi.pow_apply, h5] at h3
    rw [h1]
    linarith
  rw [← h2, ← h.integral_sq_sub_eq hV hS hSa hSc hZ hZs stronglyMeasurable_const (memLp_const c) T]
  simp only [sub_sub]

/-- **The best hedge is given by the decomposition of the value process**, and it is the only one: a
capital `c` and a square-integrable gain `g` are variance-optimal for `V T` iff `c = E[V T]` and
`g = ∫₀ᵀ H dS` almost surely. -/
theorem IsKunitaWatanabeDecomposition.isVarianceOptimal_iff
    (h : IsKunitaWatanabeDecomposition 𝓕 P S V H Y L) (hV : IsSquareIntegrable V 𝓕 P)
    (hS : ∀ i, IsLocalMartingale (S i) 𝓕 P) (hSa : ∀ i, StronglyAdapted 𝓕 (S i))
    (hSc : ∀ i ω, IsCadlag (S i · ω)) :
    IsVarianceOptimal P (squareIntegrableGains h.isVectorIntegral.integrator T) (V T) c g ↔
      g ∈ squareIntegrableGains h.isVectorIntegral.integrator T ∧ c = ∫ ω, V T ω ∂P ∧
        g =ᵐ[P] Y T := by
  have hY : Y T ∈ squareIntegrableGains h.isVectorIntegral.integrator T :=
    ⟨H, Y, h.isVectorIntegral, h.isSquareIntegrable_integral, rfl⟩
  have herr (c : ℝ) {g : Ω → ℝ} (hg : g ∈ squareIntegrableGains h.isVectorIntegral.integrator T) :=
    h.integral_sq_hedgingError_eq hV hS hSa hSc c hg
  refine and_congr_right fun hg ↦ ⟨fun h1 ↦ ?_, fun ⟨h1, h2⟩ c' f hf ↦ ?_⟩
  · have h2 := h1 (∫ ω, V T ω ∂P) (Y T) hY
    rw [herr c hg, herr _ hY] at h2
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, add_zero] at h2
    have h3 : 0 ≤ ∫ ω, (Y T ω - g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h4 := sq_nonneg (∫ ω, V T ω ∂P - c)
    refine ⟨(sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, ?_⟩
    have h5 := (integral_eq_zero_iff_of_nonneg (f := fun ω ↦ (Y T ω - g ω) ^ 2)
      (fun _ ↦ sq_nonneg _)
      (((h.isSquareIntegrable_integral.memLp_two T).sub
        (memLp_two_of_mem_squareIntegrableGains _ hg)).integrable_sq)).1
          (le_antisymm (by linarith) h3)
    exact h5.mono fun ω h6 ↦ (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)).symm
  · have h3 : ∫ ω, (Y T ω - g ω) ^ 2 ∂P = 0 :=
      integral_eq_zero_of_ae (h2.mono fun ω h3 ↦ by simp [h3])
    rw [herr c hg, herr c' hf, h1, h3, sub_self]
    linarith [sq_nonneg (∫ ω, V T ω ∂P - c'),
      integral_nonneg (μ := P) fun ω ↦ sq_nonneg (Y T ω - f ω)]

/-- **Every claim in `L²` has a variance-optimal hedge, and only one**, in prices which are locally
square-integrable local martingales under `P`: there is a gain `g` such that a capital `c'` and a
gain `g'` are optimal iff `c' = E[X]` and `g' = g` almost surely. The claim need not be known at
`T`. -/
theorem exists_forall_isVarianceOptimal_iff (hSi : ∀ i, IsIntegrator 𝓕 P (S i))
    (hS : ∀ i, IsLocallySquareIntegrable (S i) 𝓕 P) (hX : MemLp X 2 P) (T : ℝ≥0) :
    ∃ g ∈ squareIntegrableGains hSi T, ∀ c' g',
      IsVarianceOptimal P (squareIntegrableGains hSi T) X c' g' ↔
        g' ∈ squareIntegrableGains hSi T ∧ c' = ∫ ω, X ω ∂P ∧ g' =ᵐ[P] g := by
  obtain ⟨V, hV, hVX⟩ := exists_isSquareIntegrable_ae_eq_condExp (𝓕 := 𝓕) hX
  obtain ⟨H, Y, L, h⟩ := exists_isKunitaWatanabeDecomposition hS (fun i ↦ (hSi i).adapted)
    (fun i ↦ (hSi i).cadlag) hV
  refine ⟨Y T, ⟨H, Y, h.isVectorIntegral, h.isSquareIntegrable_integral, rfl⟩, fun c' g' ↦ ?_⟩
  rw [isVarianceOptimal_iff_of_ae_eq_condExp hSi hX (hVX T), h.isVarianceOptimal_iff hV
    (fun i ↦ (hS i).mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩) (fun i ↦ (hSi i).adapted)
    fun i ↦ (hSi i).cadlag,
    (integral_congr_ae (hVX T)).trans (integral_condExp (𝓕.le T))]

/-- **The hedge ratio for one price is `d⟨V, S⟩ / d⟨S⟩`**: let the price `M` be a locally
square-integrable local martingale with the predictable bracket `B = ⟨M⟩`, let `D = ⟨V, M⟩`, and let
`G` be predictable with `D_t = ∫₀ᵗ G dB` for all `t`, with finite integrals. Then the capital
`E[V T]` and the gain `∫₀ᵀ G dM` are variance-optimal for the claim `V T`. -/
theorem exists_isVarianceOptimal_of_bracket {G : ℝ≥0 × Ω → ℝ} (hV : IsSquareIntegrable V 𝓕 P)
    (hMi : IsIntegrator 𝓕 P M) (hM : IsLocallySquareIntegrable M 𝓕 P)
    (hB : IsPredictableBracket 𝓕 P M M B) (hBi : IsCadlagIncreasing 𝓕 B)
    (hD : IsPredictableBracket 𝓕 P V M D) (hG : StronglyMeasurable[𝓕.predictable] G)
    (h : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s, ‖G (s, ω)‖ₑ ∂hBi.pathMeasure t ω ≠ ∞ ∧
      D t ω = ∫ s, G (s, ω) ∂hBi.pathMeasure t ω) :
    ∃ Z, IsVectorIntegral 𝓕 P (fun _ : Unit ↦ M) (fun _ ↦ G) Z ∧ ∀ T,
      IsVarianceOptimal P (squareIntegrableGains (fun _ : Unit ↦ hMi) T) (V T) (∫ ω, V T ω ∂P)
        (Z T) := by
  have hMl : IsLocalMartingale M 𝓕 P := hM.mono fun _ h ↦ ⟨h.martingale, h.cadlag⟩
  obtain ⟨Y, L, hY⟩ := (exists_isKunitaWatanabeDecomposition_iff hB hBi hMl hMi.adapted hMi.cadlag
    hV hM hD hG).2 h
  exact ⟨Y, hY.isVectorIntegral, fun T ↦ (hY.isVarianceOptimal_iff hV (fun _ ↦ hMl)
    (fun _ ↦ hMi.adapted) fun _ ↦ hMi.cadlag).2
      ⟨⟨_, Y, hY.isVectorIntegral, hY.isSquareIntegrable_integral, rfl⟩, rfl, .rfl⟩⟩

end Hedge

end MathFinLib
