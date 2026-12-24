/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# Quoting a new claim in a market whose prices jump

A market trades finitely many assets whose prices may jump. An exchange lists a new claim, for
example a digital, and quotes a price `C t` for it until it is settled at `T`. Anybody may now trade
the claim together with the assets. Which quotes leave no free lunch with vanishing risk?

* **The quotes.** Precisely the conditional means `C t = E_Q[C T | 𝓕 t]` under some local pricing
  law `Q` of the assets. The law may be chosen by the exchange, and it has to be the same at all
  times. So a model which prices by an expected value is not a convention: every safe quote is of
  this kind, among the bounded quotes which are semimartingales.
* **The limit.** If the capital `x` and an admissible strategy in the assets pay at least the claim
  at `T`, then the first quote is not above `x` with certainty.

All prices and the quotes are discounted. The quotes are bounded, as those of a digital or of a put,
and the prices of the assets are locally bounded. Strategies are general predictable ones, and their
losses are limited. Costs of trading are not included.

## Main results

* `quote_iff`: the quotes without a free lunch with vanishing risk.
* `quote_le_superhedge`: a superhedge bounds the first quote.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994]

## Tags

listing, digital option, arbitrage-free quote, local pricing law, superhedging, jump, JEL G13,
MSC 60G44, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.QuotedClaim

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsComplete P] {S : ι → ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {c : ℝ}

/-- The assets together with the new claim, which has the index `none`. -/
def listed (S : ι → ℝ≥0 → Ω → ℝ) (C : ℝ≥0 → Ω → ℝ) : Option ι → ℝ≥0 → Ω → ℝ :=
  fun o ↦ o.elim C S

omit [IsProbabilityMeasure P] [𝓕.IsComplete P] in
/-- A bounded quote has a mean under every probability. -/
private lemma integrable_quote (hC : IsIntegrator 𝓕 P C) (hc : ∀ t ω, |C t ω| ≤ c) (Q : Measure Ω)
    [IsProbabilityMeasure Q] (t : ℝ≥0) : Integrable (C t) Q :=
  .of_bound ((hC.adapted t).mono (𝓕.le t)).aestronglyMeasurable c (.of_forall (hc t))

/-- **The quotes without a free lunch with vanishing risk.** Let the prices `S i` of finitely many
assets be integrators and locally bounded, and let `C` be an integrator bounded by `c`, for a
complete filtration. Trading `C` with the assets gives no free lunch with vanishing risk on `[0, T]`
if and only if `C t` is the conditional mean of `C T` for all `t ≤ T`, under one equivalent local
martingale law of the assets. -/
theorem quote_iff (hS : ∀ i, IsIntegrator 𝓕 P (S i))
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hC : IsIntegrator 𝓕 P C) (hc : ∀ t ω, |C t ω| ≤ c) :
    Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P (listed S C) T) ↔
      ∃ Q ∈ localMartingaleLaws 𝓕 P fun i t ω ↦ S i (min t T) ω - S i 0 ω,
        ∀ t ≤ T, C t =ᵐ[P] Q[C T | 𝓕 t] := by
  have hS' (o : Option ι) : IsIntegrator 𝓕 P (listed S C o) := by
    cases o with
    | none => exact hC
    | some i => exact hS i
  have hb' (o : Option ι) :
      IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ listed S C o t ω - listed S C o 0 ω) := by
    cases o with
    | none => exact isLocallyBounded_of_bounded fun z ↦
        (abs_sub _ _).trans (add_le_add (hc z.1 z.2) (hc 0 z.2))
    | some i => exact hb i
  rw [← localMartingaleLaws_nonempty_iff_noFreeLunchVanishingRisk hS' hb']
  have hcad (ω : Ω) : IsCadlag fun t ↦ C (min t T) ω :=
    (hC.cadlag ω).comp_of_monotone_of_continuous (ψ := (min · T))
      (fun _ _ h ↦ min_le_min_right T h) (by fun_prop)
  have hi := integrable_quote hC hc
  constructor
  · rintro ⟨Q, hQ, hM⟩
    have := hQ.isProb
    refine ⟨Q, ⟨hQ, fun i ↦ hM (some i)⟩, fun t ht ↦ ?_⟩
    have h1 : IsLocalMartingale (fun t ω ↦ C (min t T) ω) 𝓕 Q := by
      have h := isLocalMartingale_add (hM none) (isLocalMartingale_const (hC.adapted 0))
      convert h using 1
      funext t ω
      simp [listed]
    have h2 : Martingale (fun t ω ↦ C (min t T) ω) 𝓕 Q :=
      Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1) h1)
        (fun t ↦ (hC.adapted _).mono (𝓕.mono (min_le_left t T)))
        fun _ ↦ ⟨fun _ ↦ c, integrable_const c, .of_forall fun ω i _ ↦ hc _ ω⟩
    have h3 := h2.condExp_ae_eq ht
    simp only [min_self, min_eq_left ht] at h3
    exact hQ.ac'.ae_eq h3.symm
  · rintro ⟨Q, ⟨hQ, hM⟩, h⟩
    have := hQ.isProb
    refine ⟨Q, hQ, fun o ↦ ?_⟩
    cases o with
    | some i => exact hM i
    | none =>
      have h1 : Martingale (fun t ↦ C (min t T)) 𝓕 Q := by
        refine martingale_min_iff.mpr ⟨fun t _ ↦ hC.adapted t, fun t _ ↦ hi Q t,
          fun s t hst ht ↦ ?_⟩
        refine (hQ.ac.ae_eq (h s (hst.trans ht))).trans ?_
        exact (condExp_condExp_of_le (𝓕.mono hst) (𝓕.le t)).symm.trans
          (condExp_congr_ae (hQ.ac.ae_eq (h t ht)).symm)
      exact ProbabilityTheory.Martingale.IsLocalMartingale
        (h1.sub (martingale_const_fun 𝓕 Q (hC.adapted 0) (hi Q 0))) fun ω ↦ (hcad ω).sub .const

/-- **A superhedge bounds the first quote.** If in addition the capital `x` and an admissible gain
of the assets are together at least `C T`, then a market with the quote `C` and without a free lunch
with vanishing risk quotes `C 0 ≤ x` with positive probability. -/
theorem quote_le_superhedge
    (hb : ∀ i, IsLocallyBounded 𝓕 P (Function.uncurry fun t ω ↦ S i t ω - S i 0 ω))
    (hC : IsIntegrator 𝓕 P C) (hc : ∀ t ω, |C t ω| ≤ c)
    (h : Payoff.NoFreeLunchVanishingRisk P (admissibleGains 𝓕 P (listed S C) T)) {x : ℝ}
    {g : Ω → ℝ} (hg : g ∈ admissibleGains 𝓕 P S T) (hx : ∀ᵐ ω ∂P, C T ω ≤ x + g ω) :
    ¬ ∀ᵐ ω ∂P, x < C 0 ω := by
  intro hlt
  have hS := isIntegrator_of_mem_admissibleGains hg
  obtain ⟨Q, hQ, he⟩ := (quote_iff hS hb hC hc).1 h
  have := hQ.1.isProb
  have hi := integrable_quote hC hc Q
  obtain ⟨hgi, hg0⟩ := (separatingLaws_admissibleGains hS hb ▸ hQ :
    Q ∈ Payoff.separatingLaws P (admissibleGains 𝓕 P S T)).2 g hg
  have h1 : ∫ ω, C 0 ω ∂Q ≤ x := calc
    ∫ ω, C 0 ω ∂Q = ∫ ω, C T ω ∂Q := by
      rw [integral_congr_ae (hQ.1.ac.ae_eq (he 0 zero_le)), integral_condExp (𝓕.le 0)]
    _ ≤ ∫ ω, (x + g ω) ∂Q :=
      integral_mono_ae (hi T) ((integrable_const x).add hgi) (hQ.1.ac.ae_le hx)
    _ ≤ x := by
      rw [integral_add (integrable_const x) hgi]
      simpa using hg0
  have h2 : ∫ ω, (C 0 ω - x) ∂Q ≤ 0 := by
    rw [integral_sub (hi 0) (integrable_const x)]
    simpa using h1
  have h3 : ∀ᵐ ω ∂Q, x < C 0 ω := hQ.1.ac.ae_le hlt
  have h4 := (integral_eq_zero_iff_of_nonneg_ae (h3.mono fun ω hω ↦ (sub_pos.2 hω).le)
    ((hi 0).sub (integrable_const x))).1
      (h2.antisymm (integral_nonneg_of_ae (h3.mono fun ω hω ↦ (sub_pos.2 hω).le)))
  obtain ⟨ω, h5, h6⟩ := (h3.and h4).exists
  exact (sub_pos.2 h5).ne' h6

end MathFinLib.Examples.QuotedClaim
