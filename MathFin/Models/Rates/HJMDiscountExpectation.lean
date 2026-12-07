/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFin.Models.Rates.HJMLogBondDynamics
public import MathFin.Models.Rates.HJMBond
public import MathFin.Probability.Brownian.Wiener.WienerIntegralIto
public import MathFin.Probability.Brownian.Wiener.WienerIntegralExpMoment

/-!
# The expected discount factor in an HJM model with deterministic volatility

The HJM drift condition makes the discounted bonds martingales, in particular
`𝔼[D(t)] = P(0,t)` for the discount factor `D(t) = exp(-∫₀ᵗ r)` (`P(t,t) = 1`). That is the
pricing hypothesis `hprice` of `value_fixedFlows_hjm`. This file proves it, **for a deterministic
integrated volatility**, from the log-bond dynamics at the fixed time `t`
(`HJMModel.log_bond_dynamics` at `T = t`):

  `∫₀ᵗ r_s ds = ∫₀ᵗ α*(s,t) ds + (∫ σ*(·,t) dB)_t - log P(0,t)`.

Under the integrated drift condition `α*(s,t) = ½σ*(s,t)²` and `σ*(s,t) = F(s)` deterministic with
`F ∈ L²((0,H])`, the Itô integral of `F` is the Wiener integral of `F`
(`wienerIntegralLp_eq_itoIntegralCLM`), so `D(t) = exp(-(m + W))` with `m = ½∫F² - log P(0,t)`
and `W` the Wiener integral of `F`, whose exponential moment is
`integral_exp_neg_add_mul_wienerIntegralLp`; the result is `𝔼[D(t)] = P(0,t)`.

**Hypotheses of `integral_discount_eq`**: those of `log_bond_dynamics` (the integrability of the
family of truncated volatilities, of its representatives and of the stochastic terms), the drift
condition in integrated form for `s ∈ (0,t]` and almost every scenario, and that the integrated
volatility is deterministic, `σ*(s,t) = F(s)` for every `s` and every scenario (so `F` vanishes
from `t` on, where `σ*(s,t) = 0`). The integrability hypotheses are not assumed in the corollary
`integral_discount_eq_of_detVol` of `Models/Rates/HJMDeterministicVol.lean`, where the volatility
itself is deterministic, and the Ho–Lee model (`F(s) = σ(t − s)` on `(0,t]`) satisfies every
hypothesis (`Models/Rates/HJMHoLee.lean`). Without the determinism the conclusion is the
martingale property of the discounted bond, which needs the Itô formula for the exponential and
is not proved.

## Main results

* `coeFn_detEmbed`: the deterministic embedding of `f ∈ L²((0,H])`, `f = F` a.e., is `(s, ω) ↦ F s`
  a.e.
* `HJMModel.integral_discount_eq`: `𝔼[D(t)] = P(0,t)` under the hypotheses above.
* `Contracts.value_fixedFlows_hjm_of_driftCondition`: `value_fixedFlows_hjm` without its pricing
  hypothesis, the hypotheses above holding at each payment date.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1

## Tags

Heath–Jarrow–Morton, drift condition, discount factor, Wiener integral, exponential moment,
JEL E43, MSC 91G30
-/

@[expose] public section

open MathFin.ItoIntegralL2 (natFiltration)
open MathFin.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFin
namespace HJM

open ItoIntegralL2 ItoIntegralProcessGeneral StochasticFubini WienerIntegralL2

section Embedding

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The deterministic embedding is the process `(s, ω) ↦ F s`**: if the kernel `f ∈ L²((0,H])`
is `F` almost everywhere, `detEmbed f` is `(s, ω) ↦ F s` almost everywhere. -/
theorem coeFn_detEmbed (H : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H))} {F : ℝ → ℝ}
    (hf : ⇑f =ᵐ[volume.restrict (Ioc (0 : ℝ) H)] F) :
    ⇑(WienerIntegralIto.detEmbed (μ := μ) H hBmeas f)
      =ᵐ[trimMeasureT (μ := μ) H (natFiltration hBmeas)] fun p ↦ F (p.1 : ℝ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hBmeas).predictable
  have hcoe := WienerIntegralIto.measurePreserving_coe_timeMeasureHorizon H
  have hfst := WienerIntegralIto.measurePreserving_fst_trimMeasure (μ := μ) H hBmeas
  have h1 : ⇑(Lp.compMeasurePreserving ((↑) : ℝ≥0 → ℝ) hcoe f)
      =ᵐ[timeMeasureT H] fun s ↦ F (s : ℝ) :=
    (Lp.coeFn_compMeasurePreserving f hcoe).trans (hcoe.quasiMeasurePreserving.ae_eq_comp hf)
  exact (Lp.coeFn_compMeasurePreserving _ hfst).trans (hfst.quasiMeasurePreserving.ae_eq_comp h1)

end Embedding

namespace HJMModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBmeas : ∀ t, Measurable (B t)} {H : ℝ≥0}
  (M : HJMModel μ hB hBmeas H)

/-- The integrated volatility of a bond that has matured is zero: `σ*(s,t) = 0` for `s ≥ t`. -/
lemma starVol_of_ge {s t : ℝ≥0} (h : t ≤ s) (ω : Ω) : M.starVol s t ω = 0 := by
  simp [starVol, Ioc_eq_empty (not_lt.2 h)]

/-- **The expected discount factor is the initial bond price** (deterministic integrated
volatility). Let `t ≤ H`, `P(0,t) = P` deterministic, and suppose the integrated drift condition
`α*(s,t) = ½σ*(s,t)²` for `s ∈ (0,t]` almost surely, and `σ*(s,t) = F(s)` deterministic with
`F ∈ L²((0,H])`, for every `s` (so `F` vanishes from `t` on, where `σ*(s,t) = 0`). Under the
integrability hypotheses of `log_bond_dynamics` at `T = t`, `𝔼[exp(-∫₀ᵗ f(s,s) ds)] = P`. This is
the pricing hypothesis of `value_fixedFlows_hjm`. -/
theorem integral_discount_eq {t : ℝ≥0} (htH : t ≤ H) {P : ℝ} (hP : ∀ ω, M.bond 0 t ω = P)
    (hα : ∀ᵐ ω ∂μ, IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ M.drift p.1 p.2 ω)
      (Ioc 0 t ×ˢ Ioc 0 t) (timeMeasure.prod timeMeasure))
    (hφ : Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 t)))
    (hψ : JointIntegrable M.truncVol (timeMeasure.restrict (Ioc 0 t))
      (trimMeasureT (μ := μ) H (natFiltration hBmeas)))
    (hX : JointIntegrable (fun w ω ↦ M.stochTerm (min w t) w ω)
      (timeMeasure.restrict (Ioc 0 t)) μ)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Ioc (0 : ℝ) H)))
    (hdet : ∀ (s : ℝ≥0) ω, M.starVol s t ω = F s)
    (hcond : ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 t, M.starDrift s t ω = M.starVol s t ω ^ 2 / 2) :
    ∫ ω, M.discount t ω ∂μ = P := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hPpos : 0 < P := by
    have := M.bond_pos 0 t ω₀
    rwa [hP ω₀] at this
  obtain ⟨f, hf⟩ : ∃ f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)), f = hF.toLp F := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = WienerIntegralIto.detEmbed (μ := μ) H hBmeas f := ⟨_, rfl⟩
  have hfF : ⇑f =ᵐ[volume.restrict (Ioc (0 : ℝ) H)] F := by
    rw [hf]
    exact hF.coeFn_toLp
  have hgF : ⇑g =ᵐ[trimMeasureT (μ := μ) H (natFiltration hBmeas)] fun p ↦ F (p.1 : ℝ) := by
    rw [hgdef, hf]
    exact coeFn_detEmbed (μ := μ) H hBmeas hF.coeFn_toLp
  have hg : ⇑g =ᵐ[trimMeasureT (μ := μ) H (natFiltration hBmeas)]
      fun p ↦ M.starVol p.1 t p.2 :=
    hgF.mono fun p h ↦ h.trans (hdet p.1 p.2).symm
  have hvan : ∀ᵐ p ∂(trimMeasureT (μ := μ) H (natFiltration hBmeas)), t < p.1 → g p = 0 :=
    hg.mono fun p h hp ↦ by rw [h]; exact M.starVol_of_ge hp.le _
  have hI : itoProcessCLM hB H t hBmeas g = wienerIntegralLp B hB H f := by
    rw [← itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after hB H t htH hBmeas g hvan, hgdef]
    exact (DFunLike.congr_fun (WienerIntegralIto.wienerIntegralLp_eq_itoIntegralCLM hB H hBmeas)
      f).symm
  have hdyn := M.log_bond_dynamics (T := t) le_rfl htH hα hφ hψ hX g hg
  rw [hI] at hdyn
  -- the deterministic integrals
  have hcoe := WienerIntegralIto.measurePreserving_coe_timeMeasureHorizon t
  have hint : Integrable (fun x : ℝ ↦ F x ^ 2) (volume.restrict (Ioc (0 : ℝ) t)) :=
    hF.integrable_sq.mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 htH)) le_rfl)
  have hFint : IntegrableOn (fun s : ℝ≥0 ↦ F s ^ 2) (Ioc 0 t) timeMeasure :=
    (hcoe.integrable_comp_emb ItoIntegralL2.measurableEmbedding_nnrealCoe).2 hint
  have hQ : ∫ x in Ioc (0 : ℝ) H, f x ^ 2 = ∫ s in Ioc 0 t, F s ^ 2 ∂timeMeasure := by
    have e1 : ∫ x in Ioc (0 : ℝ) H, f x ^ 2 = ∫ x in Ioc (0 : ℝ) H, F x ^ 2 :=
      integral_congr_ae (hfF.mono fun x hx ↦ by change f x ^ 2 = F x ^ 2; rw [hx])
    have e2 : ∫ x in Ioc (0 : ℝ) H, F x ^ 2 = ∫ x in Ioc (0 : ℝ) t, F x ^ 2 :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
        (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 htH)) fun x hx ↦ by
          have hxt : (t : ℝ) < x := by
            by_contra h
            exact hx.2 ⟨hx.1.1, not_lt.1 h⟩
          lift x to ℝ≥0 using hx.1.1.le
          change F (x : ℝ) ^ 2 = 0
          rw [← hdet x ω₀, M.starVol_of_ge (NNReal.coe_lt_coe.1 hxt).le]
          simp
    rw [e1, e2]
    exact (hcoe.integral_comp ItoIntegralL2.measurableEmbedding_nnrealCoe
      (fun x ↦ F x ^ 2)).symm
  -- the discount factor is a.s. `exp (-(m + W))`
  have key : ∀ᵐ ω ∂μ, M.discount t ω = Real.exp (-((∫ s in Ioc 0 t, F s ^ 2 ∂timeMeasure) / 2
      - Real.log P + 1 * wienerIntegralLp B hB H f ω)) := by
    filter_upwards [hdyn, hcond] with ω h1 h2
    have hr : IntegrableOn (fun s ↦ M.shortRate s ω) (Ioc 0 t) timeMeasure :=
      (M.shortRate_integrable ω).mono_set (Ioc_subset_Ioc_right htH)
    have hαeq : EqOn (fun s ↦ M.starDrift s t ω) (fun s : ℝ≥0 ↦ F s ^ 2 / 2) (Ioc 0 t) :=
      fun s hs ↦ by simp only [h2 s hs, hdet s ω]
    have hαint : IntegrableOn (fun s ↦ M.starDrift s t ω) (Ioc 0 t) timeMeasure :=
      IntegrableOn.congr_fun
        (Integrable.div_const hFint 2 : IntegrableOn (fun s : ℝ≥0 ↦ F s ^ 2 / 2) (Ioc 0 t)
          timeMeasure) hαeq.symm measurableSet_Ioc
    rw [M.bond_self, hP ω, Real.log_one, integral_sub hr hαint,
      setIntegral_congr_fun measurableSet_Ioc hαeq, integral_div] at h1
    rw [M.discount_eq_inv_bankAccount, HJMModel.bankAccount, ← Real.exp_neg]
    congr 1
    unfold HJMModel.integratedRate
    linarith
  rw [integral_congr_ae key, integral_exp_neg_add_mul_wienerIntegralLp hB H _ 1 f, hQ]
  refine (congrArg Real.exp (?_ : _ = Real.log P)).trans (Real.exp_log hPpos)
  ring

end HJMModel

end HJM

namespace Contracts

open HJM ItoIntegralL2 ItoIntegralProcessGeneral

variable {ι : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ}
  {hBmeas : ∀ t, Measurable (B t)} {H : ℝ≥0}

/-- **Fixed cash flows in an HJM model with deterministic integrated volatilities: no pricing
hypothesis.** `value_fixedFlows_hjm` without `hprice`: at each payment date `tᵢ ≤ H` suppose the
hypotheses of `HJMModel.integral_discount_eq` (the initial bond price `P(tᵢ)` deterministic, the
integrated drift condition on `(0,tᵢ]`, the integrated volatility `σ*(·,tᵢ) = Fᵢ` deterministic
with `Fᵢ ∈ L²`, for every `s`, and the integrability hypotheses of the fixed-time log-bond
dynamics). Then the schedule is worth `∑ P(tᵢ) cᵢ`. -/
theorem value_fixedFlows_hjm_of_driftCondition (M : HJMModel μ hB hBmeas H)
    (X : ι → ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (c : ℕ → ℝ) (n : ℕ) {P : ℝ≥0 → ℝ}
    (htH : ∀ i < n, t i ≤ H) (hP : ∀ i < n, ∀ ω, M.bond 0 (t i) ω = P (t i))
    (hα : ∀ i < n, ∀ᵐ ω ∂μ, IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ M.drift p.1 p.2 ω)
      (Ioc 0 (t i) ×ˢ Ioc 0 (t i)) (timeMeasure.prod timeMeasure))
    (hφ : ∀ i < n, Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 (t i))))
    (hψ : ∀ i < n, StochasticFubini.JointIntegrable M.truncVol
      (timeMeasure.restrict (Ioc 0 (t i)))
      (trimMeasureT (μ := μ) H (natFiltration hBmeas)))
    (hX : ∀ i < n, StochasticFubini.JointIntegrable (fun w ω ↦ M.stochTerm (min w (t i)) w ω)
      (timeMeasure.restrict (Ioc 0 (t i))) μ)
    {F : ℕ → ℝ → ℝ} (hF : ∀ i < n, MemLp (F i) 2 (volume.restrict (Ioc (0 : ℝ) H)))
    (hdet : ∀ i < n, ∀ (s : ℝ≥0) ω, M.starVol s (t i) ω = F i s)
    (hcond : ∀ i < n, ∀ᵐ ω ∂μ, ∀ s ∈ Ioc 0 (t i),
      M.starDrift s (t i) ω = M.starVol s (t i) ω ^ 2 / 2) :
    (fixedFlows t c n : Contract ι).value μ M.discount X
      = ∑ i ∈ Finset.range n, P (t i) * c i :=
  value_fixedFlows_hjm M X t c n hP fun i hi ↦
    M.integral_discount_eq (htH i hi) (hP i hi) (hα i hi) (hφ i hi) (hψ i hi) (hX i hi)
      (hF i hi) (hdet i hi) (hcond i hi)

end Contracts
end MathFin
