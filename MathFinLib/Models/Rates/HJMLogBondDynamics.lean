/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.Rates.HJMLogBond
public import MathFinLib.Probability.Brownian.Ito.StochasticFubini
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonLocality

/-!
# The log-bond dynamics of the Heath–Jarrow–Morton model at a fixed time

`HJMModel.log_bond_eq` proves the log-bond identity pathwise, with the stochastic terms collected
in the bracket `Ξ(t,T) = ∫₀ᵀ S(w ∧ t, w) dw`, `S(w ∧ t, w) = ∫₀^{w∧t} σ(v,w) dB_v`. This file
identifies the bracket with a single Itô integral by the stochastic Fubini theorem
(`stochFubini_ofCLM`) at the Itô integral process of the natural filtration at time `t`: almost
surely

  `Ξ(t,T) = ∫₀ᵗ σ*(v,T) dB_v`,  `σ*(v,T) = ∫_v^T σ(v,u) du`.

The family of integrands is `w ↦ 𝟙_{(0,w]} σ(·,w)` (`HJMModel.volTrunc`). It is the volatility of
maturity `w` switched off after `w`, so that its Itô integral up to `t` is the integral up to
`w ∧ t` (`itoProcessCLM_sub_restrictAfterCLM`); this is how the moving upper limit `w ∧ t` of the
stochastic term becomes a parameter family of integrals up to the **fixed** time `t`.

**Hypotheses.** The Itô integrals enter as `L²` classes, so the statement needs, as in
`stochFubini_ito`: the Bochner integrability of `w ↦ volTrunc w` in `L²(trim_H)`, the joint
integrability of the representatives `ψ` of the family, and the joint integrability of the
stochastic terms `S(w ∧ t, w)(ω)` in `(w, ω)`. The model bundle `HJMModel` gives joint
measurability of drift and volatility in `(s,u)` for each scenario but not these; they are the
regularity that the HJM literature assumes (`∫∫ σ² < ∞`). They are hypotheses here and are derived
for a deterministic volatility in `Models/Rates/HJMDeterministicVol.lean` (one joint measurability
condition on the stochastic term remains), where the Ho–Lee model satisfies them
(`Models/Rates/HJMHoLee.lean`). The conclusion is an almost-sure identity **at each fixed `t`**,
not an identity of processes in `t` (that is `stochFubini_process`, which takes continuous
versions as hypotheses).

## Main definitions

* `HJMModel.volTrunc`: the volatility of maturity `w` switched off after `w`, in `L²(trim_H)`.
* `HJMModel.truncVol`: its representative `(w, p) ↦ 𝟙_{p.1 ≤ w} σ(p.1, w)(p.2)`.

## Main results

* `itoProcessCLM_sub_restrictAfterCLM`: `((φ - 𝟙_{(u,H]} φ) ● B)_t = (φ ● B)_{u ∧ t}`.
* `HJMModel.integral_truncVol`: `∫₀ᵀ truncVol w (v, ω) dw = σ*(v,T)(ω)`.
* `HJMModel.coeFn_itoProcessCLM_volTrunc`: `(volTrunc w ● B)_t = S(w ∧ t, w)` almost surely.
* `HJMModel.logBondNoise_ae_eq`: `Ξ(t,T) = (∫ σ*(·,T) dB)_t` almost surely.
* `HJMModel.log_bond_dynamics`: almost surely,
  `log P(t,T) = log P(0,T) + ∫₀ᵗ (r_s - α*(s,T)) ds - (∫ σ*(·,T) dB)_t`.

## References

* [Heath–Jarrow–Morton, *Bond pricing and the term structure*][HeathJarrowMorton1992], §3
* [D. Brigo, F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], §5.1
* [M. Veraar, *The stochastic Fubini theorem revisited*][Veraar2012], Thm 2.2

## Tags

Heath–Jarrow–Morton, log bond, stochastic Fubini theorem, Itô integral, forward rate volatility,
JEL E43, MSC 60H05, MSC 91G30
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
open MathFinLib.FilteredIto.CommonLocality (restrictAfterCLM coeFn_restrictAfterCLM)
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib
namespace HJM

open ItoIntegralL2 StochasticFubini
open FilteredIto.CommonProcessGeneral (itoProcessCLM)
open FilteredIto.CommonLocality (itoProcessCLM_eq_zero_of_vanishes_before
  itoIntegralCLMT_eq_itoProcessCLM_of_vanishes_after)

section Locality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hB : IsFilteredPreBrownian B ℱ μ)

/-- **Truncating an integrand at `u` truncates the integral process at `u`.** For `t ≤ T`,
`((φ - 𝟙_{(u,T]} φ) ● B)_t = (φ ● B)_{u ∧ t}`: after `u` the truncated integrand vanishes, so its
integral process stops at `u`. -/
theorem itoProcessCLM_sub_restrictAfterCLM (T t u : ℝ≥0) (htT : t ≤ T)
    (hBmeas : ∀ s, Measurable (B s))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)) :
    itoProcessCLM hB T t (φ - restrictAfterCLM T u hBmeas φ)
      = itoProcessCLM hB T (min u t) φ := by
  set R := restrictAfterCLM T u hBmeas φ
  have hafter : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ), p.1 ≤ u → R p = 0 := by
    filter_upwards [coeFn_restrictAfterCLM T u hBmeas φ] with p hp hpu
    rw [hp, ite_eq_right (not_lt.mpr hpu)]
  rcases le_total u t with hut | htu
  · have hbefore : ∀ᵐ p ∂(trimMeasureT (μ := μ) T ℱ),
        u < p.1 → (φ - R) p = 0 := by
      filter_upwards [coeFn_restrictAfterCLM T u hBmeas φ, Lp.coeFn_sub φ R] with p hp hsub hpu
      rw [hsub, Pi.sub_apply, hp, ite_eq_left hpu, sub_self]
    rw [min_eq_left hut,
      ← itoIntegralCLMT_eq_itoProcessCLM_of_vanishes_after hB T t htT hBmeas (φ - R)
        (hbefore.mono fun p h hp ↦ h (hut.trans_lt hp)),
      itoIntegralCLMT_eq_itoProcessCLM_of_vanishes_after hB T u (hut.trans htT) hBmeas (φ - R)
        hbefore,
      map_sub, itoProcessCLM_eq_zero_of_vanishes_before hB T u (hut.trans htT) hBmeas R hafter,
      sub_zero]
  · rw [min_eq_right htu, map_sub,
      itoProcessCLM_eq_zero_of_vanishes_before hB T t htT hBmeas R
        (hafter.mono fun p h hp ↦ h (hp.trans htu)),
      sub_zero]

end Locality

namespace HJMModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsPreBrownianReal B μ} {hBmeas : ∀ t, Measurable (B t)} {H : ℝ≥0}
  (M : HJMModel μ hB hBmeas H)

/-- **The volatility of maturity `w`, switched off after `w`**: `𝟙_{(0,w]} σ(·,w)` in
`L²(trim_H)`. Its Itô integral up to `t` is that of `σ(·,w)` up to `w ∧ t`
(`itoProcessCLM_sub_restrictAfterCLM`). -/
noncomputable def volTrunc (w : ℝ≥0) : Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hBmeas)) :=
  M.volLp w - restrictAfterCLM H w hBmeas (M.volLp w)

/-- The representative `(w, (v, ω)) ↦ 𝟙_{v ≤ w} σ(v,w)(ω)` of `volTrunc w`. -/
noncomputable def truncVol (w : ℝ≥0) (p : ℝ≥0 × Ω) : ℝ :=
  (Ici p.1).indicator (fun w' ↦ M.vol p.1 w' p.2) w

theorem volTrunc_ae (w : ℝ≥0) :
    ⇑(M.volTrunc w) =ᵐ[trimMeasureT (μ := μ) H (natFiltration hBmeas)] M.truncVol w := by
  filter_upwards [Lp.coeFn_sub (M.volLp w) (restrictAfterCLM H w hBmeas (M.volLp w)),
    coeFn_restrictAfterCLM H w hBmeas (M.volLp w), M.volLp_ae w] with p h1 h2 h3
  have h3' : ⇑(M.volLp w) p = M.vol p.1 w p.2 := h3
  rw [volTrunc, h1, Pi.sub_apply, h2, h3', truncVol]
  by_cases hp : p.1 ≤ w
  · rw [ite_eq_right (not_lt.2 hp), indicator_of_mem (show w ∈ Ici p.1 from hp), sub_zero]
  · rw [ite_eq_left (not_le.1 hp), indicator_of_notMem (show w ∉ Ici p.1 from hp), sub_self]

/-- **The parameter integral of the truncated volatility is the integrated volatility**:
`∫_{(0,T]} 𝟙_{v ≤ w} σ(v,w)(ω) dw = σ*(v,T)(ω)`. -/
theorem integral_truncVol (T : ℝ≥0) (p : ℝ≥0 × Ω) :
    ∫ w, M.truncVol w p ∂(timeMeasure.restrict (Ioc 0 T)) = M.starVol p.1 T p.2 := by
  have h1 : Ioc p.1 T = Ioi p.1 ∩ Ioc 0 T := by
    ext w
    simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
    exact ⟨fun h ↦ ⟨h.1, (show (0 : ℝ≥0) ≤ p.1 from zero_le).trans_lt h.1, h.2⟩,
      fun h ↦ ⟨h.1, h.2.2⟩⟩
  have h2 : Ici p.1 ∩ Ioc 0 T =ᵐ[timeMeasure] Ioc p.1 T := by
    rw [h1]
    exact (Ioi_ae_eq_Ici' (timeMeasure_singleton p.1)).symm.inter Filter.EventuallyEqSet.rfl
  simp only [truncVol]
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    setIntegral_congr_set h2]
  rfl

variable {t T : ℝ≥0}

/-- **The Itô integral of the truncated volatility is the stochastic term.** For `t ≤ H`, the
class `(𝟙_{(0,w]} σ(·,w) ● B)_t` is almost surely `S(w ∧ t, w)`: truncating at `w` stops the
integral at `w ∧ t` (`itoProcessCLM_sub_restrictAfterCLM`), and `stochTerm_ae_eq` identifies that
with `S(w ∧ t, w)`. -/
theorem coeFn_itoProcessCLM_volTrunc (ht : t ≤ H) (w : ℝ≥0) :
    ⇑(itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t (M.volTrunc w))
        =ᵐ[μ] M.stochTerm (min w t) w := by
  rw [volTrunc]
  erw [itoProcessCLM_sub_restrictAfterCLM (hB.isFilteredPreBrownian hBmeas) H t w ht hBmeas]
  exact (M.stochTerm_ae_eq (min_le_left w t) ((min_le_right w t).trans ht)).symm

/-- **The stochastic bracket of the log bond is an Itô integral.** Let `t ≤ T ≤ H`. If the
truncated volatilities are Bochner integrable in the maturity `w ∈ (0,T]`, with jointly integrable
representatives `truncVol`, and the stochastic terms `S(w ∧ t, w)` are jointly integrable in
`(w, ω)`, then for any `g ∈ L²(trim_H)` representing `(v, ω) ↦ σ*(v,T)(ω)`,
`Ξ(t,T) = (g ● B)_t` almost surely. The stochastic Fubini theorem for the continuous linear map
`itoProcessCLM` at the fixed time `t`. -/
theorem logBondNoise_ae_eq (ht : t ≤ T) (hT : T ≤ H)
    (hφ : Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 T)))
    (hψ : JointIntegrable M.truncVol (timeMeasure.restrict (Ioc 0 T))
      (trimMeasureT (μ := μ) H (natFiltration hBmeas)))
    (hX : JointIntegrable (fun w ω ↦ M.stochTerm (min w t) w ω) (timeMeasure.restrict (Ioc 0 T)) μ)
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hBmeas)))
    (hg : ⇑g =ᵐ[trimMeasureT (μ := μ) H (natFiltration hBmeas)] fun p ↦ M.starVol p.1 T p.2) :
    M.logBondNoise t T =ᵐ[μ] ⇑(itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t g) := by
  have h1 := stochFubini_ofCLM (itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t) (fun w ↦
      M.volTrunc w) hφ M.truncVol hψ (ae_of_all _ M.volTrunc_ae) g
    (hg.trans (Filter.Eventually.of_forall fun p ↦ (M.integral_truncVol T p).symm))
  have h2 := coeFn_integral_ae_eq (m := μ)
    (fun w ↦ itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t (M.volTrunc w))
    ((itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t).integrable_comp hφ)
    (fun w ω ↦ M.stochTerm (min w t) w ω) hX (ae_of_all _ fun w ↦
      M.coeFn_itoProcessCLM_volTrunc (ht.trans hT) w)
  rw [← h1]
  exact h2.symm

/-- **The log-bond dynamics at a fixed time.** Under the hypotheses of `logBondNoise_ae_eq`, and
for a drift jointly integrable on `(0,T]²` in almost every scenario, almost surely

`log P(t,T) = log P(0,T) + ∫₀ᵗ (r_s - α*(s,T)) ds - (∫ σ*(·,T) dB)_t`.

For each fixed `t`, not for all `t` at once. -/
theorem log_bond_dynamics (ht : t ≤ T) (hT : T ≤ H)
    (hα : ∀ᵐ ω ∂μ, IntegrableOn (fun p : ℝ≥0 × ℝ≥0 ↦ M.drift p.1 p.2 ω)
      (Ioc 0 T ×ˢ Ioc 0 T) (timeMeasure.prod timeMeasure))
    (hφ : Integrable (fun w ↦ M.volTrunc w) (timeMeasure.restrict (Ioc 0 T)))
    (hψ : JointIntegrable M.truncVol (timeMeasure.restrict (Ioc 0 T))
      (trimMeasureT (μ := μ) H (natFiltration hBmeas)))
    (hX : JointIntegrable (fun w ω ↦ M.stochTerm (min w t) w ω) (timeMeasure.restrict (Ioc 0 T)) μ)
    (g : Lp ℝ 2 (trimMeasureT (μ := μ) H (natFiltration hBmeas)))
    (hg : ⇑g =ᵐ[trimMeasureT (μ := μ) H (natFiltration hBmeas)] fun p ↦ M.starVol p.1 T p.2) :
    ∀ᵐ ω ∂μ, Real.log (M.bond t T ω) = Real.log (M.bond 0 T ω)
      + ∫ s in Ioc 0 t, (M.shortRate s ω - M.starDrift s T ω) ∂timeMeasure
      - itoProcessCLM (hB.isFilteredPreBrownian hBmeas) H t g ω := by
  filter_upwards [hα, M.logBondNoise_ae_eq ht hT hφ hψ hX g hg] with ω h1 h2
  rw [M.log_bond_eq ht hT h1, h2]

end HJMModel

end HJM
end MathFinLib
