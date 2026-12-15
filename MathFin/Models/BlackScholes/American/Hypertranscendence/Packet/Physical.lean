/-
Copyright (c) 2026 Robert Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Martin
-/
module

public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Balance
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Windows
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Packet.Stock
public import MathFin.Probability.Fourier.SignedDensity
public import MathFin.Models.BlackScholes.American.Hypertranscendence.Foundation.Multiply

/-!
# From a signed exponential representation to differential transcendence

If the canonical logarithmic gap has a rate density on a tail with lower cutoff
`speed k h ^ 2`, then neither the log boundary nor the stock boundary satisfies an algebraic
differential equation with polynomial time coefficients eventually as `t → ∞`. With analyticity
on `(0, ∞)` the same holds on every interval. A half-plane bound on a holomorphic extension of the
gap provides such a density.

## Main definitions

* `TailHypertranscendental f`: no polynomial ODE `odeValue d f Q` with some nonzero `Q j`,
  `j ≤ d`, vanishes eventually as `t → ∞`.

## Main results

* `TailHypertranscendental.local_of_analytic`: with analyticity on `(0, ∞)`, it implies local
  hypertranscendence.
* `logGap_fourierModes`: a rate density of the log gap has modes at every order with a
  common nonzero amplitude.
* `logGapAndStockGap_tailHypertranscendental_of_spectrum`: for `0 < k`, `0 ≤ h` and a rate
  density of `logGap k h`,
  `maturityLogBoundary k h` and `maturityStockBoundary k h` are tail hypertranscendental.
* `maturityBoundaries_locallyHypertranscendental_of_spectrum`: adding analyticity of `logGap k h`
  on `(0, ∞)`, both are
  locally hypertranscendental.

## References

* [R. Martin, *Hypertranscendence of the American put exercise
  boundary*][MartinAmericanPutHypertranscendence]

## Tags

hypertranscendence, algebraic differential equation, exercise boundary, Laplace transform,
MSC 12H05, MSC 44A10, MSC 35R35, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFin.BlackScholes.AmericanPut.Hyper
open Filter Set MeasureTheory PowerSeries Packet AlgebraicSeries
open scoped Topology ContDiff
noncomputable section

/-- A differential polynomial over the complex polynomials in time
cannot vanish throughout any ray. No analyticity outside a tail is required. -/
def TailHypertranscendental (f : ℝ → ℂ) : Prop :=
  ∀ {m d : ℕ} (Q : ℕ → MvPolynomial (Fin m) ℂ), (∃ j ≤ d, Q j ≠ 0) →
    ¬ ∀ᶠ t in atTop, odeValue d f Q t = 0

variable {k h T : ℝ} {w f : ℝ → ℂ} {a : PowerSeries ℂ} {r : ℂ}

theorem TailHypertranscendental.of_sub {c : ℂ}
    (hf : TailHypertranscendental (fun t => f t - c)) : TailHypertranscendental f := by
  intro m d Q hQ hz
  obtain ⟨j,hj,hne⟩ := hQ
  apply hf (d:=d) (fun l => jetTranslate c (Q l)) ⟨j,hj,jetTranslate_ne_zero c hne⟩
  filter_upwards [hz] with t ht
  simpa only [odeValue_translate,sub_add_cancel] using ht

theorem TailHypertranscendental.local_of_analytic
    (hf : TailHypertranscendental f) (ha : AnalyticOnNhd ℝ f (Ioi 0)) :
    LocallyHypertranscendental f := by
  apply LocallyHypertranscendental.of_coefficients
  intro m d Q hQ l b hl hb hz
  obtain ⟨x,hlx,hxb⟩ := exists_between hb
  have hloc : odeValue d f Q =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hlx hxb] with t ht using hz t ht
  have he := (analytic_odeValue ha d Q).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Ioi (hl.trans_lt hlx) hloc
  exact hf Q hQ ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => he ht)

theorem FourierWindows.tail_hyper (W : FourierWindows r)
    (hw:W.R f a) (he:EscapesFiniteFields a) (hr:r≠0) :
    TailHypertranscendental f := by
  intro m d Q hQ hz
  obtain ⟨e,P,hP,hz'⟩ := ode_multiply_tail hQ hz
  have hj : LeadingJumpData (m+1) e f a r := by
    filter_upwards [eventually_gt_atTop 0] with n hn using ⟨W.jump hw hn (m+1) e⟩
  obtain ⟨R,hR,hrz⟩ := jet_transfer hj hr P hP hz'
  obtain ⟨S,hS⟩ := finite_coeff_field R a hR hrz
  obtain ⟨j,hj⟩ := he S
  exact hj (hS j)

theorem logGap_fourierModes (hk:0<k) (hh:0≤h)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w)
    (ha:CutRecurrence (speed k h) (negativeRootMagnitude k h) canonicalRoot a) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ n,Modes (speed k h ^ 2) A w a n := by
  obtain ⟨A,hA,h1⟩ := first_modes hk hh hw ha
  exact ⟨A,hA,modes_all hk hw.toSpectrum ha h1 (rep_law hk hh hw)⟩

/-- For `0 < k` and `0 ≤ h`, a continuous signed Laplace density of `logGap k h` on a tail,
vanishing below `speed k h ^ 2` and with integrable tilts beyond `T`, makes the log and stock
boundaries tail hypertranscendental. No hypothesis on jumps, further analytic continuations,
signs or Fourier asymptotics is needed. -/
theorem logGapAndStockGap_tailHypertranscendental_of_spectrum (hk:0<k) (hh:0≤h)
    (hw:Rep T (speed k h ^ 2) (logGap k h) w) :
    TailHypertranscendental (maturityLogBoundary k h) ∧
      TailHypertranscendental (maturityStockBoundary k h) := by
  have hρ := pow_pos (speed_pos hk h) 2
  have hr : -(↑(speed k h ^ 2 : ℝ) : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hρ.ne')
  obtain ⟨a,ha,_⟩ := canonicalCutRecurrence (speed k h) (negativeRootMagnitude k h) (speed_pos hk h)
  obtain ⟨A,hA,hmode⟩ := logGap_fourierModes hk hh hw ha
  obtain ⟨W,hW⟩ := windows_exists T hρ hA
  have hlog : W.R (logGap k h) a := by
    rw [hW]
    exact Or.inr ⟨w,hw,ha.zero,hmode⟩
  refine ⟨TailHypertranscendental.of_sub (c:=(Real.log (floorBoundary k h) : ℂ))
    (W.tail_hyper hlog ha.escapes hr), ?_⟩
  have he : ∀ᶠ t in atTop, stockGap k h t =
      (floorBoundary k h : ℂ) * (Complex.exp (logGap k h t) - 1) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using stock_gap_eq hk hh ht
  obtain ⟨v,hv,hve⟩ := stock_rep hρ hw ha.zero hmode he
  have hstock : W.R (stockGap k h) (stockGapSeries (floorBoundary k h) a) := by
    rw [hW]
    refine Or.inr ⟨v,hv,?_,hve⟩
    rw [stockGapSeries, coeff_C_mul, map_sub, stockSeries_coeff_zero ha.zero,coeff_one]
    simp
  apply TailHypertranscendental.of_sub (c:=(floorBoundary k h:ℂ))
  have hfinal : TailHypertranscendental (stockGap k h) :=
    W.tail_hyper hstock
      (ha.stock_gap_escapes (Complex.ofReal_ne_zero.mpr (floor_pos hk h).ne')) hr
  exact @hfinal

theorem maturityBoundaries_locallyHypertranscendental_of_spectrum (hk:0<k) (hh:0≤h)
    (ha:AnalyticOnNhd ℝ (logGap k h) (Ioi 0))
    (hw:Rep T (speed k h ^ 2) (logGap k h) w) :
    LocallyHypertranscendental (maturityLogBoundary k h) ∧
      LocallyHypertranscendental (maturityStockBoundary k h) := by
  obtain ⟨hl,hs⟩ := logGapAndStockGap_tailHypertranscendental_of_spectrum hk hh hw
  have ha' : AnalyticOnNhd ℝ (maturityLogBoundary k h) (Ioi 0) := by
    intro x hx
    have hr := (ha x hx).add (analyticAt_const (v:=(Real.log (floorBoundary k h):ℂ)))
    simpa only [Pi.add_def,logGap,sub_add_cancel] using hr
  refine ⟨hl.local_of_analytic ha',hs.local_of_analytic ?_⟩
  intro t ht
  have hex : AnalyticAt ℝ Complex.exp (logGap k h t) := analyticAt_cexp.restrictScalars
  have hlocal : maturityStockBoundary k h =ᶠ[𝓝 t]
      (fun x => (floorBoundary k h : ℂ) * (Complex.exp (logGap k h x) - 1) +
        floorBoundary k h) := by
    filter_upwards [lt_mem_nhds (show 0<t from ht)] with x hx
    rw [← stock_gap_eq hk hh hx,stockGap,sub_add_cancel]
  apply AnalyticAt.congr _ hlocal.symm
  exact ((analyticAt_const (v := (floorBoundary k h : ℂ))).mul
      ((hex.comp (ha t ht)).sub (analyticAt_const (v := 1)))).add analyticAt_const

theorem HalfPlaneBound.packet_rep {G:ℂ→ℂ} {g:ℝ→ℝ} {ρ:ℝ}
    (hb:HalfPlaneBound G g T ρ) (hf:∀ᶠ t in atTop,f t = G t) :
    Rep T ρ f (lineDensity G (T+1)) := by
  have hu : T<T+1 := by linarith
  have he (v x:ℝ) : Complex.exp (-(v:ℂ)*x) = (Real.exp (-v*x):ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  refine ⟨⟨hb.density_continuous hu,fun _ hx => hb.density_support hu hx,?_⟩,?_⟩
  · intro t ht
    unfold exponentialTilt
    simpa only [he] using (hb.invert hu ht).1
  · filter_upwards [hf,eventually_gt_atTop T] with t ht ht'
    rw [ht]
    simpa only [twoSidedLaplace,he] using (hb.invert hu ht').2.symm

end
end MathFin.BlackScholes.AmericanPut.Hyper
