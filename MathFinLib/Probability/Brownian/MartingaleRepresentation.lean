/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.ItoIntegralCovariation
public import MathFinLib.Probability.Brownian.VectorMartingaleRepresentation
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# The martingale representation theorem on the Brownian filtration

The Itô integral `φ ↦ ∫₀ᵀ φ dB` is an isometry of the predictable `L²` integrands into
`L²(μ)` (`ItoIntegralCovariation.itoIsometry`). This file identifies its image exactly: the
**centered `𝓕ᴮ_T`-measurable** part of `L²(μ)`. Equivalently, every square-integrable claim
measurable for the Brownian σ-algebra is its own mean plus an Itô integral, uniquely — and
every square-integrable martingale on that filtration is its initial value plus an Itô
integral process. In the language of the pricing tower this is market completeness: the
theorem that turns a European claim into a hedging strategy.

## The argument

Surjectivity is proved once, for finitely many Brownian motions on their joint filtration
(`VectorMartingaleRepresentation`), and read here with one driver
(`existsUnique_itoIntegral_representation_of_unique`).

The centering fact `𝔼[∫₀ᵀ φ dB] = 0` is proved, not assumed, as
`ItoIntegralProcessGeneral.integral_itoIntegralCLM`: the integral *process* is a martingale
(`itoIntegralProcessGen_isMartingale`) started at `0` (`itoProcessCLM_zero_time`, by density
from `itoSimpleProcess_zero_time`), and conditioning preserves the mean.

## Main definitions

* `centeredBrownianL2`: the submodule of `L²(μ)` of `𝓕ᴮ_T`-measurable, mean-zero classes.
* `itoIsometryCentered`: the terminal Itô integral `φ ↦ ∫₀ᵀ φ dB` as a linear isometry into
  `centeredBrownianL2`.
* `itoIsometryEquiv`: the same map as a linear isometric equivalence from the predictable `L²`
  integrands onto `centeredBrownianL2`, given continuous paths of `B`.

## Main results

* `itoIntegralCLM_mem_lpMeas` — the terminal Itô integral is `𝓕ᴮ_T`-measurable.
* `mem_range_itoIntegralCLM_of_centered` — kernel form: a centered `𝓕ᴮ_T`-measurable `L²`
  variable *is* an Itô integral.
* `exists_itoIntegral_representation` — terminal form: `F =ᵐ 𝔼[F] + ∫₀ᵀ φ dB` for a unique `φ`.
* `itoIntegralCLM_surjective_onto_centered` — submodule form: the Itô integrals together
  with the constants exhaust `lpMeas ℝ ℝ 𝓕ᴮ_T 2 μ`.
* `mem_centeredBrownianL2` — membership in the centered `𝓕ᴮ_T`-measurable subspace.
* `coe_itoIsometryCentered`, `itoIsometryCentered_surjective` — the corestricted Itô isometry
  agrees with `itoIntegralCLM`, and is surjective onto that subspace.
* `martingale_representation` — process form (corpus entry `gir-thm-9.3.4`).

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991], 3.4
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Ch 9; Corollary 9.3.4

## Tags

martingale representation theorem, Brownian filtration, Itô integral surjectivity,
market completeness, Doléans exponential, hedging a claim, MSC 60H05, MSC 60G44, MSC 91G20
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT itoIntegralCLMT_norm)
open MathFinLib.FilteredIto.CommonProcessGeneral
  (integral_itoIntegralCLMT itoProcessCLM itoProcessCLM_aeStronglyMeasurable
    itoProcessCLM_eq_condExpL2 itoProcessCLM_terminal_eq itoProcessCLM_zero_time)

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT)
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology
open ItoIntegralL2
open ItoIntegralCovariation
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)

/-! ### The constants -/

/-- Constants are measurable for every σ-algebra, so they sit in every `lpMeas`. -/
private lemma const_mem_lpMeas (c : ℝ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) :
    Lp.const 2 μ c ∈ lpMeas ℝ ℝ (ItoIntegralL2.natFiltration hBmeas T) 2 μ :=
  ⟨Function.const Ω c, stronglyMeasurable_const, Lp.coeFn_const 2 μ c⟩

/-! ### The Itô integral is `𝓕ᴮ_T`-measurable -/

/-- The terminal Itô integral is `𝓕ᴮ_T`-measurable: at the horizon the integral *process*
is the terminal integral, and the process is adapted. -/
lemma itoIntegralCLM_mem_lpMeas (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ∈ lpMeas ℝ ℝ
      (ItoIntegralL2.natFiltration hBmeas T) 2 μ := by
  rw [← itoProcessCLM_terminal_eq (hB.isFilteredPreBrownian hBmeas) T φ]
  exact itoProcessCLM_aeStronglyMeasurable (hB.isFilteredPreBrownian hBmeas) T T φ

/-! ### Surjectivity onto the centered subspace -/

/-- **Martingale representation, kernel form.** A centered `𝓕ᴮ_T`-measurable `L²` variable
*is* an Itô integral. This is the case of one driver of
`existsUnique_sum_itoIntegral_representation`. -/
theorem mem_range_itoIntegralCLM_of_centered (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (F : Lp ℝ 2 μ)
    (hFmeas : AEStronglyMeasurable[ItoIntegralL2.natFiltration hBmeas T] (⇑F) μ)
    (hF0 : ∫ ω, F ω ∂μ = 0) :
    F ∈ LinearMap.range (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T).toLinearMap := by
  -- the several-driver theorem, on any filtration equal to the joint one
  have key (ℱ : Filtration ℝ≥0 mΩ)
      (hℱ : ℱ = jointNatFiltration (B := fun _ : Unit ↦ B) fun _ ↦ hBmeas)
      (hW : IsFilteredPreBrownian B ℱ μ) (hm : AEStronglyMeasurable[ℱ T] (⇑F) μ) :
      F ∈ LinearMap.range (FilteredIto.CommonIntegral.itoIntegralCLMT hW T).toLinearMap := by
    subst hℱ
    have h := FilteredIto.CommonNoise.IsBrownianFamily.singleton hW
    obtain ⟨φ, hφ, -⟩ :=
      existsUnique_itoIntegral_representation_of_unique h (fun _ ↦ hBcont) T F hm
    refine ⟨φ, Lp.ext ?_⟩
    filter_upwards [hφ] with ω hω
    rw [hω, hF0, zero_add]
    rfl
  have hunique := jointNatFiltration_of_unique (B := fun _ : Unit ↦ B) fun _ ↦ hBmeas
  exact key _ hunique.symm (hB.isFilteredPreBrownian hBmeas) hFmeas

/-! ### The headline forms -/

/-- Every square-integrable terminal claim, less its mean, is a Brownian integral in `L²`. -/
theorem exists_itoIntegralCLM_eq_sub_mean (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) (F : Lp ℝ 2 μ)
    (hFmeas : AEStronglyMeasurable[natFiltration hBmeas T] (⇑F) μ) :
    ∃ φ, itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ = F - Lp.const 2 μ (∫ x, F x ∂μ) :=
  mem_range_itoIntegralCLM_of_centered hB hBmeas hBcont T
    (F - Lp.const 2 μ (∫ x, F x ∂μ))
    (sub_mem hFmeas (const_mem_lpMeas _ T hBmeas)) (integral_sub_lpConst_integral F)

/-- **Martingale representation, terminal form.** Every square-integrable `𝓕ᴮ_T`-measurable
variable is its mean plus an Itô integral, and the integrand is unique. Existence is the
kernel form applied to `F − 𝔼[F]·1`; uniqueness is injectivity of an isometry. -/
theorem exists_itoIntegral_representation (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0)
    (F : Lp ℝ 2 μ)
    (hFmeas : AEStronglyMeasurable[ItoIntegralL2.natFiltration hBmeas T] (⇑F) μ) :
    ∃! φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      (⇑F) =ᵐ[μ] fun ω ↦ (∫ x, F x ∂μ) + itoIntegralCLMT
        (hB.isFilteredPreBrownian hBmeas) T φ ω := by
  obtain ⟨φ, hφ⟩ := exists_itoIntegralCLM_eq_sub_mean hB hBmeas hBcont T F hFmeas
  have hval : (⇑F : Ω → ℝ)
      =ᵐ[μ] fun ω ↦ (∫ x, F x ∂μ) + itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ ω := by
    have h1 : (⇑(itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ) : Ω → ℝ)
        =ᵐ[μ] fun ω ↦ F ω - ∫ x, F x ∂μ := by
      rw [hφ]
      exact coeFn_sub_lpConst_integral F
    filter_upwards [h1] with ω hω
    rw [hω]
    ring
  refine ⟨φ, hval, fun ψ hψ ↦ ?_⟩
  have heq : itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T ψ = itoIntegralCLMT
      (hB.isFilteredPreBrownian hBmeas) T φ := by
    refine Lp.ext ?_
    filter_upwards [hψ, hval] with ω h1 h2
    exact add_left_cancel (h1.symm.trans h2)
  exact (itoIsometry (hB.isFilteredPreBrownian hBmeas) T).injective heq

/-- **Martingale representation, submodule form.** The Itô integrals against `B` on `[0,T]`
together with the constants exhaust the `𝓕ᴮ_T`-measurable part of `L²(μ)`. -/
theorem itoIntegralCLM_surjective_onto_centered (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) :
    LinearMap.range (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T).toLinearMap
        ⊔ (ℝ ∙ (Lp.const 2 μ (1 : ℝ)))
      = lpMeas ℝ ℝ (ItoIntegralL2.natFiltration hBmeas T) 2 μ := by
  refine le_antisymm (sup_le ?_ ?_) fun F hF ↦ ?_
  · rintro _ ⟨φ, rfl⟩
    exact itoIntegralCLM_mem_lpMeas hB T hBmeas φ
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact const_mem_lpMeas 1 T hBmeas
  · obtain ⟨φ, hφ, -⟩ := exists_itoIntegral_representation hB hBmeas hBcont T F hF
    rw [show F = itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ +
        Lp.const 2 μ (∫ x, F x ∂μ) from
      Lp.ext (by
        filter_upwards [hφ, Lp.coeFn_add (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ)
          (Lp.const 2 μ (∫ x, F x ∂μ)), Lp.coeFn_const 2 μ (∫ x, F x ∂μ)] with ω h1 h2 h3
        rw [h1, h2, Pi.add_apply, h3, Function.const_apply, add_comm])]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ φ)
      (Submodule.mem_span_singleton.mpr ⟨∫ x, F x ∂μ, (Lp.ext (by
        filter_upwards [Lp.coeFn_const 2 μ (∫ x, F x ∂μ),
          Lp.coeFn_smul (∫ x, F x ∂μ) (Lp.const 2 μ (1 : ℝ)),
          Lp.coeFn_const 2 μ (1 : ℝ)] with ω h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        simp) : Lp.const 2 μ (∫ x, F x ∂μ) = (∫ x, F x ∂μ) • Lp.const 2 μ (1 : ℝ)).symm⟩)

/-! ### The isometry onto the centered subspace -/

/-- The centered `𝓕ᴮ_T`-measurable subspace of `L²(μ)` — the Itô isometry's true target.
"Centered" is spelled as orthogonality to the constants, which for a probability measure
is `∫F = 0`. -/
noncomputable def centeredBrownianL2 (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  lpMeas ℝ ℝ (ItoIntegralL2.natFiltration hBmeas T) 2 μ
    ⊓ (ℝ ∙ (Lp.const 2 μ (1 : ℝ)))ᗮ

/-- Membership in `centeredBrownianL2` unfolded: `𝓕ᴮ_T`-measurable and mean zero. -/
lemma mem_centeredBrownianL2 (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (F : Lp ℝ 2 μ) :
    F ∈ centeredBrownianL2 (μ := μ) T hBmeas ↔
      AEStronglyMeasurable[ItoIntegralL2.natFiltration hBmeas T] (⇑F) μ
        ∧ ∫ ω, F ω ∂μ = 0 := by
  rw [centeredBrownianL2, Submodule.mem_inf]
  refine and_congr Iff.rfl ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · rw [← inner_lpConst_one_left]
    exact (Submodule.mem_orthogonal _ F).mp hF _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [real_inner_smul_left, inner_lpConst_one_left, hF, mul_zero]

/-- The `[0,T]` Itô integral corestricted to its true target, the centered
`𝓕ᴮ_T`-measurable subspace: `ItoIntegralCovariation.itoIsometry` with a sharper codomain. -/
noncomputable def itoIsometryCentered (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) →ₗᵢ[ℝ] centeredBrownianL2 (μ := μ) T
        hBmeas where
  toLinearMap := LinearMap.codRestrict (centeredBrownianL2 (μ := μ) T hBmeas)
    (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T).toLinearMap fun φ ↦
      (mem_centeredBrownianL2 T hBmeas _).mpr
        ⟨itoIntegralCLM_mem_lpMeas hB T hBmeas φ, integral_itoIntegralCLMT
          (hB.isFilteredPreBrownian hBmeas) T φ⟩
  norm_map' φ := itoIntegralCLMT_norm (hB.isFilteredPreBrownian hBmeas) T φ

/-- The corestriction changes nothing but the codomain. -/
@[simp] lemma coe_itoIsometryCentered (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas))) :
    (itoIsometryCentered hB T hBmeas φ : Lp ℝ 2 μ) = itoIntegralCLMT
    (hB.isFilteredPreBrownian hBmeas) T φ := rfl

/-- **The Itô isometry is onto the centered subspace.** Every centered `𝓕ᴮ_T`-measurable `L²`
variable is hit, by the kernel form. -/
theorem itoIsometryCentered_surjective (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0) :
    Function.Surjective (itoIsometryCentered hB T hBmeas) := fun y ↦
  let ⟨hy1, hy2⟩ := (mem_centeredBrownianL2 T hBmeas _).mp y.2
  let ⟨ψ, hψ⟩ := mem_range_itoIntegralCLM_of_centered hB hBmeas hBcont T y hy1 hy2
  ⟨ψ, Subtype.ext ((coe_itoIsometryCentered hB T hBmeas ψ).trans hψ)⟩

/-- **The Itô isometry as an equivalence.** `φ ↦ ∫₀ᵀ φ dB` is a linear isometric equivalence
from the predictable `L²` integrands onto the centered `𝓕ᴮ_T`-measurable part of `L²(μ)`:
the corestriction is injective because it is an isometry, and surjective by
`itoIsometryCentered_surjective`. -/
noncomputable def itoIsometryEquiv (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) :
    Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)) ≃ₗᵢ[ℝ]
      centeredBrownianL2 (μ := μ) T hBmeas :=
  LinearIsometryEquiv.ofSurjective (itoIsometryCentered hB T hBmeas)
    (itoIsometryCentered_surjective hB hBmeas hBcont T)

/-- **Martingale representation, process form.** Corpus entry `gir-thm-9.3.4`: every
square-integrable martingale on the Brownian filtration is its initial value plus an Itô
integral process. The terminal form supplies the integrand; the martingale property spreads
it over every `t ≤ T`, because `(φ●B)_t` is exactly the `𝓕_t`-conditional expectation of
`∫₀ᵀ φ dB` (`itoProcessCLM_eq_condExpL2`). That `M 0` is a.e. constant is not assumed — it is
the representation read at `t = 0`, where the integral process vanishes. -/
theorem martingale_representation (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω) (T : ℝ≥0)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M (ItoIntegralL2.natFiltration hBmeas) μ)
    (hMT : MemLp (M T) 2 μ) :
    ∃ φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)),
      ∀ t ≤ T, M t =ᵐ[μ] fun ω ↦ M 0 ω + itoProcessCLM
        (hB.isFilteredPreBrownian hBmeas) T t φ ω := by
  obtain ⟨φ, hφ, -⟩ := exists_itoIntegral_representation hB hBmeas hBcont T (hMT.toLp (M T))
    ((hM.1 T).aestronglyMeasurable.congr hMT.coeFn_toLp.symm)
  have key (t : ℝ≥0) (ht : t ≤ T) : M t =ᵐ[μ]
      fun ω ↦ (∫ x, (hMT.toLp (M T)) x ∂μ) + itoProcessCLM
        (hB.isFilteredPreBrownian hBmeas) T t φ ω := by
    have hproc : μ[(⇑(itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ) : Ω → ℝ) |
          ItoIntegralL2.natFiltration hBmeas t]
        =ᵐ[μ] ⇑(itoProcessCLM (hB.isFilteredPreBrownian hBmeas) T t φ) := by have h := (Lp.memLp
          (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ)).condExpL2_ae_eq_condExp
        (𝕜 := ℝ) ((ItoIntegralL2.natFiltration hBmeas).le t)
      rw [Lp.toLp_coeFn] at h
      rw [itoProcessCLM_eq_condExpL2 (hB.isFilteredPreBrownian hBmeas) T t φ]
      exact h.symm
    have hrep : μ[(⇑(hMT.toLp (M T)) : Ω → ℝ) | ItoIntegralL2.natFiltration hBmeas t]
        =ᵐ[μ] μ[((fun _ ↦ ∫ x, (hMT.toLp (M T)) x ∂μ)
            + ⇑(itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ) : Ω → ℝ) |
          ItoIntegralL2.natFiltration hBmeas t] := condExp_congr_ae hφ
    exact ((hM.2 t T ht).symm.trans (condExp_congr_ae hMT.coeFn_toLp.symm)).trans
      (hrep.trans ((condExp_add (integrable_const _)
        ((Lp.memLp (itoIntegralCLMT (hB.isFilteredPreBrownian hBmeas) T φ)).integrable one_le_two)
        (ItoIntegralL2.natFiltration hBmeas t)).trans
        ((condExp_const ((ItoIntegralL2.natFiltration hBmeas).le t)
          (∫ x, (hMT.toLp (M T)) x ∂μ)).eventuallyEq.add hproc)))
  have hzero : ∀ᵐ ω ∂μ, (itoProcessCLM (hB.isFilteredPreBrownian hBmeas) T 0 φ) ω = 0 := by
    rw [itoProcessCLM_zero_time (hB.isFilteredPreBrownian hBmeas) T φ]
    exact Lp.coeFn_zero ℝ 2 μ
  refine ⟨φ, fun t ht ↦ ?_⟩
  filter_upwards [key t ht, key 0 zero_le, hzero] with ω h1 h2 h3
  rw [h1, h2, h3, add_zero]

end MathFinLib
