/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The normal-model assumptions hold together

* `BachelierSpreadHyp`: two forwards driven by the standard bivariate normal law with
  correlation `ρ`.
* `VolSwapHyp`: a lognormal realized variance driven by a standard normal variable.
-/

@[expose] public section

open MathFinLib MeasureTheory ProbabilityTheory

namespace MathFinLibTest.NormalModels

example (f₁ f₂ : ℝ) {σ₁ σ₂ ρ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) (hρ : ρ ^ 2 < 1) :
    BachelierSpreadHyp (bivariateNormalLaw ρ) f₁ f₂ σ₁ σ₂ ρ Prod.fst Prod.snd :=
  ⟨h₁, h₂, hρ, IsGaussian.hasGaussianLaw_id,
    ⟨measurable_fst.aemeasurable, map_fst_bivariateNormalLaw hρ.le⟩,
    ⟨measurable_snd.aemeasurable, map_snd_bivariateNormalLaw ρ⟩,
    covariance_fst_snd_bivariateNormalLaw ρ⟩

example {K s : ℝ} (hK : 0 < K) (hs : 0 < s) : VolSwapHyp (gaussianReal 0 1) K s id :=
  ⟨hK, hs, HasLaw.id⟩

end MathFinLibTest.NormalModels
