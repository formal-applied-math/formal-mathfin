# Upgrading from v3.1.0 to v4

Version 4 has one stochastic calculus, and many names and statements changed with it. Each section
below is one part of the library. Its table gives the name of v3.1.0 on the left and what to use now
on the right. Lean and Mathlib stay at the versions of v3.1.0.

For upgrades from v2, start with [Upgrading to MathFinLib](migration-v3.md).

## Girsanov drift

The drift of the Girsanov theorems is the pathwise integral `AdaptedDrift.driftPath` of the market
price of risk itself, stopped at the horizon.

| Earlier API | Current API |
|---|---|
| `BthetaPred T hBmeas hpred hbdd` | `BthetaPred B θ T`, the process `B_u + ∫₀^{u∧T} θ ds`. |
| `B_u + driftContinuousMod T hBmeas φ u` in the Novikov theorems | `BthetaPred B θ T u` |
| `constBtheta hWmeas θ H`, `constBthetaPath W θ H` | `girsanovDriver W θ H`, the process `W_u + θ min(u, H)`. |
| `isPreBrownianReal_constBtheta`, `isFilteredPreBrownian_constBtheta`, `isFilteredPreBrownian_constBthetaPath` | `isPreBrownianReal_girsanovDriver`, `isFilteredPreBrownian_girsanovDriver` |
| `constBtheta_drift_ae`, `constBtheta_ae_eq_path`, `constBtheta_ae_eq_girsanovDriver` | Removed. The three processes are one, by definition. |
| `pathAssets_physical_ae_eq` | `pathAssets_eq_girsanovDriver`, an equality on every path. |
| `continuous_girsanovDriver hWcont θ H`, `continuous_constBthetaPath` | `continuous_girsanovDriver (hWcont ω) θ H`, for one path. |
| `price_europeanPut_le_americanPutValue`, `price_europeanPut_lt_americanPutValue_of_deep_in_the_money` | Same names; they assume `W` jointly measurable instead of the shifted process. |
| `BthetaPred_ae_eq_BthetaCont` | `BthetaPred_eq_BthetaCont`, an equality at every path. |
| Modules `Probability.Brownian.Ito.DriftProcessPredictable` and `DriftProcessModification` (`driftSimpleProcess`, `driftProcessAssembled`, `driftContinuousMod` and their lemmas) | Removed. The drift is the pathwise integral `AdaptedDrift.driftPath`, which stops at the horizon by definition and is continuous where `θ` is integrable. |
| Module `Probability.Brownian.Ito.ItoIntegralPredictableL2` (`ae_predItoIntegral_eq_itoContinuousMod`, `ae_predItoIntegral_eq_itoProcessCLM`) | Removed. The local integral of an integrand in `L²` is the `L²` integral: `FilteredIto.LocalIto.localItoMod_eq_continuousMod`. |
| `memLp_uncurry_trimMeasure_of_integral_sq_le` | `FilteredIto.LocalIto.memLp_trimMeasureT_of_integral_sq_le`, for any filtration. |
| `drift_slice_energy_eq`, `drift_slice_sq_integrable` | `FilteredIto.CommonPredictable.integral_setIntegral_sq_simple_sub` and `integrable_sq_simple_sub`, for any filtration. |
| `memLp_slice` | Same name in `FilteredIto.CommonPredictable`, for any filtration. |
| `setIntegral_expDrift_tail hB hBmeas` | `setIntegral_expDrift_tail hB`, with `hB : IsFilteredPreBrownian B ℱ μ` for any filtration. |

## Martingale representation

The representation theorem, replication and the uniqueness of the pricing law are proved for
finitely many independent Brownian motions. The results for one Brownian motion keep their names
and statements and are the case of one driver.

| Earlier API | Current API |
|---|---|
| `eq_zero_of_orthogonal_stepDoleans` | `eq_zero_of_orthogonal_prod_stepDoleans` with one driver. |
| `setIntegral_eq_zero_of_iSup_comap` | `setIntegral_eq_zero_of_orthogonal_exp_linear` |
| `stepDoleans_sub_one_mem_range` | `exists_sum_itoIntegral_eq_prod_stepDoleans_sub_one` |
| `constDoleans_band_mem_range`, `constDoleans_shift_sub_one_mem_range`, `memLp_exp_stepSum`, `integral_mul_exp_linear_eq_zero`, `memLp_exp_linear` | Removed. They were steps of the proof for one driver. |
| `exists_rectIntegrand` | Same name in `Probability.Brownian.VectorMartingaleLaw`, for any filtered Brownian motion and a bounded weight. |
| `trim_eq_of_martingale_withDensity`, `trim_eq_of_martingales_withDensity` | `trim_eq_of_martingales_of_orthogonal_eq_zero`, for any absolutely continuous measure. For a price with an Itô differential, `trim_eq_of_martingale_of_hasItoDifferential`. |
| `trim_eq_of_martingales_of_trivial_common_kernel` | `trim_eq_of_martingales_of_orthogonal_eq_zero`; for several drivers, `trim_eq_of_vectorMartingales_of_orthogonal_eq_zero`. |
| `trim_eq_of_density_kernel_eq_zero` | `trim_eq_of_vectorMartingales_withDensity` |
| `ae_mul_eq_zero_of_orthogonal_increments` | `ae_sum_mul_eq_zero_of_orthogonal_increments` |
| `exists_itoIntegral_eq_condExp_sub_one`, `setIntegral_itoIntegral_mul_increment_eq_zero`, `memLp_of_martingale_increment` | Removed. They were steps of the one-driver proof. |
| `IsBrownianFamily.itoSimple_rotation`, `IsBrownianFamily.itoSimpleLp_rotation` | `IsBrownianFamily.itoIntegralCLM_linearCombination` |
| `integral_withDensity_ofReal_eq`, `integrable_withDensity_ofReal_iff` | Mathlib's `integral_withDensity_eq_integral_toReal_smul₀` and `integrable_withDensity_iff_integrable_smul₀'`. |
| module `Probability.Brownian.WienerExponentialTotality` | `Probability.Brownian.VectorExponentialTotality` |

## Rates and discounted cash flows

| Earlier API | Current API |
|---|---|
| `HJM.hoLeeZeroVolMarket`, `HJM.hoLeeZeroVolItoMarket` | `HJM.HJMModel.IsRegular.bondMarket`, for any volatility of a regular model. Its prices are Itô processes by `hasItoDifferential_bond` and `hasItoDifferential_bankAccount`. |
| `HJM.hoLee_zeroVol_bond_financed` | `HJM.hoLee_bond_financed` |
| `HJM.hoLee_zeroVol_rate`, `hoLee_zeroVol_bank`, `hoLee_zeroVol_bond`, `hoLee_zeroVol_bond_eq_bank` | Removed with the zero-volatility market. |
| `DCF.discountDenom_zero_add_mul` | `DCF.discountDenom_mul_consecutive` at `0 ≤ t ≤ t + n`, with the sides swapped. |
| `DCF.debtPolicyTransversality_iff` | `DCF.conditional_transversality_iff_deflated_deterministic` at each date, with the sides swapped. |
| `price_bondForward_eq_zero_iff` | `Market.price_forward_eq_zero_iff`, for any market with integrable deflator and deflated asset and a nonzero bond price. |
| `DCF.LaitenbergerLoeffler.condExp_payoff_of_deterministic_ratio` | `DCF.condExp_payoff_of_deterministic_ratio` |
| `HJM.setIntegral_timeMeasure_Ioc_eq_clamp` | `ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_clamp` |

## The Gaussian short rate

The short rate is defined on every continuous path of the Brownian motion, so it no longer takes the
measure, the measurability of `B` or a horizon: `Rates.gaussRatePath θ κ σ r₀ μ hBm T` is
`Rates.gaussRatePath θ κ σ r₀ B`.

| Earlier API | Current API |
|---|---|
| `brownianIntegratedRate hB r₀ σ T` | `HoLee.bondRate hB (fun _ ↦ 0) σ r₀ T`, the Ho–Lee rate without drift. |
| `brownianBondPrice_eq` | `HoLee.bondPrice_zero_drift`, stated by the value `exp(−r₀T + σ²T³/6)`. |
| `tendsto_vasicekBondPrice_brownianBondPrice` | `HoLee.tendsto_vasicekBondPrice_zero_drift` |
| `Rates.gaussDriver` | `WienerByParts.expWienerIntegral κ 1 B`; the rate uses `expWienerIntegral κ σ B`. |
| `Rates.gaussRatePath_solves_sde` | `Rates.isScalarSDESolution_gaussRatePath`, or `Rates.gaussRatePath_eq_add_integral` for the integral equation on a path. |
| `Rates.gaussDriver_ae_eq_wienerIntegralLp` | `WienerByParts.expWienerIntegral_ae_eq_wienerIntegralLp` |
| `Rates.expKernelLp`, `Rates.expKernel_memLp` | `WienerByParts.kernelLp` and `memLp_kernel` at a continuous kernel. The constant kernel `expKernelLp 0 u` is `stepIndicatorLp u (StepIndex.whole u)`. |
| `Rates.wienerIntegralLp_kernel_eq`, `Rates.vasicekShortRate_ae_eq_driver`, `Rates.shortRate_ae_eq_driver` | `WienerByParts.exp_neg_mul_expWienerIntegral_ae_eq`; for the rate, `Rates.shortRate_ae_eq_gaussRatePath`, now without a horizon. |
| `Rates.vasicekBondPrice_sde` | `Rates.hasItoDifferential_vasicekBondFormula`, the constant forcing of `Rates.hasItoDifferential_bondFormula`. |
| `Rates.isStronglyPredictable_bondIntegrand` | Removed. The Itô differential carries the predictability. |
| `Rates.contracts_bondPrice_eq`, `Rates.contracts_bondPrice_eq_gaussRatePath` | `Rates.bondPrice_gaussRatePath`, with the discount factor of the short rate itself; `HullWhite.bondFormula_const` gives the Vasicek formula. |
| `Rates.continuous_deterministic` | `HullWhite.continuous_deterministic` |
| `Inflation.JarrowYildirim.jyAccount_integral`, `jyAccount_kernel` | `Rates.setIntegral_gaussRatePath_ae_eq_integratedRate` |
| `Inflation.JarrowYildirim.jyIndex_driver` | `WienerIntegralL2.eval_ae_eq_wienerIntegralLp_stepIndicator`, with the sides swapped. |
| `Inflation.JarrowYildirim.jyIndex_kernel_variance` | `norm_smul` and `WienerIntegralL2.norm_stepIndicatorLp_whole_sq` |
| `ReflectedOU.integralProcess` | `WienerByParts.expWienerIntegral` |
| `ReflectedOU.integralProcess_continuous`, `measurable_integralProcess`, `integralProcess_ae_eq_wiener`, `isGaussianProcess_integralProcess`, `integralProcess_mean` | `WienerByParts.continuous_expWienerIntegral`, `measurable_expWienerIntegral`, `expWienerIntegral_ae_eq_wienerIntegralLp`, `isGaussianProcess_expWienerIntegral`, `integral_expWienerIntegral` |
| `ReflectedOU.integralProcess_covariance`, `integralProcess_clock` | `ReflectedOU.covariance_expWienerIntegral`, `expWienerIntegral_clock` |
| `ReflectedOU.continuous_expKernel`, `hasDerivAt_expKernel`, `kernelRestrict_kernelLp` | The same names in `WienerByParts`. |

## No arbitrage in one period

The theorem for finitely many assets is now a case of the one on optimal portfolios in
`Pricing.FTAP.OnePeriodUtility`, which also holds `NoArbitrage`, `IsCentringMeasure` and
`gainsKernel`, under the same names.

| Earlier API | Current API |
|---|---|
| `exists_global_min_potential` | `exists_forall_potential_le_iff_noArbitrage`, an equivalence. Measurability of `Y` is not needed. |
| `integral_logistic_smul_eq_zero` | `forall_potential_le_iff_isCentringMeasure`: the minimisers are the portfolios whose logistic weight is a pricing density. |
| `exists_pos_lower_bound` | `exists_mul_norm_le_lintegral_neg_inner`, for the losses. |
| `self_le_softplus`, `posPart_le_softplus` | Removed. |

## Stopping times and Grönwall's inequality

| Earlier API | Current API |
|---|---|
| `FilteredIto.CommonOptional.lt_dyadic`, `FilteredIto.CommonOptional.dyadic_le` | `lt_dyadicAfter`, `dyadicAfter_le` |
| `Heston.gronwall_timeMeasure` | `Volterra.gronwall_timeMeasure` |
| `expPartial`, `continuous_expPartial_mul`, `mul_setIntegral_pow_div_factorial`, `one_add_mul_setIntegral_expPartial` | Removed with the earlier proof of Grönwall's inequality. |

## Completed probability spaces

The completed space is in `Probability.Martingales.CompletedFiltration`, for every probability model,
together with `ItoLocalMartingale.nullAugmentation`. The earlier names below are relative to
`MathFinLib.BlackScholes.AmericanPut.Stopping`, the current ones to `MathFinLib`.

| Earlier API | Current API |
|---|---|
| `completedMeasurableSpace`, `completedMeasure`, `completedAmbientFiltration`, `ambient_le_completion`, `completion_trim_original`, `integral_completion_original` | Same names. The filtration may have any ordered set of times. |
| `completedMeasure_apply_of_measurableSet` | `completedMeasure_apply`, for every set |
| `indep_completion` with `m₁ ≤ mΩ` and `m₂ ≤ mΩ` | `indep_completion` without these two hypotheses |
| `hasLaw_completion` with `Measurable f` | `hasLaw_completion` without this hypothesis |
| `bounded_supermartingale_completion` | `supermartingale_completion`, with no bound on the process |
| `brownian_isPreBrownianReal_completed` | `IsFilteredPreBrownian.completion` in the namespace `ProbabilityTheory`, for every filtered pre-Brownian motion. `brownian_completed_filtered` is its case for `brownian`. |

## Itô's formula for a function on the plane

| Earlier API | Current API |
|---|---|
| `BlackScholes.AmericanPut.Stopping.plane_ito_localMartingale` with `hW : IsPreBrownianReal W P` and `hmeas` | Same name, for a Brownian motion of any filtration `ℱ` (`hW : IsFilteredPreBrownian W ℱ P`), with the local martingale on `ℱ` itself. Pass `hW.isFilteredPreBrownian hmeas` for the natural filtration. |
| `planeGenerator_continuous` in `Stopping.Localization.PlaneDynkin` | The same name in `Stopping.Verification.PlaneIto`. |

## One stochastic calculus

The Itô integral of a locally bounded integrand against Brownian motion is proved to be the integral
against a semimartingale. Under the conditions stated in each theorem, every notion of an Itô process
gives an Itô differential (`HasItoDifferential`), `IsItoProcessUntil` for the time `T` only, and a
process with an Itô differential on `[0, T]` agrees there with a continuous semimartingale. Stopped
integrals use the stochastic intervals of BrownianMotion. Itô's formula in time and space takes one
hypothesis `HasC12On`. All names below are relative to `MathFinLib.FilteredIto` unless they are written
in full.

| Earlier API | Current API |
|---|---|
| `CommonIto.ItoProcFrom` and its lemmas `initial_ae`, `lift`, `restrict`, `ofCoefficients` | `CommonIto.ItoProc`, whose start is now a random variable. A real start `x` is the constant `fun _ ↦ x`. |
| `CommonIto.ito_formula_from`, `ito_formula_all_from`, `ito_formula_at_from`, `ito_formula_localised_from`, `ito_formula_random_time_from`, `ito_formula_stopped_from` | The same names without `_from`. |
| `CommonIto.ItoProc.toFrom` | Removed. There is one structure. |
| `CommonIto.HasC12On` | `MathFinLib.HasC12On` in `Probability.Analysis.PartialDerivatives`. The time derivative is asked on the interior of the set. |
| `ito_formula_localState_c12` | Same name. The hypotheses on the derivatives are one hypothesis `HasC12On u u_t u_x u_xx s`. |
| `CommonIto.ito_formula_stochasticIntegral` | Same name, with a random start. |
| `MathFinLib.HasItoDifferential.continuousOn` | `MathFinLib.HasItoDifferential.ae_continuousOn` |
| `CommonIto.measurable_exit` | `CommonStopping.measurable_apply_exitCap` |
| `MathFinLib.contDiff_two_of_hasLineDerivAt` | `MathFinLib.contDiffOn_two_of_hasLineDerivAt`, on an open set |
| `CommonStopping.stochInterval τ`, `measurableSet_stochInterval` | `stochIcc 0 τ` of BrownianMotion, `MathFinLib.measurableSet_stochIcc_zero` |
| `beforeStop τ`, `measurableSet_beforeStop` | `stochIoc 0 τ` of BrownianMotion, `MathFinLib.measurableSet_stochIoc_zero` |
| `(beforeStop τ).indicator H`, `beforeStop_indicator_apply` | `MathFinLib.cutIoc τ H`, `MathFinLib.cutIoc_coe_apply` |
| `driftPath_beforeStop`, `norm_sq_indicator_beforeStop`, `memLp_indicator_beforeStop`, `LocalIto.PathwiseSquareIntegrable.indicator_beforeStop` | `driftPath_cutIoc`, `norm_sq_cutIoc`, `memLp_cutIoc`, `LocalIto.PathwiseSquareIntegrable.cut` |
| `CommonStopping.stochInterval_eq_iInter` | Removed. `stochIcc` is predictable by `MathFinLib.measurableSet_stochIcc_zero`. |
| `CommonIto.exists_isStop_abs_le` | `CommonStopping.exists_isStop_norm_le`, for a process with values in a normed space |
| `MathFinLib.isStronglyPredictable_comp_path` | `isStronglyPredictable_comp`, for any filtration, a function `f : ℝ≥0 → E → F` and a continuous adapted process with values in `E`. For the natural filtration pass `stronglyAdapted_natFiltration`. |
| `MathFinLib.IsIntegralOperator.localItoMod_ae_eq`, `MathFinLib.exists_isLocalMartingale_localItoMod_ae_eq` | Same names in `Probability.Martingales.Semimartingale.BrownianIntegral`, for a predictable integrand that is locally bounded. The first asks that it is square integrable in time on every path, and needs no complete filtration. The second is for every version `v` of `σ` with that property; for `σ` itself pass `v = σ`. |
| `MathFinLib.ItoFormulaAdapted.isLocalMartingale_localItoProcess_iff_drift_eq_zero`, `isLocalMartingale_localItoProcess_iff_ae_prod`, `exists_decomposed_version_localItoProcess`, `MathFinLib.DriftUniqueness.isLocalMartingale_iff_drift_eq_zero`, `isLocalMartingale_iff_drift_eq_zero_of_horizon`, `ae_forall_Ioc_eq_zero_iff_ae_prod` | `MathFinLib.HasItoDifferential.isLocalMartingale_iff` and `exists_isLocalMartingale`, for any drift that is integrable in time, on a filtration with the null sets at time zero. The drift vanishes for almost every time along almost every path; the form with the product measure is not restated. |
| `MathFinLib.monotone_setIntegral_Ioc`, `MathFinLib.locallyBoundedVariationOn_driftPath_comp` | Same names, for a rate that is integrable on each interval `(0, τ t]`, with a monotone clock `τ`. |

## One theory of stochastic differential equations

A solution of `dX = b(t, X) dt + σ(t, X) dB` on `[0, T]` is `FilteredIto.IsSDESolution`, for a state
with finitely many coordinates and a finite Brownian family on any filtration;
`FilteredIto.IsScalarSDESolution` is the case of a real state, and `FilteredIto.SolvesSDE` is a
solution on `[0, ∞)`. A solution is adapted with every path continuous. The earlier scalar theories
took predictable square-integrable processes on the natural filtration instead: on a filtration with
the null sets at time zero, a process that has the Itô differential of the equation has a version of
the new kind (`HasItoDifferential.exists_version`). The rate of convergence of the Picard iterates,
`(2 (T L_b² + L_σ²) T)ⁿ / n!` for the squared distance, was proved for the earlier map and is not in
the library any more.

All names below are relative to `MathFinLib.FilteredIto` unless they are written in full.

| Earlier API | Current API |
|---|---|
| `IsLipschitzSDESolution T hBm b σ x₀ X H` | `IsScalarSDESolution (.singleton hB) (fun _ ↦ b) (fun _ x _ ↦ σ x) T (fun _ ↦ x₀) X`. There is no integrand `H`. |
| `exists_continuous_lipschitz_sde`, `exists_lipschitz_sde_solution`, `exists_continuous_lipschitz_sde_on_small_horizon`, `MathFinLib.SDEExistence.picardMap_exists_unique_fixedPoint` and its form on any horizon | `LipschitzCoeff.exists_unique_isScalarSDESolution`; in the usual form for one Brownian motion, `exists_unique_isScalarSDESolution_of_abs_le`. The filtration is any one that contains the null sets at time zero; `IsBrownianFamily.nullAugmentation` gives one. |
| `IsLipschitzSDESolution.indistinguishable`, `MathFinLib.IsL2SolutionPair` and its `uniqueness`, `uniqueness_ito`, `MathFinLib.sde_pathwise_uniqueness` | `IsScalarSDESolution.ae_forall_eq_of_lipschitzWith`, `IsSDESolution.ae_forall_eq_of_lipschitzWith`. `IsL2SolutionPair` allowed any linear isometry in place of the Itô integral, and a square-integrable forcing term; a forcing term that is a càdlàg process belongs to the semimartingale equation, `MathFinLib.exists_isSemimartingaleEquationSolution`. |
| `CommonIto.sdeItoProc`, `MathFinLib.SDEExistence.sde_pathwise_decomposition`, `sde_pathwise_drift_eq_setIntegral` | `IsScalarSDESolution.hasItoDifferential` |
| `MathFinLib.SDEExistence.picardMap`, `picardSolution`, `bandEnergy`, `lipComp` and their lemmas, `l2ItoProcess` and its lemmas | Removed with the earlier theory. |
| `MathFinLib.gronwall_zero_of_le_const_mul_integral` | `MathFinLib.eq_zero_of_le_integral_of_not_integrableOn_inv` with a linear modulus, or `MathFinLib.Volterra.gronwall_timeMeasure` |
| `MathFinLib.Volterra.volterra_iterate_le`, `MathFinLib.Volterra.existsUnique_fixedPoint_of_volterra` | `MathFinLib.Volterra.iterate_integral_le` and the same name `existsUnique_fixedPoint_of_volterra`, in `Probability.Analysis.Gronwall`. For continuous adapted processes, `exists_fixedPoint_of_lintegral_runningSup_sub_sq_le`. |
| `MathFinLib.sq_intervalIntegral_le` | `MathFinLib.sq_integral_le_measureReal_mul` |
| `CommonIto.feynman_kac_family`, `integral_eq_of_generator_eq_zero` | `MathFinLib.HasItoDifferential.condExp_discounted_eq`, `MathFinLib.HasItoDifferential.integral_discounted_eq`. The value is dominated by an integrable variable, not bounded. |
| `CommonIto.feynman_kac_sde`, `MathFinLib.FeynmanKacDiffusion.expectation_discounted_eq_of_pde` | `IsSDESolution.condExp_discounted_eq`, `IsSDESolution.integral_discounted_eq`; for a real state, the same names in `IsScalarSDESolution` |
| `CommonIto.isBrownianFamily_natFiltration` | `CommonNoise.isBrownianFamily_natFiltration` |
| `ito_formula_L2`, `ito_formula_L2_at`, `ito_formula_L2_integral`, `ito_formula_contAdapted`, `ContAdaptedBdd` and the density of its members | Removed. `MathFinLib.HasItoDifferential.comp_time_of_isOpen` is Itô's formula for an Itô process on a filtration with the null sets at time zero, without a bound on the derivatives. With `f_x(B)` in `L²` the stochastic term is the `L²` integral: `CommonIto.ito_formula_brownian_itoProcessCLM`. |
| `MathFinLib.Heston.CommonAffineTransform.IsHestonState hP T p hρ x₀ v₀ X V` | `MathFinLib.Heston.IsHestonState hB T p x₀ v₀ X V`, for a family `B : Fin 2 → ℝ≥0 → Ω → ℝ`. It is `IsSDESolution` with the drift `Heston.hestonDrift p` and the diffusion `Heston.hestonDiffusion p`; the bound on `ρ` is asked where it is used. That `V` is not negative was a field, and is now `IsHestonState.ae_forall_nonneg`, for `κ θ ≥ 0` and `v₀ ≥ 0`. |
| `CommonAffineTransform.exists_isHestonState`, `CommonState.exists_heston_state` | `MathFinLib.Heston.exists_isHestonState`: one pair of processes for all horizons, on a filtration with the null sets at time zero |
| `CommonYamada.heston_unique_common`, `IsHestonState.restrict` | `MathFinLib.Heston.IsHestonState.ae_forall_eq`, `MathFinLib.Heston.IsHestonState.mono_horizon` |
| `CommonAffineTransform.exists_hestonState_charFun`, `exists_hestonState_charFun_trap`, `IsHestonState.feynman_kac` | `MathFinLib.Heston.exists_isHestonState` for the state, on a filtration with the null sets at time zero, then `MathFinLib.Heston.IsHestonState.charFun_logSpot`, `charFun_logSpot_trap`, `integral_discounted_eq` |
| `MathFinLib.Heston.exists_cir_strong_solution`, `exists_cir_l2_solution`, `CommonCIR.exists_cir_on_common_filtration` | `MathFinLib.exists_isSquareRootDiffusion`, for any signs of `κ` and `θ` and several Brownian motions, on a filtration with the null sets at time zero |
| `MathFinLib.Heston.cir_strong_solution_unique`, `cir_pathwise_unique`, `CommonYamada.cir_unique_common` | `MathFinLib.IsSquareRootDiffusion.ae_forall_eq`, or `HolderCoeff.ae_forall_eq` |
| `MathFinLib.Heston.cirDrift p`, `cirDiffusion p` | Written out: `fun _ v ↦ κ * (θ - v)` and `fun _ v j ↦ β j * √v` in `MathFinLib.IsSquareRootDiffusion` |
| `MathFinLib.Heston.cirDiffusion_not_globally_lipschitz`, `sqrt_holder_sq` | `MathFinLib.not_lipschitzWith_mul_sqrt`, `MathFinLib.sq_sqrt_sub_sqrt_le` |
| `MathFinLib.Heston.pathwise_unique_of_yamada`, `yamada_estimate` and the `yamada…` functions | `HolderCoeff.ae_forall_le`, `MathFinLib.HasItoDifferential.ae_forall_le`. The estimate is `MathFinLib.HasItoDifferential.lintegral_ofReal_le_of_isYamadaFunction`, with its limit `exists_forall_lintegral_ofReal_le`; the functions are `MathFinLib.exists_isYamadaFunction`, in `Probability.Analysis.YamadaFunction`. |
| `MathFinLib.Heston.l2ItoProcess_nonneg_of_cir_type`, `cir_sqrt_nonneg` | `MathFinLib.HasItoDifferential.ae_forall_le`, `MathFinLib.IsSquareRootDiffusion.ae_forall_nonneg` |
| `MathFinLib.Heston.CommonAffine` (`affTest`, `cutoff`, …), `CommonAffineStopped` | `MathFinLib.HasItoDifferential.condExp_affineExp`: the transform of any Itô process whose Riccati equation holds along the path. `stopped_affine` and `stopped_affine_ell` are `MathFinLib.Heston.IsHestonState.integral_transform_stopped`, for `κθ ≥ 0` and `v₀ ≥ 0`, at any stopping time of `ℱ` before which the log-price is bounded above (the earlier statements asked `V ≥ 0` and no sign of `κθ`, and stopped at the exit time of `\|X\| + V` seen at rational dates, which is an optional time); without stopping the transform is a local martingale, `IsHestonState.exists_isLocalMartingale_transform`. |
| `MathFinLib.ReflectedSDE.exists_continuous_reflected_lipschitz_sde`, `IsReflectedSDESolution T hBm b σ x₀ X L H` | `MathFinLib.ReflectedSDE.exists_isReflectedSDESolution`, `IsReflectedSDESolution hB b σ T y X L`: any filtration with the null sets, several Brownian motions, coefficients that depend on time, a random start |
| `MathFinLib.ReflectedSDE.exists_reflected_lipschitz_sde_solution` | `MathFinLib.ReflectedSDE.exists_isReflectedSDESolution` |
| `IsReflectedSDESolution.indistinguishable`, `IsReflectedSDESolution.ae_eq_reflectedPath` | `MathFinLib.ReflectedSDE.IsReflectedSDESolution.ae_forall_eq` |
| `MathFinLib.ReflectedSDE.lintegral_iSup_ito_sq_le`, `lintegral_iSup_drift_sq_le` | `CommonPathCLM.lintegral_iSup_itoContinuousMod_le` for the stochastic term; the bound of the drift is part of the proofs that use it. |
| `MathFinLib.ReflectedProcess.exists_predictable_reflection` | `exists_predictable_modification`, for any adapted process with almost surely continuous paths |
| `MathFinLib.ReflectedSDE.reflectedPicardMap`, `reflectedPath` and their lemmas, `MathFinLib.ReflectedProcess.gridSup` and its lemmas | Removed with the earlier proof. |

## One exit time

The first time at which a path is outside a set, capped at a horizon, is `MathFinLib.exitCap`. For a
continuous adapted process and an open set it is the stopping rule `MathFinLib.exitRule`. The names
in the first three rows below were in `BlackScholes.AmericanPut.Stopping`.

| Earlier API | Current API |
|---|---|
| `firstContactTime Z T`, `firstContactRule` | `exitCap T Z {0}ᶜ`, and `exitRule` for the set `{0}ᶜ`. `firstContactTime_mem` is `notMem_exitCap`, and `firstContactTime_pos_before` is `mem_of_lt_exitCap`. `Z` may be negative. |
| `firstContactTime_le_iff`, `measurable_zero_hit` | Removed. `exitRule` contains that the exit is a stopping time. |
| `rectangleExitRule`, `rectangleMargin` and their lemmas (`rectangleExitRule_before`, `_pos`, `_spatial_bound`, `_boundary`, and `rectangleMargin_continuous`, `_adapted`, `_nonneg`, `_terminal`) | `exitRule` for the ball of radius `R` around `x`, with the horizon `δ`; `exitCap_pos`, `mem_of_lt_exitCap`, `mem_of_le_exitCap`, `exitCap_cases` |
| `localizationMargin` and its lemmas (`localizationMargin_continuous`, `_adapted`, `_nonneg`, `_terminal`) | `interiorSet`. `interiorRule` is the exit from it. `interiorRule_le_contact`, `interiorRule_eventually_after` and `interiorRule_tendsto_contact` compare it with `exitCap T Z {0}ᶜ`. |
| `classicalContactRule r q σ hp hadapt hpaths hK hS T` | `classicalContactRule K r q σ S hp hadapt hpaths T` |
| `brownianClassicalContactRule hp hK hS T` | `brownianClassicalContactRule K S hp T` |
| `FilteredIto.CommonIto.exitCap` and its lemmas | The same names in `MathFinLib`, in `Probability.Brownian.ExitTime`. That the exit is a stopping time of the filtered calculus is `FilteredIto.CommonStopping.isStop_exitCap`. |
| `FilteredIto.CommonOptional.exitTime` and its lemmas (`exitTime_le_of_mem`, `exitTime_lt_iff`, `exitTime_eq_of_lt`, `le_of_le_exitTime`, `isOptional_exitTime`, `eventually_exitTime_eq`) | `FilteredIto.CommonOptional.ratExitTime`: the infimum over rational dates, for a path that is continuous almost surely. The lemmas have `ratExitTime` for `exitTime` in their names. |
| `MathFinLib.exitTime_monotone` | `MathFinLib.exitTime_mono`, with the path as an explicit argument |
| `MathFinLib.exists_rat_time_below` | Removed, no use was left. |

A continuous path reaches a closed set at the hitting time. This was proved for three kinds of index
and value, and is in `Probability.Martingales.ContinuousExit` once, for hitting times that start at
any time `n`.

| Earlier API | Current API |
|---|---|
| `hittingAfter_bot_le_iff_of_continuous` | `hittingAfter_le_iff_of_isClosed`, with the start `⊥`. It gives a time in `[⊥, t]`. |
| `hittingAfter_bot_mem_of_le_of_continuous`, `hittingAfter_mem_of_le_of_continuous` | `hittingAfter_untopA_mem_of_isClosed`, for a finite hitting time |
| `hittingAfter_le_iff_forall_infDist_lt`, `measurableSet_forall_infDist_lt` | `exists_measurableSet_iff_exists_mem_of_isClosed` |
| `reachSet`, `mem_reachSet_iff`, `measurableSet_reachSet` | `exists_measurableSet_iff_exists_mem_of_isClosed`, for the closed set `[b, ∞)` |
| `exists_max_norm` | Removed. `IsCompact.exists_isMaxOn` of Mathlib gives it. |
| `StronglyAdapted.isStoppingTime_hittingAfter_norm`, `StronglyAdapted.isLocalizingSequence_hittingAfter_norm` | Same names, with the start of the hitting time as the last argument before the measure |

## Coherent risk on bounded losses

The representation theorems of `Risk/Delbaen.lean` took monotonicity, translation invariance,
homogeneity and subadditivity as four hypotheses. They now take one,
`IsCoherentOnBoundedLosses ρ`, with the fields `mono`, `add_const`, `const_mul` and `add_le`.
`delbaen_representation` takes `ρ` implicitly.

The representation theorems are now the coherent case of `convexRisk_representation`, and the closure
theorem behind them holds for convex sets.

| Earlier API | Current API |
|---|---|
| `HasFatouProperty`, `exists_mem_Icc_of_monotone`, `IsConvexRiskMeasure.congr_ae`, `Lp.mem_Icc_const_of_norm_le` | Same names and statements in `Risk.ConvexRepresentation`, which `Risk.Delbaen` imports. |
| `Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence` | Same name, for a convex set. The hypotheses that it contains zero and is a cone are gone. |
| `Lp.FatouClosure.iff_mem_weakStarClosure` | Same name, without the hypothesis `0 ∈ C`. |
| `Lp.toL1_notMem_closure` | Same name, for the part of the set in a ball of any radius, which is a new argument. |
| `Lp.bound_polar` | `Lp.weakStarClosure_inter_closedBall_subset` |

## The exercise boundary of the American put

| Earlier API | Current API |
|---|---|
| `physical_stock_normalization` | `brownianUsualExerciseBoundary_eq_scaled_canonical` |
| `physical_log_normalization` | `brownianUsualLogBoundary_normalization` |
| `brownianUsualExerciseBoundary_eq_scaled_canonical`, `brownianUsualLogBoundary_normalization` with `0 ≤ q` and `q ≤ r` | Drop both hypotheses. The rate may be zero. |

## The horizon of the canonical American put price

| Earlier API | Current API |
|---|---|
| `canonicalPrice k h x t`, `canonicalStockPrice k h S t` with `t : ℝ`, and the theorems on them | The horizon is `T : ℝ≥0`. A real time `t` is `t.toNNReal`. |
| `canonicalGridPrice k h x t n`, `canonicalGridPrice_tendsto`, `brownianGridPrice_tendsto_canonical` | The same change of argument. |
| `canonicalPrice_continuous` on `ℝ × ℝ`, `canonicalPrice_monotone_time` on `ℝ` | Same names, on `ℝ≥0`. The real-time forms are `canonicalPrice_clamped_continuous` and `canonicalPrice_clamped_monotone_time`. |
| `canonicalPrice_le_stationaryPutCap`, `canonicalPrice_contact_below_stationary_join`, `deficit_nonneg` with `d < 0` and `0 ≤ t` | Same names. Drop both hypotheses and pass a horizon in `ℝ≥0`. |
| `stationaryPutCap_ge_payoff`, `stationaryPutCap_nonneg`, `stationaryPutCap_upper_support` with `d < 0` | Same names. Drop the hypothesis (`join_neg` proves it). |
| `iSup_canonicalPrice_scale hk x hc` with `c : ℝ` | `iSup_canonicalPrice_scale x hc` with `c : ℝ≥0`, for any `k`. |
| `canonicalPrice_spatial_deriv_eq_stock hk hh hhk ht` | `canonicalPrice_spatial_deriv_eq_stock k h x T`, with no hypotheses. |
| `no_linear_deficit hk hm` with `0 < k`, `0 < m` | Same name, with `0 ≤ k`, no hypothesis on `m`, and a horizon `T : ℝ≥0`. |

## Exercise at the dates of a grid

| Earlier API | Current API |
|---|---|
| `expectedReward_roundUp_tendsto`, `expectedReward_roundUp_tendsto_of_mesh` | `integral_roundUp_tendsto`, for any bounded reward with right-continuous paths. |
| `gridValue_tendsto_americanValue_of_mesh` | `gridValue_tendsto_americanValue`, for any positive mesh that tends to zero. |
| `StoppingRule.roundUp_time_tendsto_of_mesh` | `StoppingRule.roundUp_time_tendsto`, for any positive mesh that tends to zero. |
| `Binomial.exerciseValue_market_europeanPutPayoff` | `Binomial.exerciseValue_market`, for any payoff of the spot. |
| `BlackScholes.exerciseValue_europeanPutPayoff_eq_putRewardAt` | `BlackScholes.exerciseValue_market`, for any payoff of the spot. |
| `BlackScholes.americanPrice_market_europeanPutPayoff hWmeas hW hpaths hσ hTH hK hr hS` | Same name, under every pricing measure and for any real strike and rate. It takes `0 < σ`, `0 < S₀`, the strike and the pricing measure. |

## The down-and-out call

| Earlier API | Current API |
|---|---|
| `value_continuousDownOutCall_of_carry`, `value_continuousDownOutCall`, `value_continuousDownOutCall_eq_image`, `value_continuousDownOutCall_dividends_eq_image`, `knockInValue_gbm_eq_image` with `H < S` | Same names with `H ≤ S`. A caller that has `h : H < S` passes `h.le`. |

## Worked examples

| Earlier API | Current API |
|---|---|
| `Examples.CounterpartyRisk.revealedStock`, `sampleMarket`, `sampleMarket_prices` | `Examples.FairCoin.stockValue`, `market`, `isPricingMeasure_law` |
| `Examples.CounterpartyRisk.half` | Removed. It was the parameter of the law, which is now `Examples.FairCoin.law`. |
| `Examples.DelbaenStress.certainLoss_stress_exceeds` | Moved to `MathFinLibTest/RiskRepresentation.lean`. |

## The exponential clock

| Earlier API | Current API |
|---|---|
| `Cox.expClock_null_neg` | Removed. `Cox.expClock_nonneg_ae` says the same as an almost sure statement. |
| `Cox.cox_mixing_survival` for a family `Λ : ℝ → Ω₁ → ℝ` at a time `t` | Same name, for one measurable level `L` that is almost surely nonnegative: `L := Λ t`. |
| `Cox.cox_mixed_survival` | `Cox.measure_lt_defaultTime_prod`, for the first time the hazard reaches the clock. For another time, rewrite the survival event and use `Cox.cox_mixing_survival`. |

## Arrival times of a claim or Poisson stream

The counting hypothesis was stated at every real time, which no process satisfies: at a negative time
no arrival count exists. It is now `IsArrivalCount ξ N μ`: almost surely, for every `t : ℝ≥0` and `n`,
`n ≤ N t ω ↔ arrivalTime ξ n ω ≤ t`. A Poisson process counts its own interarrival times
(`IsPoissonProcess.isArrivalCount`).

| Earlier API | Current API |
|---|---|
| `IsClaimCount` | `IsArrivalCount` |
| `claimCount_ae` | `IsPoissonProcess.isArrivalCount`; that the interarrival times are positive is `IsPoissonProcess.ae_interarrival_pos`. |
| `exists_surplus_neg_iff_of_path` | `exists_surplus_neg_iff`, for the path of one scenario. |
| `map_count_eq_poissonMeasure`, `map_add_count_eq_poissonMeasure`, `thinned_streams_of_arrival_times` | Same names, with `N : ℝ≥0 → Ω → ℕ` and `IsArrivalCount`. |
| `measurable_count_comap` | Removed. `IsArrivalCount.indepFun` gives the independence it was used for. |
| `PoissonInterarrival.survival_eq`, `survival_factorizes`, `map_firstArrival_eq_expMeasure` | Removed. `IsPoissonProcess.interarrival_iid` gives the law of every interarrival time, and `Cox.defaultSurvival_const` the survival probability, for a time `τ` that is almost surely the first arrival. Both ask for a Poisson process. The earlier lemmas asked only that the counts have Poisson laws. |
| `IsPoissonProcess.cramerLundberg_ruin_le`, `IsPoissonProcess.embedded_ruin_le` | Same names, for claims of any sign and with `0 ≤ c` and `0 ≤ R`. The first has no hypothesis that the claims are nonnegative. |

## One notion of a self-financing portfolio

A portfolio is self-financing if its value is an Itô process whose differential is the sum of the
holdings times the differentials of the prices (`ContinuousMarket.IsSelfFinancingPortfolio`).
`IsSelfFinancing M hB T φ ψ` is the case of a market `M` with holdings `φ i` of its assets and `ψ`
units of its numéraire, for a finite Brownian family `hB` on any filtration. The market for one stock and
a bank account with Lebesgue and Brownian coefficients is gone. Holdings are indexed by the assets, so
a holding `φ` of one stock is `fun _ ↦ φ`. Names without a prefix are in `MathFinLib.ContinuousMarket`.

| Earlier API | Current API |
|---|---|
| `ItoMarket`, `stockGain`, `bankGain` | Removed. The prices of a market are Itô processes by hypotheses `HasItoDifferential`. |
| `IsSelfFinancing D φ ψ` | `IsSelfFinancing M hB T (fun _ ↦ φ) ψ`. The integrability is asked of the gain of the whole portfolio. |
| `portfolioValue M φ ψ`, `Admissible M T φ ψ` | Same names, with one holding for each asset. |
| `SimpleStrategy.isSelfFinancing` | Same name, for any numéraire that is an Itô process. |
| `SimpleStrategy.shares_predictable`, `bankUnits_predictable`, `afterFactor` lemmas `integrate_afterFactor`, `integral_afterFactor` | Removed. A position opened at a date has the differential `HasItoDifferential.mul_sub_min`. |
| `ItoFormulaAdapted.exp_eq_one_add_driftPath` | `ItoIntegralL2.exp_mul_eq_one_add_setIntegral_Ioc` |
| `ItoFormulaAdapted.integrableOn_Ioc_of_continuousOn` | `ItoIntegralL2.integrableOn_Ioc_of_continuousOn` |

## The Black–Scholes hedge up to the maturity

The delta hedge is a statement about Itô differentials on the closed interval `[0, T]`, for a stock with
any drift. The statements on `[0, T']` for `T' < T` and the separate settlement at the expiry are
gone. The holdings are functions of the path `S` of the stock. Names without a prefix are in
`MathFinLib.Contracts.BlackScholes`.

| Earlier API | Current API |
|---|---|
| `MathFinLib.bs_delta_hedge_replication`, `MathFinLib.bsCallPrice_delta_hedge_replication` | `MathFinLib.hasItoDifferential_discounted_bsCallPrice`, for any positive price with constant volatility. |
| `europeanCall_deltaHedge`, `tendsto_hedge_europeanCall_payoff` | `europeanCall_deltaHedge`: the initial value, the differential on `[0, T]` and the payoff at `T`. |
| `europeanCall_selfFinancing` | `MathFinLib.hasItoDifferential_bsCallPrice` |
| `europeanCall_isSelfFinancing` | Same name, up to and including `T`, for any drift. For any price process, `MathFinLib.isSelfFinancingPortfolio_hedge`. |
| `europeanCall_hedge_admissible`, `portfolioValue_hedgeDelta_hedgeBankUnits` | `europeanCall_admissible`, `portfolioValue_hedge` |
| `hedgeDelta K r σ S₀ T B`, `hedgeBankUnits K r σ S₀ T B` | `MathFinLib.hedgeDelta K r σ T S`, `MathFinLib.hedgeBankUnits K r σ T S`, with the path `S` of the stock. |
| `hedgeValue`, `hedgeBank` | `bsCallPrice K r σ (S t ω) (T - t)`, and `hedgeBankUnits` times the bank account (`MathFinLib.hedgeBankUnits_mul_exp`). |
| `settledCallValue`, `settledCallShares`, `settledCallBankUnits` and modules `CallSettlement`, `CallSettlementFinancing` | Removed. The hedge itself reaches the expiry. |
| `settledCall_isSelfFinancing_discounted` | `europeanCall_isSelfFinancing` with `ContinuousMarket.isSelfFinancingPortfolio_div_iff` for units of the bank account. |
| `pathAssets_solves_sde` | `pathAssets_strong_solution`, `hasItoDifferential_pathAssets` |
| `discount_pathAssets_solves_sde`, `discounted_pathAssets_solves_sde` | `hasItoDifferential_discounted_pathAssets` |
| `itoMarket` and module `BlackScholesItoMarket` | Removed. `hasItoDifferential_pathAssets` and `HasItoDifferential.exp_mul` are the prices of `market`. |
| `physical_longStock_selfFinancing` | `longStock_isSelfFinancing` |
| `isStronglyPredictable_diffusion_pathAssets`, `isStronglyPredictable_discountedDiffusion` | `isStronglyPredictable_pathAssets`, for a driver adapted to any filtration. |
| `MathFinLib.deltaHedgeIntegrand` and its lemmas, `memLp_two_deltaHedgeIntegrand`, `europeanCall_deltaHedge_eq_itoProcessCLM` | `deltaHedgeLp`, `discounted_bsCallPrice_ae_eq` |
| `sq_diffusion_pathAssets`, `integral_sq_diffusion_pathAssets_le` | `sq_pathAssets`, `integral_sq_pathAssets_le` |
| `MathFinLib.tendsto_bsCallFormula_gbm_payoff` | `MathFinLib.tendsto_bsCallPrice_payoff`, along any filter. |
| `MathFinLib.timeCap` and its lemmas | Removed. |
| `Merton.equityGain_isStronglyPredictable`, `Merton.continuousOn_equity_data` | Removed. `Merton.hasItoDifferential_equity` is the differential of the equity. |

## Loss-versus-rebalancing

The price of the pool is any positive Itô process, and the rebalancing strategy is a self-financing
portfolio. Names are in `MathFinLib.DeFi`.

| Earlier API | Current API |
|---|---|
| `rebalancingValue`, `cpRebalancingValue` | `IsRebalancingValue hB T V P R`: `R` is the value of the strategy along `P`. |
| `poolValue_eq_rebalancingValue_add_correction` | `isRebalancingValue_iff` |
| `rebalancingValue_sub_poolValue_eq_lvr`, `lvr_nonneg` | `IsRebalancingValue.sub_poolValue_eq`, `IsRebalancingValue.poolValue_le` |
| `lvr_constantProduct`, `lvr_constantProduct_eq_sigma_sq_over_eight` | `IsRebalancingValue.sub_cpPoolValue_eq`, for a random volatility; `exists_isRebalancingValue_geometricBrownian` for a geometric Brownian price, which asks `L ≥ 0` and a filtration with the null sets at time zero (`nullAugmentation`). |
| `losses_nonneg` | `IsRebalancingValue.poolValue_le` for the loss over time. The static loss is `impermanentLoss_nonpos`. |
| `gbmLogPrice`, `rebalancingValue_id_eq_price`, `continuous_rebalancingHolding`, `cpCurvature_pointwise`, `cpPoolCurvature_nonpos`, `continuousOn_cpPoolCurvature` | Removed. |

## Bond markets indexed by the yield

A market with numéraire `(1 + y)^⌊t⌋` exists for `y > -1` only, and the statements about a family of
such markets asked for one at every real yield.

| Earlier API | Current API |
|---|---|
| `price_family_eq_bondPriceDisc` | `price_family_eventuallyEq_bondPriceDisc`, near a yield `y > -1`. |
| `sum_deriv_keyRate_eq_deriv_price`, `hasDerivAt_price_yield`, `hasDerivAt_deriv_price_yield` | Same names, with `0 < 1 + y` in the hypotheses. `exists_yieldFamily` gives such a family. |

## The heat kernel

There is one heat kernel, in `Probability.Gaussian.GaussianKernel`: the Gaussian density on a
Euclidean space of any dimension.

| Earlier API | Current API |
|---|---|
| `FeynmanKacHeatEquation.heatKernel` | `heatKernel`. On the line `heatKernel_real` is the earlier formula: use `simp only [heatKernel_real]` in place of `unfold heatKernel`. |
| `FeynmanKacHeatEquation.heatKernel_nonneg`, `integrable_heatKernel`, `continuous_heatKernel` | `heatKernel_nonneg`, `integrable_heatKernel`, `continuous_heatKernel` |

## Gaussian value-at-risk and expected shortfall

`Risk/Gaussian.lean` keeps the closed forms `gaussianVaR` and `gaussianCVaR`. Its statements about the
formulas alone are gone, and its theorems are about losses.

| Earlier API | Current API |
|---|---|
| `gaussianVaR_affine`, `gaussianCVaR_affine` | `valueAtRisk_affine_of_hasGaussianLaw`, `expectedShortfall_affine_of_hasGaussianLaw` |
| `gaussianVaR_standard`, `gaussianCVaR_standard` | `valueAtRisk_of_hasLaw_stdNormal`, `expectedShortfall_of_hasLaw_stdNormal` |
| `gaussianCVaR_sub_VaR`, `gaussianCVaR_eq_VaR_plus_tail_term` | `expectedShortfall_sub_valueAtRisk_of_hasGaussianLaw` |
| `valueAtRisk_add_const_of_hasGaussianLaw`, `valueAtRisk_const_mul_of_hasGaussianLaw` | `valueAtRisk_affine_of_hasGaussianLaw` |
| `expectedShortfall_add_const_of_hasGaussianLaw`, `expectedShortfall_const_mul_of_hasGaussianLaw` | `expectedShortfall_affine_of_hasGaussianLaw` |
| `gaussianVaR_volatility_scaling` | `valueAtRisk_sum_range_of_hasLaw_gaussianReal` |
| `gaussianVaR_additive_at_rho_one`, `gaussianCVaR_additive_at_rho_one` (`Risk/Additivity.lean`) | `valueAtRisk_add_of_covariance_eq`, `expectedShortfall_add_of_covariance_eq` |

## Pricing measures with a bounded density

| Earlier API | Current API |
|---|---|
| `price_europeanCall_of_isPricingMeasure_bdd`, `exists_memLp_two_density_of_bdd`, `exists_memLp_two_withDensity_of_bdd`, `integrable_inv_ZTpred_const`, `ae_mul_ZTpred_const_neg`, `processToLpPredictable_neg` | Removed. `trim_eq_of_isPricingMeasure` (`Models/BlackScholes/Completeness.lean`) needs no bound on the density. |

## The market with two states and the discrete Itô formula

A market with two states is the market `fun _ : Fin 1 ↦ ![a, b]` with finitely many states. It has no
definitions of its own any more.

| Earlier API | Current API |
|---|---|
| `HasEMMTwoState a b`, `HasArbitrageTwoState a b` | `HasEMMMultiState (fun _ : Fin 1 ↦ ![a, b])`, `HasArbitrageMultiState (fun _ : Fin 1 ↦ ![a, b])` |
| `hasEMMTwoState_iff_multi`, `hasArbitrageTwoState_iff_multi` | Removed. The two sides are the same statement now. |
| `noArbitrage_of_emm`, `hasEMMTwoState_iff_not_hasArbitrage` | `noArbitrage_of_emm_multi`, `hasEMM_multi_iff_not_hasArbitrage` |
| `emm_of_signs`, `emm_of_signs_swapped`, `emm_of_trivial_market` | `hasEMMMultiState_two_iff` |
| `signs_opposite_of_not_hasArbitrageTwoState` | `not_hasArbitrageMultiState_two_iff` |
| `emmWeightUp z_up z_down`, `emmWeightDown z_up z_down` | `centringWeight z_up z_down`, `centringWeight z_down z_up` |
| `binomial_q_eq_emm`, `binomial_emmWeightDown_eq` | `centringWeight_binomial_up`, `centringWeight_binomial_down` |
| `itoDrift f' f'' μ σ` | Removed. Itô's formula for a process is `HasItoDifferential.comp_scalar`. |
| `itoDrift_log_gbm`, `gbm_log_volatility` | `BlackScholes.hasItoDifferential_log_pathAssets`: the drift and the noise of the log-price. |
| `itoDrift_id`, `itoDrift2D_no_time` | Removed. |
| Module `Probability.Brownian.Ito.ItoLemma` | Removed. `discrete_ito_formula_2d` and `discreteTaylorRemainder2D` are in `Probability.Discrete.DiscreteIto`. |

## One Itô formula

The Itô formulas for one Brownian motion on its own filtration are removed, with the integrals and
the lemmas that only they used. Itô's formula is stated on a filtration for which the driver is a
Brownian motion: `FilteredIto.CommonIto.ito_formula_predictable` for finitely many processes with
predictable coefficients, and `HasItoDifferential` for the rules of calculation. All modules named
here were in `Probability.Brownian.Ito`.

| Earlier API (module) | Current API |
|---|---|
| `ito_formula_L2_bddDeriv`, `_mk`, `ito_formula_td_L2`, `ito_formula_td_L2_bddDeriv`, `ito_formula_td_localized`, `exists_itoIntegral_const`, `heat_solution_itoIntegral_rep` and their lemmas (`ItoFormulaCLM`, `ItoFormulaTD`, `ItoFormulaTDRemainder`, `ItoFormulaRemainder`, `ItoFormulaLocalized`, `ItoIntegralRiemannBridgeTD`) | `FilteredIto.CommonIto.ito_formula_brownian_localItoMod`, which needs no growth condition; `memLp_trimMeasureT_of_abs_le_exp` with `FilteredIto.LocalIto.localItoMod_eq_continuousMod` identifies the stochastic term with the `L²` integral, as in `ito_formula_brownian_itoProcessCLM`. The bridge `itoIntegralCLM_of_bdd_cont_td` is `ItoIntegralRiemannBridge.itoIntegralCLM_of_bdd_adapted_cont`. |
| `ito_formula_gbm`, `discountedGBM_eq_itoIntegral`, `ito_formula_expBrownian`, `ito_formula_itoProcess`, `ito_formula_td_process`, `exists_fullHorizon_extension` (`ItoFormulaGBM`, `ItoFormulaItoProcess`, `ItoFormulaProcess`) | `Contracts.BlackScholes.pathAssets_strong_solution`, `hasItoDifferential_discounted_pathAssets`, and `ito_formula_brownian_localItoMod`; the extension of an integrand by zero is removed. |
| `ItoFormulaAdapted.*` for one and two processes, with `adaptedItoProcess` and `localItoProcess` (`ItoFormulaAdapted*`, `ItoFormulaTwoFactor*`) | `HasItoDifferential.comp_time_of_isOpen`, `comp_time`, `comp_time₂`, `comp_scalar`; `ito_formula_localState_scalar`. A process is one with `HasItoDifferential`. The filtration has the null sets at time zero, and for two processes both mixed derivatives are given. |
| `continuous_uncurry_of_bdd_partials`, `continuous_uncurry_of_continuous_partials`, `continuous_uncurry_three_of_continuous_partials` (`ItoFormulaAdaptedProcess`, `ItoFormulaTD`, `ItoFormulaTwoFactorUnbounded`) | `hasStrictFDerivAt_of_hasLineDerivAt` (`Probability.Analysis.PartialDerivatives`): with continuous partial derivatives the function is differentiable, hence continuous. |
| `ItoFormulaAdapted.ito_product_rule_process` and its lemmas (`ItoProductRule`) | `HasItoDifferential.mul` |
| `ItoFormulaAdapted.ae_exp_mul_of_ito_representation` | `HasItoDifferential.exp_mul`; for the linear equation, `HasItoDifferential.ae_forall_eq_geometric`. |
| `ito_formula_unrestricted`, `ito_formula_unrestricted_local`, `itoResidual` and its lemmas (`ItoFormulaUnrestrictedLocMart`) | `IsFilteredPreBrownian.isLocalMartingale_ito`, for the filtration itself, without the null sets. |
| `isStoppingTime_exitTime`, `isLocalizingSequence_exitTime`, `sigmaSeq`, `isLocalizingSequence_sigma`, `SummitC.*`, `SmoothTrunc` and `smoothTrunc_exists` (`ItoFormulaCutoff`, `ItoFormulaLocalized`) | `isStoppingTime_exitTime_of_measurable`, `isLocalizingSequence_exitTime_of_measurable`; the truncations are removed. |
| `ItoIntegralLocalised.localItoIntegral`, `predItoIntegral`, `clipItoMod`, `clipPredMod`, `pathLevel`, `denseLevel` and their lemmas (`ItoIntegralLocalised`, `ItoIntegralLocalisedLocalMartingale`, `ItoIntegralLocalisedPredictable`, `ItoIntegralPredictableL2`) | `FilteredIto.LocalIto.localItoMod`, the local Itô integral of a predictable integrand that is square integrable in time. Riemann sums: `FilteredIto.CommonIto.tendstoInMeasure_riemannσ_localItoMod` on equal steps, `tendstoInMeasure_pathLeftSum_localItoMod` on dyadic grids. |
| `ItoIntegralLocalised.clip`, `abs_clip_le`, `clip_eq_self`, `clip_isStronglyPredictable` | `clip` and its lemmas in the namespace `MathFinLib` (`Probability.Brownian.Girsanov.NovikovIto`); `clip_isStronglyPredictable` for any filtration, without `hBmeas`. |
| `ItoIntegralLocalised.tendsto_processToLpPredictable_clip` | `tendsto_Lp_clampM`, for any `L²` function. |
| `ItoIntegralLocalised.memLp_uncurry_trimMeasure_of_integral_sq_le` | `FilteredIto.LocalIto.memLp_trimMeasureT_of_integral_sq_le` |
| `itoProcessCLM_consist`, `itoIntegralCLM_cross_horizon`, `ae_eq_itoProcessCLM_*`, `itoProcessCLM_eq_terminal_of_ge` (`ItoIntegralCrossHorizon`) | `FilteredIto.CommonIto.localItoMod_eq_of_le_horizon` for the local integral; the last one has the same name in `FilteredIto.CommonProcessGeneral`. |
| `ItoIntegralPredictable.*` (`ItoIntegralPredictableRiemann`), `ItoIntegralProcessContinuousModification.itoProcessAssembled*` and `memLp_itoContinuousMod` (`ItoProcessPredictable`) | `tendstoInMeasure_pathLeftSum_localItoMod` for the Riemann sums; the assembled process is removed. |
| `ito_drift_expectation_identity`, `itoDrift_expectation_identity_adapted*`, `ItoDriftConditional.*`, `LocalisationInMeasure.tendstoInMeasure_prodMk`, `tendstoInMeasure_neg`, `tendsto_measure_compl_inter`, the fourth-moment lemmas `MeasureTheory.MemLp.integrable_pow_four` and the like (`ItoDrift*`, `ItoFormulaAdaptedDrift*`, `ItoStepSumFourthMoment`) | `HasItoDifferential.integral_comp_eq` (`Probability.Brownian.SDE.ItoExpectation`); the steps of the discrete proof are removed. |
| `constDoleans_sub_one_mem_range hB hBmeas hBcont T σ` | `constDoleans_sub_one_mem_range hB hBcont T σ`, for a Brownian motion of any filtration; it now also names the integrand. |
| `ItoIntegralBrownian.eval_zero_ae hB hBmeas` | Mathlib's `hB.eval_zero_ae_eq_zero` |
| `BlackScholes.AmericanPut.Stopping.brownianAugFiltration`, `brownianFiltration_le_aug` | Removed. The local martingales of the American put are stated for `brownianFiltration`. |

## One Itô integral

The library had the Itô integral twice: for a Brownian motion on its own filtration, and for a
Brownian motion relative to any filtration. The second is the one that stays, and the first is its
instance: with `hB : IsPreBrownianReal B μ` and `hBmeas : ∀ t, Measurable (B t)`, write
`hB.isFilteredPreBrownian hBmeas` where the general statement asks for
`hB : IsFilteredPreBrownian B ℱ μ`. The arguments `hBmeas` are gone, since a filtered Brownian motion
is adapted: `itoIntegralCLM hB T hBmeas φ` is now `itoIntegralCLM (hB.isFilteredPreBrownian hBmeas) T φ`.
All modules named here were in `Probability.Brownian.Ito`. Short names are the same unless a row says
otherwise.

| Earlier API (module) | Current API |
|---|---|
| `FilteredIto.CommonIntegral.itoIntegralCLMT` and every name containing `itoIntegralCLMT` | `itoIntegralCLM` in the same place. |
| `ItoIntegralCLM.*` (`ItoIntegralCLM`) | `FilteredIto.CommonIntegral.*`; `itoIntegralCLM_simpleAssemblyHorizon` and `bandExtend_simpleAssemblyHorizon` end in `simpleAssembly`. |
| `ItoIntegralCLM.restrictToBand`, `restrictToBand_coeFn`, `restrictToBand_bandExtend` | Same names in `FilteredIto.CommonProcessGeneral` (`Filtered.ItoHalfLine`). |
| `ItoIntegralCLM.monoMeasureLp`, `monoMeasureLp_coeFn`, `restrictToBand_simpleAssembly` | Removed. |
| `ItoIntegralL2.itoIntegralL2`, `itoIntegralL2_norm`, `itoIntegralL2_simpleAssembly`, `simpleAssembly_denseRange` | `FilteredIto.CommonIntegral.*` |
| `ItoIntegralProcessGeneral.*` (`ItoIntegralProcessGeneral`, `ItoIntegralProcessIsometry`) | `FilteredIto.CommonProcessGeneral.*`; `itoProcess_isMartingale` is `itoProcess_martingale`, `itoProcessCLM_simpleAssemblyHorizon` is `itoProcessCLM_simpleAssemblyT`, and `itoProcessCLM_apply` is removed. |
| `ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval`, `overlap_truncate_eq_truncate_overlap` | Same names in `ItoIntegralL2`. |
| `ItoIntegralProcessGeneral.setIntegral_Ioc_prod_add`, `clm_band_energy` | Removed. `FilteredIto.CommonProcessGeneral.itoProcessCLM_norm_sq` gives the energy up to a time. |
| `ItoIntegralProcessContinuousModification.*` | `FilteredIto.CommonContinuous.*` |
| `itoIntegralCLM_smulAdapted`, `itoIntegralCLM_smul_of_memLp`, `itoIntegralCLM_restrictAfterCLM`, `itoProcessCLM_eq_zero_of_vanishes_before` and the other lemmas of `ItoIntegralLocality` | Same names in `FilteredIto.CommonLocality`. |
| `ItoIntegralProcessL2Infinite.itoProcessL2Inf`, `itoProcessL2Inf_eq_itoProcessCLM`, `condExp_itoSimple_eq` (`ItoIntegralProcessL2Inf`, `ItoIntegralProcessL2Infinite`) | `FilteredIto.CommonProcessGeneral.*`, the second in `Filtered.ItoHalfLine`. |
| `ItoIntegralProcessL2Infinite.itoProcessL2Inf_isMartingale`, `itoProcessL2Inf_aeStronglyMeasurable`, `itoProcessL2Inf_norm_le`, `itoProcessL2Inf_zero_time` | Same names in `FilteredIto.CommonProcessGeneral`, the last in `Filtered.ItoHalfLine`. |
| `ItoIntegralProcessL2Infinite.itoProcessL2Inf_apply`, `itoProcessL2Inf_simpleAssembly_ae`, `condExp_itoIntegralL2_simple`, `itoProcessCLM_simpleProcessL2Horizon`, `clampSP` and its lemmas | Removed. |
| `ItoLocalMartingaleInfinite.exists_continuous_martingale_modification_infinite`, `exists_continuous_localMartingale_modification_infinite`, `horizonProc`, `gluedProc` | `FilteredIto.CommonProcessGeneral.exists_continuous_martingale_itoProcessL2Inf`; it starts at zero, and it is a local martingale by `Martingale.IsLocalMartingale`. |
| `ItoIntegralProcessLocalMartingaleGeneral.augFiltration hBmeas μ` | `ItoLocalMartingale.nullAugmentation (natFiltration hBmeas) μ` |
| `ItoIntegralProcessLocalMartingaleGeneral.exists_continuous_localMartingale_modification`, `itoLocalMod` and its lemmas | `FilteredIto.CommonProcessGeneral.exists_continuous_martingale_itoProcessCLM`, in `Filtered.ItoHalfLine`: a martingale from zero, equal to the integral at every time. |
| `condExp_sup_nulls` and the other lemmas on null sets of `ItoIntegralProcessLocalMartingaleGeneral` (the module) | Same names in `Martingales.CompletedFiltration`. |
| `FilteredIto.CommonQv.tendsto_weighted_qv_process`, `tendsto_weighted_qv_process_of_ae_continuous` | Same names in the namespace `MathFinLib`, for any filtration. |
| `FilteredIto.CommonQv.common_adapted_increment_sq_sub` | Removed. It is `IsFilteredPreBrownian.measurable_eval_of_le` with `Measurable.sub`, `pow_const` and `sub_const`. |
| `ItoIntegralAgainstMartingale.bandRestrict` and its lemmas | `FilteredIto.CommonLocality.bandRestrict`; `itoIntegralCLM_bandRestrict` asks `a ≤ T` and `b ≤ T`. |
| `FilteredIto.CommonStopping.band`, `coeFn_band`, `band_vanishes`, `restrictAfter_band`, `itoIntegralCLM_band` | `FilteredIto.CommonLocality.bandRestrict`, `coeFn_bandRestrict_sub`, `bandRestrict_eq_zero_of_le`, `restrictAfterCLM_bandRestrict`, `itoIntegralCLM_bandRestrict` |
| `PointwiseBracket.condExp_increment_eq_zero`, `condExp_increment_sq` | `IsFilteredPreBrownian.condExp_increment_eq_zero`, `IsFilteredPreBrownian.condExp_increment_sq` |
| `FilteredIto.CommonPairing.AdaptedAt` and its lemmas, `CommonL2.adaptedAt_of_measurable` | Mathlib's `Measurable[ℱ t]`; for the Brownian motion, `IsFilteredPreBrownian.measurable_eval_of_le`. |
| `AdaptedDrift.stronglyMeasurable_driftPath hBmeas`, `AdaptedDrift.driftPath_isStronglyPredictable hBmeas` | `AdaptedDrift.stronglyAdapted_driftPath`, `AdaptedDrift.driftPath_isStronglyPredictable`, for a rate adapted to any filtration. |

The theorems that took a Brownian motion on its own filtration take any filtration now, with the
same names: the integral against an Itô integral, the bracket and its compensator, Riemann sums,
the characterisation of the stochastic integral, stochastic Fubini, Girsanov's theorem with an
adapted or predictable drift and under Novikov's condition, `pricePath`, `pricePathDrift`,
`gainsDrift` and `discounted_isEMM_of_novikov`. Martingale representation and what rests on it need
the Brownian filtration and keep it. The Heath–Jarrow–Morton model and the identification of the
Wiener integral with the Itô integral are still stated on the Brownian filtration as well.

## One regularity condition for Itô's formula

`IsC12On` asked for a function that is `C¹` in time and `C²` in space with derivatives named by
choice. It is gone. `HasC12On f f_t f_x f_xx s` names the derivatives on a set `s` of times and
states, and every formula of the library takes it.

| Earlier API | Current API |
|---|---|
| `IsC12On f f_t D t` | `HasC12On f f_t f_x f_xx (Set.Icc 0 t ×ˢ D)` |
| `IsC12On.mono`, `isC12On_of_contDiffOn` | `HasC12On.mono`, `HasC12On.of_contDiffOn` |
| `IsC12On.hasC12On`, `HasC12On.isC12On` | Removed. `HasC12On.pd_eq`, `HasC12On.pd2_eq` and `HasC12On.contDiffOn_slice` relate the derivatives to `pd` and `pd2`. |
| `FilteredIto.LocalIto.HasC12On.of_contDiffOn` | `MathFinLib.HasC12On.of_contDiffOn` |
| `FilteredIto.CommonIto.ito_formula_localState_of_isC12On` | `ito_formula_localState_c12`, which takes `HasC12On` on `Icc 0 T ×ˢ D` for an open `D`. |
| `abs_le_N_of_le_exitTime` | `abs_le_of_pos_of_le_exitTime` |
| `Contracts.Merton.equity_dynamics_physical`, `equity_dynamics_constGirsanovMeasure` | `hasItoDifferential_equity_physical`, `hasItoDifferential_equity_constGirsanovMeasure` |
| `isStronglyPredictable_deterministic`, `isStronglyPredictable_time` | `FilteredIto.isStronglyPredictable_of_time`, which takes a `StronglyMeasurable` function of time. |

`HasItoDifferential.integral_comp_eq`, the mean of `f(X_τ)`, asks for a drift in `L¹(dt ⊗ P)` and
noise coefficients in `L²(dt ⊗ P)`. Bounded coefficients are the case
`lintegral_setLIntegral_eNorm_pow_ne_top_of_bound`.

## Optimal stopping on a grid and the contact rule

The value of a Gaussian walk stopped on a grid is `walkStoppingValue` for every step law, and a rule
that stops at contact with the Snell envelope is one definition with a set of allowed dates.

| Earlier API | Current API |
|---|---|
| `brownianGridMarkovAux` | `walkStoppingValue (gaussianStepLaw β σ s)` |
| `brownianGridMarkovAux_eq_walkStoppingValue` | Removed. It holds by definition. |
| `brownianGridMarkovAux_bound`, `brownianGridMarkovAux_continuous` | `abs_walkStoppingValue_le`, `continuous_walkStoppingValue` |
| `brownianGridMarkovAux_add_left`, `brownianGridMarkovAux_scale` | `gaussianStepLaw_add_left`, `walkStoppingValue_gaussianStepLaw_scale` |
| `snellEnvelopeAux_eq_brownianGridMarkovAux` | `snellEnvelopeAux_ae_eq_walkStoppingValue_of_isGaussianMarkov` |
| `rounded_grid_time_eq`, `StoppingRule.toGridIndexRule_time` | Removed; see `stoppingValue_valuedIn_range`. |
| `brownianUsualAmericanPut_eq_raw` | `brownianUsualAmericanPut_eq_raw_of_pos` |
| `brownianExerciseBoundary` | `exerciseThreshold gaussianLimit brownianFiltration brownian` |
| `brownianExerciseBoundary_bounds`, `_at_expiry`, `_antitone`, `_contact_set`, `_upperSemicontinuous` | The `exerciseThreshold` and `threshold_*` lemmas, or the `brownianUsualExerciseBoundary_*` ones. |
| `Contracts.tendsto_crr_price_europeanPut` | `Contracts.Binomial.tendsto_crr_price_europeanPut` |
| `crr_charFun_pow_tendsto`, `crr_charFun_pow_tendsto_gaussian` | `crr_tendsto_gaussian_inDistribution`, or `tendsto_crrStepCharFun_sub_one_div` with `tendsto_convPow_of_tendsto_charFun`. |
| `snellContact` | `snellContactOn P 𝓕 Set.univ Z N` |
| `snellContact_le`, `_stopping`, `_contact`, `_before` | `snellContactOn_le`, `_stopping`, `_spec`, `_before` |
| `snellContact_martingale`, `_expected_payoff`, `_optimal` | `snellContactOn_univ_martingale`, `_expected_payoff`, `_optimal` |
| `snellContactAfter P 𝓕 Z N σ` | `snellContactAfter P 𝓕 Set.univ Z N σ` |
| `snellContactAfter_zero`, `snellContactOn_univ` | Removed. |

## Self-financing strategies in a market, and `bsd1` for every `d₁`

`IsSelfFinancing` is a structure. It extends `IsSelfFinancingPortfolio`, the identity between wealth
and gains, with the measurability that a market asks for. The bank account and the asset can change
places as numéraire (`Market.exchangeNumeraire`, `isSelfFinancing_exchangeNumeraire_iff`).

Every `d₁` and `d₂` of the exotic options is `bsd1` or `bsd2` at its own arguments.

| Earlier API | Current API |
|---|---|
| `SimpleStrategy.isSelfFinancing` | The same name, with the arguments `hac` and `hac'` first; the identity alone is `SimpleStrategy.isSelfFinancingPortfolio`. |
| `europeanCall_hedge_in_price` | `europeanCall_hedge_in_stock`, or `Contract.exists_unique_hedge_in_price` |
| `isFilteredPreBrownian_girsanovDriver` | The same name; it takes `IsFilteredPreBrownian W 𝓕 μ`, for any filtration. |
| module `Models.ModelFree.VarianceSwapFromQV`, `VarianceSwapEquipartition`, `VarianceSwapLimit` | `Models.ModelFree.VarianceSwapEquivalence` |
| `expected_bsLogPrice_sq_increment`, `integrable_bsLogPrice_sq_increment` | `integral_sum_comp_increment_equipartition` |
| module `Models.Binomial.SecondFTAP`, `second_FTAP_single_period` | `second_FTAP_single_period_complete` in `Models.Binomial.ReplicatingUniqueness`; for the measures, `existsUnique_isEMM_horizonSpot` at one period. |
| `margrabeD1 S1 S2 σ T`, `margrabeD2 S1 S2 σ T` | `bsd1 S1 S2 0 σ T`, `bsd2 S1 S2 0 σ T` |
| `stulzY1`, `stulzY2`, `ptD1`, `ptE1`, `hkD1` | `bsd1` |
| `ptD2`, `ptE2`, `hkD2` | `bsd2` |
| `stulzD S1 S2 b1 b2 σ1 σ2 ρ T` | `bsd1 S1 S2 (b1 - b2) (stulzEffVol σ1 σ2 ρ) T` |
| `stulzD_eq_margrabeD1`, `hkD1_eq_bsd1`, `hkD2_eq_bsd2` | Removed. They hold by definition. |
| `tendsto_stulzY1_zero_strike`, `tendsto_stulzY2_zero_strike` | `tendsto_bsd1_zero_strike` |
| `Contracts.ContinuousDownOutCall`, `.pathPV_eq`, `pathPV_barrierOption_eq_continuousDownOutCall` | `barrierOption .down .knockOut true K H (le_refl T)` |
| `market_fx_expected_terminal_eq_fxForward` | The same name without the arguments `h` and `hX`: no law of the spot is assumed. |

## Performance measures on finitely many outcomes

`FiniteReturnModel` carried weights and outcomes that every theorem used apart. The theorems take a
weight vector `w ∈ stdSimplex ℝ ι` and the returns `R : ι → ℝ`.

| Earlier API | Current API |
|---|---|
| `FiniteReturnModel`, with `.weight`, `.outcome`, `.weight_nonneg`, `.weight_sum_one` | `w ∈ stdSimplex ℝ ι` and `R : ι → ℝ` |
| `finiteExpectedReturn`, `omegaUpside`, `omegaDownside`, `omegaRatio` and their theorems | The same names, applied to `w` and `R`. |

## Lemmas that Mathlib or BrownianMotion already has

These names repeated something upstream. They are gone, and the library uses the upstream name.

| Earlier API | Current API |
|---|---|
| `dotProduct_mulVec_symm_comm` in `ConvexQPKKT` | `Matrix.IsSymm.dotProduct_mulVec_comm`. |
| `hasLaw_sub_const` | `ProbabilityTheory.gaussianReal_sub_const`. |
| `MixingJensen.runningIntegral_nonneg` | `intervalIntegral.integral_nonneg_of_forall`. |
| `discount_pos` in `ExponentialDiscount` | `Real.exp_pos`. |
| `exists_natCast_eq_of_le` | `ENat.le_natCast_iff`. |
| `integrable_sq_gaussianReal_zero` | `ProbabilityTheory.memLp_id_gaussianReal 2` with `MeasureTheory.MemLp.integrable_sq`. |
| `OnePeriodVector.logistic` and `logistic_pos`, `logistic_lt_one`, `continuous_logistic` | `Real.sigmoid` and `Real.sigmoid_pos`, `Real.sigmoid_lt_one`, `continuous_sigmoid`. |
| `neg_one_le_logistic_mul`, `max_le_two_mul_logistic_mul_add_one` | `neg_one_le_sigmoid_mul`, `max_le_two_mul_sigmoid_mul_add_one`, for `Real.sigmoid`. |
| `memLp_mul_of_bdd` | `mulBddCLM`, now Mathlib's Hölder pairing `ContinuousLinearMap.holderL` at a bounded function. |
| `FiniteMarkov.IsIrreducible`, `FiniteMarkov.IsPrimitive` | `Matrix.IsIrreducible` and `Matrix.IsPrimitive`. `FiniteMarkov.exists_pow_pos` gives `0 < (P ^ n) i j` for some `n ≥ 1`. |
| `FiniteMarkov.IsPrimitive.isIrreducible` | `Matrix.IsPrimitive.isIrreducible`. |
| `ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownian_natFiltration` | `ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownian`. |
| `IsStronglyPredictable.stronglyAdapted` in `FilteredIto` | `MeasureTheory.IsStronglyPredictable.stronglyAdapted`. |
| `MeasureTheory.Martingale.congr_ae` | `MeasureTheory.Martingale.congr`. |
| `continuous_stoppedProcess` | `Continuous.stoppedProcess`, path by path. |
| `predictableRect`, `isPiSystem_predictableRect` | `MeasureTheory.Filtration.predictableRectangles` and `isSetSemiring_predictableRectangles`. |
| `generateFrom_predictableRect` | `generateFrom_predictableRectangles`, for the same σ-algebra. |
| `natTimeSubfiltration`, `shiftedFiltration` | `MeasureTheory.Filtration.indexComap` along the cast `ℕ → ℝ` and along `t ↦ n + t`. |
| `integral_mul_sub_eq_zero` | `LevyQuadraticSums.integral_mul_increment_eq_zero` |
| `FilteredIto.CommonLift.liftOfMeasure` | `FilteredIto.CommonLift.lpLiftOfMeasureLI` |
| `integrable_shortfall` | Removed; it served one proof. |

## Corpus entries that were removed

| Entry | Now |
|---|---|
| `mf-gaussian-var-translation-law`, `mf-gaussian-var-pos-homog-law`, `mf-gaussian-es-translation-law`, `mf-gaussian-es-pos-homog-law` | `mf-gaussian-var-affine`, `mf-gaussian-cvar-affine`: one affine rule for each risk measure. |
| `mf-poisson-merged-arrivals` | `pp-thm-3.3.9` |
| `sde-picard-existence-uniqueness`, `sc-sde-existence-any-horizon`, `sc-sde-strong-solution-any-horizon`, `mf-sde-picard-pathwise` | `sc-thm-8.2.5`, which is now existence and uniqueness; for several coordinates, `sc-sde-lipschitz-filtered-exists-unique`. |
| `sc-feynman-kac-brownian-family` | `sc-discounted-pricing-equation-martingale`, for an Itô process, and `sc-feynman-kac-sde-solution`, for the solution of an equation. |
| `mf-black-scholes-pricing-measure-unique-bounded`, `mf-black-scholes-pricing-measure-unique-l2` | `mf-black-scholes-pricing-measure-unique`, with no condition on the density. |
| `mf-bachelier-pricing-measure-unique-l2` | `mf-bachelier-pricing-measure-unique`, with no condition on the density. |
| `mf-bs-path-solves-sde` | `mf-bs-path-strong-solution`, which is existence and uniqueness. |
| `mf-bs-self-financing-hedge`, `mf-bs-settled-call-self-financing` | `mf-bs-delta-hedge-self-financing-strategy`, now up to and including the expiry. |
| `sc-ito-formula-gbm` | `mf-bs-path-strong-solution`, the equation of the stock; `sc-ito-formula-localized` for the `L²` stochastic term. |
| `sc-discounted-gbm-ito` | `mf-bs-discounted-stock-ito`; `sc-ito-formula-localized` for the `L²` stochastic term. |
| `mf-ito-drift-expectation-discrete-route` | `mf-ito-drift-expectation-constructed` |
| `sc-ito-family-localised` | `sc-ito-formula-random-start-family-exit`, with a constant start |
| `sc-ito-formula-unrestricted-local` | `sc-ito-formula-unrestricted-islocalmartingale` |
| `sc-ito-formula-ito-process`, `sc-ito-formula-td-process` | `sc-ito-formula-localized`, at every time up to the horizon, and `sc-ito-formula-unrestricted-islocalmartingale` for the local martingale. That the `L²` term is a martingale is `FilteredIto.CommonProcessGeneral.itoProcessCLM_eq_condExpL2`, not an entry. |
| `sc-ito-formula-adapted-c2-every-time`, `sc-ito-formula-adapted-time-dependent`, `sc-ito-formula-adapted-unbounded-coefficients` | `sc-ito-formula-scalar-c12`, on a filtration with the null sets at time zero, and `sc-ito-formula-adapted` for the `L²` term. On a complete filtration `sc-ito-integral-predictable-ae-continuous` gives the sums of `f_x(·, X)` against `∫ σ dB` over the dyadic grids; the grids with `n` equal steps are no longer stated. |
| `sc-ito-formula-adapted-process` | `sc-ito-formula-scalar-c12`. For `X = B` the local martingale is `sc-ito-formula-unrestricted-islocalmartingale`; for a general `X` it is no longer an entry (`HasItoDifferential.exists_isLocalMartingale` applied to `HasItoDifferential.comp_time`). |
| `sc-ito-integral-unbounded-local-martingale` | `sc-local-ito-integral-operator`. Its predictable version with continuous paths needs a complete filtration; the localizing sequence of exit times is no longer stated. |
| `mf-survival-at-zero`, `mf-survival-pos` | `mf-hazard-survival-const`, `mf-cox-default-time-random-intensity` |
| `mf-survival-ccdf-zero` | Removed: a lemma of the library, `MathFinLib.SurvivalModel.survivalFunction_zero`. |
| `mf-state-price-pricing-linear`, `mf-state-price-risk-neutral` | `mf-market-state-prices`, `mf-ftap-multi-state-measure-form` |
| `mf-chooser-decompose` | Removed: a lemma of the library, `MathFinLib.chooser_via_pcp`. |
| `mf-quanto-correction-factor` | `mf-quanto-forward-grounded` |
| `mf-merton-call-series` | `mf-merton-call-formula` |
| `mf-jump-diffusion-terminal-law` | Removed: a lemma of the library, `MathFinLib.JumpDiffusionProcess.hasLaw`. |
| `mf-lognormal-cov-differential` | `mf-black-scholes-price-law` |
| `mf-gaussianPDF-symmetry` | Removed: a helper of the library, `MathFinLib.gaussianPDFReal_zero_one_neg`. |
| `cv-poisson-def` | `pp-poisson-process-from-waiting-times`, `pp-thm-3.3.5` |
| `sc-ito-chain-rule` | Removed: a theorem of the library, `MathFinLib.ItoIntegralAgainstMartingale.itoIntegralAgainst_eq_itoIntegral`. |
| `mf-gaussian-var-translation`, `mf-gaussian-var-pos-homog` | `mf-gaussian-var-affine` |
| `mf-gaussian-cvar-translation`, `mf-gaussian-cvar-pos-homog` | `mf-gaussian-cvar-affine` |
| `mf-gaussian-cvar-monotone` | `qrm-es-coherent` |
| `mf-bootstrap-solve-first` and `bootstrap_solve_first` | `mf-bootstrap-solve`, with no earlier dates; `bootstrap_solve`. |
| `mf-bond-single-value` and `bondPortfolio_single_bond_value` | Removed: the definition `bondPortfolioValue` on one bond. |
| `mf-storage-forward-kink-invariant` | `mf-storage-forward-convenience-yield` at zero rates; the lemma `storageForward_at_availability` stays in the library. |
| `mf-insurance-premium-principles` | Removed: lemmas of the library, `MathFinLib.expectedValuePremium_ge_mean`, `variancePremium_ge_mean`, `stdDevPremium_ge_mean`. |

## Corpus entries that proved less than their name

The entries that keep their id now prove the named result. These library lemmas went with them.

| Earlier API | Current API |
|---|---|
| `gaussianVaR_translation`, `gaussianCVaR_translation`, `gaussianVaR_positiveHomogeneity`, `gaussianCVaR_positiveHomogeneity` | `valueAtRisk_affine_of_hasGaussianLaw`, `expectedShortfall_affine_of_hasGaussianLaw` |
| `gaussianVaR_monotone_mean`, `gaussianCVaR_monotone_mean` | `valueAtRisk_mono`, `expectedShortfall_mono` |
| `survival_at_zero` | `constantRateFactor_self` |
| `quanto_correction_factor` | Removed: the ratio follows from the definition of `quantoForward`. |
| `lognormalTerminalPDF_change_of_variables` | `map_mul_exp_withDensity`, for the law of the price. |
| `premium_ge_mean` | `expectedValuePremium_ge_mean`, `variancePremium_ge_mean`, `stdDevPremium_ge_mean` |
| `trackingErrorSq_self`, `trackingErrorSq_ge_diff_sq` | `variance_sub_eq_zero_iff`, `trackingVariance_mem_bounds` |
| `sraffaOwnRate_eq_of_no_arbitrage` | `sraffaOwnRate_eq_of_price_forward_eq_zero`, in a market. |
| `bondForwardPrice_from_no_arbitrage` | `price_bond_forward_eq_zero_iff`, in a market; `statePricePricing_bondForward_eq_zero_iff` with `bondForwardDeliveryPrice_eq_formula` for finitely many states. |

## Contracts up to static equivalence

The put–call, box spread and cap–floor parities are stated once, as identities between classes in
`Contract.Static`. `Contract.Static.mk_eq_mk.1` turns a class identity back into the `≈` statement.
The present value of a class is the linear map `Contract.Static.pvₗ`.

| Earlier API | Current API |
|---|---|
| `europeanCall_equiv_put_add_forward` | `mk_europeanCall`, through `Contract.Static.mk_eq_mk.1`. |
| `boxSpread_equiv` | `mk_boxSpread`, through `Contract.Static.mk_eq_mk.1` after `Contract.Static.mk_scale`. |
| `cap_sub_floor_equiv` | `mk_cap_sub_floor`, through `Contract.Static.mk_eq_mk.1` after `Contract.Static.mk_both`, `Contract.Static.mk_scale`, `neg_one_smul` and `← sub_eq_add_neg`. |
| `Contract.Static.pv` | `Contract.Static.pvₗ` |
| `Contract.Static.pv_injective` | `Contract.Static.pvₗ_injective` |
| `Contract.Static.pv_zero`, `pv_add`, `pv_smul`, `pv_neg`, `pv_sub` | `map_zero`, `map_add`, `map_smul`, `map_neg`, `map_sub` for `pvₗ`. |

## The unit numéraire

A market with unit numéraire is the money market at the rate zero. Results that took
`hN : ∀ t ω, M.numeraire t ω = 1` take `hN : M.IsMoneyMarket 0`. From the earlier hypothesis it is
`⟨fun t ω ↦ by simp [hN]⟩`, and `hN.numeraire_eq` gives the numéraire back as `Real.exp (0 * t)`.

| Earlier API | Current API |
|---|---|
| `Market.IsMoneyMarket.of_numeraire_eq_one` | Removed. State the hypothesis as `M.IsMoneyMarket 0`. |
| `Market.price_europeanCall_of_numeraire_eq_one`, `Market.price_europeanPut_of_numeraire_eq_one` | `Market.price_europeanCall_of_numeraire_exp` and `Market.price_europeanPut_of_numeraire_exp` at `r = 0`; `simpa using` removes the discount factor. |
| `Market.IsPricingMeasure.integral_asset_pos` | `Market.IsPricingMeasure.integral_asset_pos_of_numeraire_exp` |

## Poisson processes and Poisson random measures

The structure `PoissonRandomMeasure P ν` has two fields: the family `N` of measures and a proof of
`IsPoissonRandomMeasure N (referenceIntensity ν) P`. The earlier fields are theorems with the same
names and statements, so only code which builds the structure changes.

| Earlier API | Current API |
|---|---|
| The constructor of `PoissonRandomMeasure` with `measurable_eval`, `poisson_law` and `indep_of_disjoint_region` | `⟨N, IsPoissonRandomMeasure.of_sigmaFinite hm hlaw hind⟩` with the same three proofs. `IsPoissonRandomMeasure.of_iIndepFun_count` takes the independence of the counts of finitely many disjoint sets instead. |
| `PoissonRandomMeasure.stochInt_compensatedProcess_ae_eq`, whose right side was `∫ z in Ioc 0 t ×ˢ A, H (z.1.toNNReal, ω) ∂N.N ω - (ν A).toReal * ∫ s in Ioc 0 t, H (s, ω) ∂timeMeasure` | The right side is `compensatedMarkIntegral N.N ν` of the field `H` on `A`. `PoissonRandomMeasure.compensatedMarkIntegral_indicator_fst hA H t ω` rewrites it to the earlier form. |
| `IsArrivalCount.exists_measurable_ae_eq` | `IsArrivalCount.ae_eq_arrivalCount` with `measurable_arrivalCount`: one measurable function of the waiting times for all times at once. |
| `PoissonSuperposition.map_add_count_eq_poissonMeasure`, `PoissonThinning.thinned_streams_of_arrival_times` | Same names. The laws of the waiting times are `HasLaw (ξ i) (expMeasure r) μ`, and their measurability is not a hypothesis. `PoissonSuperposition.exists_isPoissonProcess_add_count` and `PoissonThinning.exists_thinned_streams_of_arrival_times` give the processes. |
| `IsPoissonProcess.indep_increment`, `interarrival_iid`, `isArrivalCount` and the other theorems on one Poisson process | Same names, without the argument `[IsProbabilityMeasure μ]`: it is `IsPoissonProcess.isProbabilityMeasure`. |

## Uniqueness of the pricing measure

The uniqueness of the pricing measure at maturity is proved without a condition on its density, so
the versions for a square-integrable density are gone.

| Earlier API | Current API |
|---|---|
| `Bachelier.trim_eq_of_isPricingMeasure_withDensity` | `Bachelier.trim_eq_of_isPricingMeasure` |
| `Bachelier.price_europeanCall_of_isPricingMeasure_withDensity` | `Bachelier.price_europeanCall_of_isPricingMeasure` |
| `BlackScholes.trim_eq_of_isPricingMeasure_withDensity` | `BlackScholes.trim_eq_of_isPricingMeasure` |
| `BlackScholes.price_europeanCall_eq_bsCallPrice_of_isPricingMeasure_withDensity` | `BlackScholes.price_europeanCall_eq_bsCallPrice_of_isPricingMeasure` |
| `BlackScholes.price_europeanCall_of_isPricingMeasure_withDensity` | `BlackScholes.price_europeanCall_of_isPricingMeasure`, with the price written `bsCallFormula`. |
| Module `Models.BlackScholes.PricingMeasureUnique` | `Models.BlackScholes.GirsanovDriver` for the driver of the Girsanov measure, and `Probability.Brownian.Girsanov.ConstantDensity` for the Wald density. |
| `BlackScholes.trim_eq_of_isPricingMeasure`, `existsUnique_pricingLaw`, `existsUnique_localPricingLaw`, `price_eq_of_isPricingMeasure` with `0 < S_0`, `0 < σ` | Same names with `S_0 ≠ 0`, `σ ≠ 0`. |
| `ZTconst`, `ae_ZTconst_eq_wald` | `ZTpred` at the constant, and `ZTpred_const_ae_eq`. |
| `market_asset_eq_girsanovDriver` | `Contracts.BlackScholes.pathAssets_eq_girsanovDriver` |
| `itoIntegralCLM_processToLpPredictable_const_ae`, `ae_integral_sq_processToLpPredictable_const` | `itoIntegralCLM_const`; the energy of a constant is `setIntegral_const`. |

## Implied volatility at large strikes

| Earlier API | Current API |
|---|---|
| Module `Models.ModelFree.LargeStrike.PiterbargConjecture` | `Models.ModelFree.LargeStrike.PiterbargFormula` |
| Module `Probability.Laws.ExpMoment.TriplingScale` | `Models.ModelFree.LargeStrike.TriplingScale` |
| `exists_not_piterbargFormula`, a conjunction under `∃` | Same name, `Nonempty PiterbargCounterexample`: the conjuncts are the fields of the structure. |
| The field `initial_pos` of `Market.IsStockPriceModel` | A theorem with the same name; the constructor does not take it. |
| `rademacher` and its lemmas in `Probability.Dependence.CorrelationFallacies` | Same names in `Probability.Laws.Rademacher`. |
| `eventually_le_one_add_mul_of_le_add`, `eventually_le_exp_of_eventually_le_mul_exp`, `frequently_exp_le_of_frequently_mul_exp_le` in `Probability.Laws.ExpMoment.SpreadAtoms` | Same names in `Probability.Laws.ExpMoment.Indices`. |
| `isProbabilityMeasure_cond_Ioc` | Mathlib's `cond_isProbabilityMeasure_of_finite` |
| `tendsto_atTop_of_natCast_add_one_le` | Mathlib's `tendsto_atTop_mono` |

## Geometric Brownian motion

| Earlier API | Current API |
|---|---|
| Module `Probability.Brownian.Ito.ItoLemma2D` | `Probability.Brownian.GeometricBrownianMotion`: `gbmValue` and its first derivatives. |
| `gbm_solves_sde` | `isScalarSDESolution_geometric`, which says that the process solves the equation; `BlackScholes.pathAssets_strong_solution` for the stock. |
| `hasDerivAt_gbmValue_space_space` | `(hasDerivAt_gbmValue_space S₀ μ σ t x).const_mul σ` |
| `itoDrift2D` | Removed. Itô's formula for processes is `HasItoDifferential.comp_time_of_isOpen`. |
| `itoDrift2D_log`, `bsLogReturn_mean_eq_itoDrift` | `BlackScholes.hasItoDifferential_log_pathAssets` and `bsLogReturn_mean`. |

## Gyöngy's theorem and Dupire's formula

The process is given by its Itô differential on any filtration, for a finite family of Brownian
motions: `GyongyMimicry.IsBoundedCoeffItoProcess hB T X β δ` says `dX = β dt + ∑ⱼ δⱼ dBʲ` on `[0, T]`
with bounded path-continuous coefficients, an integrable `X_0`, and Brownian motions with continuous
paths, which the earlier statements did not ask. It replaces the hypotheses
`hD : IsAdaptedItoDrift …`, `hXrel` and their companions in `marginal_flow_*`, `gyongy_mimicry_*`
and the `dupire_*` theorems, and the squared diffusion is `∑ⱼ δⱼ²`.

| Earlier API | Current API |
|---|---|
| `GyongyMimicry.gyongy_mimicry_gated` | `GyongyMimicry.gyongy_mimicry_of_flowUnique`. It concludes that the two laws are equal, and it takes the forward equation of `Y` as `IsWeakForwardFlow` of its laws; `isWeakForwardFlow_map` gives that from the means. |
| `GyongyMimicry.gyongy_mimicry_const` | Same name, with the same changes. |
| `GyongyMimicry.measurable_comp_comap`, `measurable_f2_comp`, `integrable_of_bounded` | Mathlib's `Measurable.comp`, `Continuous.measurable` and `Integrable.of_bound`. |
| `GyongyMimicry.BoundedCoeffData`, `constructedCoeffData`, `stronglyMeasurable_X_hXrel` | `GyongyMimicry.IsBoundedCoeffItoProcess` |
| `GyongyMimicry.constructedGenIntegrandExp`, `constructedGenIntegrandExp_coe` | `∫ ω, GyongyMimicry.generatorIntegrand X β δ f' f'' u ω ∂μ` |
| `GyongyMimicry.continuous_marginal_integrand` | `GyongyMimicry.IsBoundedCoeffItoProcess.continuous_integral_generatorIntegrand` |
| `GyongyMimicry.hitoid_constructed_terminal`, `hitoid_constructed_band` | `GyongyMimicry.IsBoundedCoeffItoProcess.integral_comp_eq`, `integral_comp_eq_intervalIntegral` |
| `GyongyMimicry.marginal_flow_weak_equation_constructed` | `GyongyMimicry.marginal_flow_weak_equation`, without the third derivative |
| `GyongyMimicry.marginal_flow_weak_equation_fn_constructed` | `GyongyMimicry.marginal_flow_weak_equation_fn`, without the third derivative |

## The Esscher transform

The Esscher transform of a jump-diffusion log-return law holds at every `θ` with `∫ e^{θx} dν < ∞`,
also where the moment-generating function is infinite on one side of `θ`.

| Earlier API | Current API |
|---|---|
| `hθ : θ ∈ interior (integrableExpSet id ν)` in `jumpDiffusionIncrementLaw_tilted`, `integral_call_tilted_eq_jumpDiffusionCallPrice`, `integral_call_tilted_eq_merton`, `exists_call_esscher_ne_merton`, and in `JumpDiffusion.isPricingMeasure_esscher`, `esscher_call_price_bounds`, `price_europeanCall_esscher`, `exists_isPricingMeasure_price_call_ne`, `not_subsingleton_isPricingMeasure` | `hθ : Integrable (fun x ↦ rexp (θ * x)) ν`. The earlier hypothesis gives it: `interior_subset (s := integrableExpSet id ν) hθ`. |
| `eventually_integrable_exp_add_mul`, `zero_mem_interior_integrableExpSet_tilted` | Removed. They were steps of the earlier proof. |
| `JumpDiffusionDrivers.market`, its own definition for any measure `ν` | The market `JumpDiffusionProcess.market` of the log-return built from the drivers, for a probability measure `ν`. The prices are the same. |
| `map_withDensity_comp` in `Models.BlackScholes.GaussianGirsanov` | Same name and statement in `Probability.Laws.Esscher`. |

## Coin flips and gamma densities

| Earlier API | Current API |
|---|---|
| `pairFlipMeasure_flips_preimage_pos` | Removed. `map_flips_absolutelyContinuous` gives the equivalence it was a step of, for every law of the single moves. |
| `continuousOn_gammaPDFReal`, `intervalIntegrable_gammaPDFReal` with `1 ≤ a` | `integrable_gammaPDFReal`, for `0 < a` and on the whole line. |

## Modules of the filtered Itô integral

The modules `MathFinLib.Probability.Brownian.Ito.Filtered.Common…` are named after what they contain.
Only the module names change; the declarations keep theirs.

| Earlier module | Current module |
|---|---|
| `CommonClock` | `ClockKernel` |
| `CommonContinuous` | `ContinuousModification` |
| `CommonCovariation` | `IntegralCovariation` |
| `CommonCovariationL2` | `IntegralCovariationL2` |
| `CommonHorizon` | `HorizonConsistency` |
| `CommonIntegral` | `ItoIntegral` |
| `CommonItoFormula` | `ItoFormulaTest` |
| `CommonItoLocal` | `ItoFormulaUnbounded` |
| `CommonItoTime` | `ItoFormulaStopped` |
| `CommonL2` | `SimpleIntegralL2` |
| `CommonLift` | `FiltrationChange` |
| `CommonLocality` | `AdaptedMultiplier` |
| `CommonMixed` | `CrossIsometry` |
| `CommonMixedQv` | `CrossVariation` |
| `CommonOptional` | `OptionalTime` |
| `CommonPathCLM` | `PathCLM` |
| `CommonPredictable` | `PredictableKernel` |
| `CommonPredictableProcess` | `PredictableVersion` |
| `CommonProcess` | `SimpleProcess` |
| `CommonProcessGeneral` | `ItoIntegralProcess` |
| `CommonProcessIsometry` | `ProcessIsometry` |
| `CommonProcessLocalMartingale` | `SimpleProcessLocalMartingale` |
| `CommonProcessMartingale` | `SimpleProcessMartingale` |
| `CommonRiemann` | `RiemannSums` |
| `CommonStopping` | `StoppedIntegral` |

## Semimartingale equations and the normal distribution function

| Earlier API | Current API |
|---|---|
| `IsSemimartingaleEquationSolution`, which allowed any drivers | It has the fields `integrator` and `exists_integral`: the drivers are integrators and have an integral. `ae_eq`, `isIntegrator_iff`, `tendstoUcp` and `tendstoEmery` no longer take the first as a hypothesis. `isSemimartingaleEquationSolution_unit_iff` takes both. |
| `Phi x` as `(gaussianReal 0 1 (Set.Iic x)).toReal` | `Phi x` is `cdf (gaussianReal 0 1) x`. The earlier form is `Phi_def`, no longer by `rfl`. |

## The Ornstein–Uhlenbeck kernel and other lemmas

| Earlier API | Current API |
|---|---|
| `vasicekKernel`, `vasicekKernelLp`, `vasicekKernelSqAntideriv` and the lemmas named after them, in `Models.Rates.VasicekSDEGaussian` | `ouKernel`, `ouKernelLp`, `ouKernelSqAntideriv` and the lemmas named after them, in `Probability.Brownian.Wiener.OUKernel`. `ouKernelLp_integral_sq` and `norm_ouKernelLp_sq`, about the variance of the short rate, stay in `VasicekSDEGaussian`. |
| `gaussianPDFReal_le_inv_sqrt` in `Models.Jumps.JumpDiffusionDensity` | The same name in `Probability.Gaussian.StandardNormal`. |
| `exists_isLocalMartingale_localItoMod_ae_eq`, with almost surely continuous paths | The same name; every path is continuous. |
| `second_FTAP_single_period_complete` | The same name; uniqueness of the fair probability and replication are two statements. |

## Separation of cones, and Fatou's lemma

| Earlier API | Current API |
|---|---|
| `KrepsYan.separate_claim`, `KrepsYan.separate_event` | `KrepsYan.separate_of_isLowerSet`, for any cone that is a lower set. |
| `KrepsYan.pairing_nonpos` | `KrepsYan.pairing_nonpos_of_mem_weakStarClosure` |
| `KrepsYan.exists_positive_of_locally_positive` | `MeasureTheory.exists_ae_pos_iff_of_isLowerSet`, `exists_ae_pos_of_forall_exists_setIntegral_pos` |
| `MeasureTheory.integrable_of_tendsto_of_zero_mean` | `MeasureTheory.integrable_and_integral_le_of_tendsto`, with an integrable lower bound. |
| `hasLaw_gaussianReal_of_hasGaussianLaw` | `ProbabilityTheory.HasGaussianLaw.map_eq_gaussianReal` |

## Modules that are gone

These modules are not in the library any more, and neither are their auxiliary lemmas. The second
column says where their results are now. The names are relative to `MathFinLib`.

| Modules of v3.1.0 | Now |
|---|---|
| `Models.BlackScholes.American.Stopping.Brownian.CompletedSpace` | `Probability.Martingales.CompletedFiltration` |
| `…Stopping.Verification.FirstContact`, `…Stopping.Verification.RectangleExit` | `exitCap` and `exitRule`; see *One exit time* |
| `Models.StochVol.Heston.CIRApproximation`, `CIRNegativePart`, `CIRNonneg`, `CIRRegularity`, `CIRRegularized`, `CIRStrong`, `CIRYamada`, `SDEStability`, `YamadaCalculus`, `YamadaSmoothing` | `Probability.Brownian.SDE.SquareRootDiffusion` and `Probability.Brownian.SDE.HolderSolution` |
| `Models.StochVol.Heston.CommonHestonState`, `CommonHestonIto`, `CommonFeynmanKac` | `Models.StochVol.Heston.State` and `Models.StochVol.Heston.PricingEquation` |
| `Models.StochVol.Heston.CommonAffineCalc`, `CommonAffineTest` | `Models.StochVol.Heston.LaplaceGenerator` and `Probability.Brownian.SDE.ExponentialAffine` |
| `Probability.Brownian.Ito.Filtered.LipschitzSDE`, `SDEGlobal`; `Probability.Brownian.SDE.SDEPathwise`, `SDEUniqueness` | `Probability.Brownian.SDE.LipschitzSolution` and `Probability.Brownian.SDE.LipschitzEstimate` |
| `Probability.Brownian.SDE.VolterraPicard` | `Probability.Brownian.SDE.PicardIteration` |
| `Probability.Brownian.SDE.FeynmanKacFamily`, `FeynmanKacSDE` | `Probability.Brownian.SDE.FeynmanKac` and `Probability.Brownian.SDE.ScalarFeynmanKac` |
| `Probability.Brownian.Reflected.ReflectedPicard`, `ReflectedSDEBounds` | `Probability.Brownian.Reflected.ReflectedLipschitzSDE` |
| `Probability.Brownian.Ito.ItoDriftBlock`, `ItoDriftExpectation`, `ItoDriftGapDecay`, `ItoDriftIncrementEnergy`, `ItoDriftMomentBounds`, `ItoDriftQuadraticCorrections`, `ItoDriftTaylorRemainder`, `ItoDriftWeightedIsometry` | `Probability.Brownian.SDE.ItoExpectation` |
| `Probability.Brownian.Ito.ItoFormulaAdaptedDriftConstructed`, `ItoFormulaAdaptedTD`, `ItoFormulaAdaptedUnbounded`, `ItoFormulaTwoFactorCutoff`, `ItoFormulaTwoFactorLocal`, `ItoFormulaTwoFactorTaylor`; `Probability.Brownian.Ito.Filtered.ContAdaptedDensity`, `DriftContinuous`, `ItoFormulaL2`, `ItoFormulaTime` | `Probability.Brownian.Ito.Filtered.PredictableItoFormula`, `LocalItoFormulaScalar` and `ItoDifferential` |
| `Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleInfinite`, `ItoProcessLocalMartingale` | `Probability.Brownian.Ito.Filtered.ItoHalfLine` and `HasItoDifferential.isLocalMartingale_iff` |

# Changes after v4.0.0

The left column is the name in v4.0.0.

## One namespace for the filtered Itô calculus

The namespaces `FilteredIto.CommonClock`, `CommonContinuous`, `CommonCovariation`, `CommonHorizon`,
`CommonIntegral`, `CommonIto`, `CommonL2`, `CommonLift`, `CommonLocality`, `CommonNoise`,
`CommonOptional`, `CommonPathCLM`, `CommonPredictable`, `CommonProcess`, `CommonProcessGeneral`,
`CommonRiemann` and `CommonStopping` kept the names of files that are gone. Their declarations are
now in `MathFinLib.FilteredIto`, under the same names. The rows below and above that name one of these
namespaces are read with this change.

| v4.0.0 | Now |
|---|---|
| `MathFinLib.FilteredIto.CommonNoise.IsBrownianFamily` | `MathFinLib.FilteredIto.IsBrownianFamily` |
| `MathFinLib.FilteredIto.CommonIto.ito_formula_all` | `MathFinLib.FilteredIto.ito_formula_all` |
| `open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto` | `open MathFinLib.FilteredIto` |
| every other `MathFinLib.FilteredIto.Common….x` | `MathFinLib.FilteredIto.x` |

## One survival curve, and other copies

| v4.0.0 | Now |
|---|---|
| `hazardSurvival`, `survivalFromForce` | `survivalFromIntensity`: `exp(−∫₀ᵗ h)` for a hazard rate and for a force of mortality. |
| `hazardSurvival_zero`, `hazardSurvival_pos`, `hazardSurvival_const_exp`, `hazardSurvival_const_eq_survivalProbability`, `hazardSurvival_antitone`, `hazardSurvival_piecewise_const`, `hazardSurvival_segment_mul`, `hazardSurvival_twoSegments`, `hazardSurvival_lossHazard_split`, `hazardSurvival_const_lossHazard`, `hasDerivAt_hazardSurvival`, `survivalFunction_eq_hazardSurvival` | The same names with `survivalFromIntensity`. |
| `survivalFunction_eq_survivalFromForce` | `survivalFunction_eq_survivalFromIntensity_forceOfMortality` |
| `force_eq_neg_log_deriv_survival`, `hazard_eq_neg_log_deriv_survival` | `hasDerivAt_neg_log_survivalFromIntensity` |
| `bull_call_spread_payoff_le` | `antitone_call_payoff` |
| `am_gm_two`, `geom_mean_le_arith_mean_n` | Mathlib's `Real.geom_mean_le_arith_mean_weighted` |
| `asian_payoff_geom_le_arith_two` | `asian_payoff_geom_le_arith_n` |
| `couponBondPrice_strictAnti` | `strictAnti_bondPortfolioValue`, for any positive payments. |
| `bootstrap_solve_second` | `existsUnique_discount_of_couponBonds`, for bonds at `n` dates. |
| module `Models.Rates.Vasicek` (`vasicekDeterministic` and its lemmas) | `Models.Rates.VasicekSDE` (`vasicekSDEMean`), the mean of the short rate itself. |
| `integral_exp_mul_gammaMeasure` | `mgf_id_gammaMeasure` |
| `integral_compoundPoisson_mgf_gammaMeasure` | `integral_exp_mul_compoundPoissonMeasure_gammaMeasure` |
| `exists_profitable_swap_iff`, `exists_profitable_reverse_swap_iff` | `exists_profitable_swapOut_iff`, for either direction. |
| `sortinoRatio_scale_invariant`, `sortinoRatio_translation`, `informationRatio_scale_invariant` | `performanceRatios_leverage` |
| `almgrenChrissPath_mem_executionPaths`, `isMinOn_almgrenChrissPath` | `executionPath_mem_executionPaths`, `isMinOn_executionPath`, for every `c ≥ 0`; with `c = 0` the path is the straight line. |

## Equations, stopping and the American put

| v4.0.0 | Now |
|---|---|
| `brownianUsualMarketExerciseBoundary` and the results on it (`_hypertranscendental`, `_strictConvexOn_afterDeadline`, `_gaps_not_completelyMonotoneFrom`) | `brownianUsualExerciseBoundary`: `brownianUsualExerciseBoundary_hypertranscendental`, `physical_strict_recovery`, `realBoundaryGaps_not_completelyMonotoneFrom_lowRate`. `brownianUsualAmericanPut_market` says that the price in the market is the stopping value behind it. |
| `fun x t ↦ canonicalPrice k h x t.toNNReal` | `canonicalSurface k h` |
| `snellContactOn_univ_martingale`, `snellContactOn_univ_expected_payoff`, `snellContactOn_univ_optimal` | `snellContactOn_martingale`, `snellContactOn_expected_payoff`, `snellContactOn_optimal`, for every set of exercise dates. |
| `isStoppingTime_hittingAfter_of_open` in `Probability.Brownian.BrownianMartingale` | The same name in `Probability.Martingales.ContinuousExit`, for right-continuous paths, any index with a countable dense set and any start of the search. The start is an explicit argument. |
| module `Probability.Brownian.BrownianQuadraticVariation` (`qv_equals_t`, convergence of the mean) | `QuadraticVariationL2.tendsto_qv` and `tendstoInMeasure_qv`. The structure `BrownianQuadraticVariation` is gone: `bsLogPrice` and the results on it take Mathlib's `IsPreBrownianReal` and a time in `ℝ≥0`, and `varianceSwap_log_eq_QV_limit_value` states the log contract on the same price. |
| `integral_max_sub_max_eq` in `Probability.Martingales.LocalTime.ItoTanaka` | The same name in `Probability.Laws.CallTransform`. |
| `changeOfMeasure_setIntegral_eq` | `changeOfMeasure_setIntegral_eq_of_ae_martingale`, or `martingale_min_withDensity_of_ae_martingale` for the martingale itself. |
| `SABR.exists_absorbed_of_version`, `SABR.stateOfFwd`, `SABR.fwdOfState`, `SABR.singularDrift` | The same names in `PowerDiffusion`, for the CEV process too. |
| `ItoFormula` results on `HasC12On` for one real state | The same results with `HasC12OnReal`; `ito_formula_localState_scalar` is stated on an open set `D`. |
| `IsTangentFlow.hasFDerivAt_integral_comp`, `IsTangentFlow.hasDerivAt_integral_comp` with `Differentiable ℝ g` | `g` is Lipschitz and differentiable almost surely at the end point, given after the start. |
| `abs_integral_sub_le` in `Volterra` | `abs_integral_sub_le_half`; the results of the module take a kernel `k`, and `k = 1` is the old case. |
| `SolvesSDE.isSolutionIn` | Removed: nothing used it. |
| `Real.exp_lt_quadratic_of_neg`, `Real.exp_le_quadratic_of_nonpos` | `MathFinLib.exp_lt_quadratic_of_neg`, `MathFinLib.exp_le_quadratic_of_nonpos` |
| `ouKernelLp κ hκ t`, `vasicekDiffusionTerm hB κ σ hκ t`, `HullWhite.shortRate … hκ t`, `schwartzSmithChi … hκ t` and the like | The same names without the sign of the mean reversion; the laws ask for `κ ≠ 0`. |

## Corpus entries that are part of another one

Each was a lemma of a stronger entry, which now states it or uses it.

| Entry | Now |
|---|---|
| `mf-am-gm-two`, `mf-geom-mean-arith-mean-n` | Mathlib's `Real.geom_mean_le_arith_mean_weighted`, used in `mf-asian-geom-price-le-arith`. |
| `mf-asian-geom-le-arith-two` | `mf-asian-geom-price-le-arith`, which states the payoff bound for any number of dates. |
| `mf-annuity-due-closed-form` | `mf-life-annuity-due-constant-force` |
| `mf-bsd1-K-deriv`, `mf-bsd2-K-deriv` | `mf-cash-digital-strike` |
| `mf-butterfly-payoff-nonneg` | `mf-contract-butterfly-price-nonneg`, for the price in a market. |
| `mf-capped-call-bull-spread` | `mf-contract-capped-call` |
| `mf-lookback-payoff-ge-vanilla` | `mf-lookback-call-ge-bs-call`, for the price. |
| `mf-impliedvol-bracket` | `mf-impliedvol-bisection` |
| `mf-integral-log-forward`, `mf-log-forward-bsTerminal`, `mf-variance-swap-log` | `mf-variance-swap-equivalence` |
| `mf-price-law-change-of-variables` | `mf-jump-diffusion-price-law` |
| `mf-markowitz-n-scaling` | Removed: a lemma of the library, `MathFinLib.smul_dotProduct_mulVec_smul`. |
| `mf-tracking-error-cauchy-bound` | `mf-tracking-error-self` |
| `mf-sortino-scale-invariant`, `mf-sortino-translation` | `mf-information-ratio-scale-invariant`, on all the performance ratios. |
| `mf-mm-riccati`, `mf-mm-matrix-riccati` | `mf-mm-matrix-value` |
