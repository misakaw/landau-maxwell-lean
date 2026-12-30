# Landau–Maxwell entropy production in Lean 4

[Sharp constant and proof](#sharp-all-time-constant) · [Earlier two-page research brief (English PDF)](Brief/Report-en.pdf) · [Theorems in the brief](Brief/Results.lean)

This repository records an AI-assisted formalization for the spatially homogeneous Landau equation with Maxwellian molecules. The comparison for the closed entropy production has multiplier `exp (-2*m*(t-s))` for mass `m > 0` and `0 ≤ s ≤ t`. The kernel is normalized by `1/(d-1)`. This is a source snapshot for independent verification. It makes no priority claim.

## Proof entry points

- [Sharp all-time constant in all dimensions](Sharp/Optimal30Exact.lean), [expanded statement](Sharp/Optimal30Audit.lean) and [initial densities](Sharp/Optimal30Evolution.lean)
- [Classical PDE trajectories](Review/DirectPath.lean) and [the sharp value for the two-particle integral](Review/DirectValue.lean)
- [Continuous version of the Brownian bridge conditional law](Review/BridgeVersion.lean)
- [Gaussian mixture risk with coefficient 423/128](Review/GaussianRisk.lean) and [the centering counterexample](Review/Centering.lean)
- [Weak solutions and the closed functional](Lean/Landau/PaperStatement.lean)
- [No waiting time, optimal multiplier, and well-posedness](Lean/Landau/Paper.lean)
- [Comparison with the normalized question](SemanticAudit/Verified.lean)
- [Improved denominator](NewBounds/Main.lean) and [finite nonradial witness](NewBounds/EscapeResult.lean)
- [Radial supremum for smooth initial data](NewBounds/Profile.lean) and [extension to admissible radial data](NewBounds/RoughRadial.lean)
- [Three summary theorems and eight axiom queries](Brief/Results.lean)
- [Explicit limit, finite witness, and comparison of theorem types](Review/Checks.lean)
- [Two-beam lower bound and physical comparison](Beams/Results.lean)
- [Conditional variances and explicit Taylor remainders](Beams/Moments.lean)
- [Sharp planar constant](Sharp/Planar28Exact.lean) and [sharp three-dimensional constant](Sharp/Spatial29Exact.lean)
- [Sharp initial interval in every dimension](Sharp/SplitHeat29TangentExact.lean) and [stability near lines](Sharp/Peak29FixedCombined.lean)
- [A common time bound and an explicit region near a line](Sharp/SplitHeat29FlameExact.lean) and [the finite-cloud reduction](Sharp/SplitHeat29FlameReduction.lean)

## Sharp all-time constant

**For every integer $d\ge 2$, the optimal uniform constant is $C_d^*=d+1$.**
With the kernel divided by $d-1$, let $S_d(t)$ be the supremum of the closed entropy production at time $t$ over weak solutions starting from a smooth, strictly positive density of mass one, mean zero and second moment $d$. Then

$$ C_d^*=\sup_{t>0} (e^{2t}-1) S_d(t)=d+1. $$

The initial covariance may approach rank one. There is no prescribed covariance, higher moment bound or finite initial production assumption. The result concerns the uniform constant. It does not assert that the supremum is attained at a positive time.

The table uses the namespace `Landau.Sharp.Optimal`.

| Statement | Lean entry point |
|---|---|
| Real supremum and extended nonnegative supremum | [`sharp`, `exact_value`](Sharp/Optimal30Exact.lean) |
| Supremum over initial densities alone, with a solution for every datum and no truncation of the Fisher energy | [`Data.realize`](Sharp/Optimal30Input.lean) and [`data_supremum`, `no_truncation`](Sharp/Optimal30Evolution.lean) |
| Time and data suprema expanded, including the six conditions on the weak solution and its initial data | [`physical_supremum`, `optimal_iff`](Sharp/Optimal30Audit.lean) |
| Least constant on every initial interval $0<t<T$, for $T>0$ | [`least_on_every_interval`](Sharp/Optimal30Exact.lean) and [smooth witnesses](Sharp/Optimal30Least.lean) |
| Least constant over normalized weak measure solutions, including singular initial measures | [`least_weak`](Sharp/Optimal30Exact.lean) |
| Agreement with the two-particle integrals at each positive time | [`classical_value`](Sharp/Optimal30Match.lean) and [`classical`](Sharp/Optimal30Classical.lean) |
| Cap at arbitrary positive mass and its least uniform numerator | [`physical`, `least_physical`, `physical_iff`](Sharp/Optimal30Physical.lean) |

For mass $m>0$ and $0\le s<t$, the last line gives

$$ \frac{D_{\rm cl}(f_t)}{m^2}\le \frac{d+1}{e^{2m(t-s)}-1}. $$

Optimality is uniform over the stated variables. The separate [comparison retaining the initial production](NewBounds/Main.lean) has its own denominator. The sharp cap alone does not determine the optimal coefficient in that comparison.

The proof joins the [planar result](Sharp/Planar28Exact.lean), the [three-dimensional result](Sharp/Spatial29Exact.lean) and the [proof for every higher dimension](Sharp/Finish30Positive.lean). The [two-beam lower bound](Beams/Results.lean) gives sharpness. The [short-time limit](Sharp/SharpStatement28.lean) also identifies when the constant can be approached. A [summary of the last estimates](#the-positive-width-bound-and-the-all-time-equality) explains how the higher-dimensional proof closes.

The exponential comparison from time zero answers the question in [Jiang, Qiu, Hao and Liu, §8](https://arxiv.org/html/2611.40863v1#S8). The value of $C_d^*$ is a further optimization problem. See [the weak equation and closed production](Lean/Landau/PaperStatement.lean) and [the comparison of formulations](SemanticAudit/Verified.lean).

### Direct check on classical trajectories

The [pointwise equation](SemanticAudit/Literal.lean) uses the divergence of the original two-particle flux. In [DirectCheck.correspondence](Review/DirectPath.lean), every admissible density of positive mass admits a classical solution for all positive times, with the prescribed initial trace. It is pointwise unique at positive times in `Article.TabaryCauchy`, which includes a locally bounded second moment, the initial trace against compactly supported continuous tests and an integrable collision flux. The proof constructs this representative from the weak solution without adding these regularity requirements to the initial density. Every weak solution with that input agrees with it almost everywhere in velocity at each nonnegative time. No choice of principal axes is imposed on the initial covariance.

[DirectCheck.history_iff](Review/DirectValue.lean) identifies the entire positive-time production history for each positive-mass input, using the log-product integral for the classical solution. [DirectCheck.range_eq](Review/DirectValue.lean) gives equality of the sets of attainable values at each positive time in the smooth normalized class. At positive times, `exists_path` also verifies finiteness before any conversion from extended nonnegative reals to reals. The same file proves the all-time value `d+1` in this formulation (`exact_value`), the optimal bound on every open initial interval (`sharp_iff`) and the arbitrary-mass estimate (`physical`).

### The continuous version of the Brownian bridge law

[BridgeVersion](Review/BridgeVersion.lean) identifies a Markov kernel by disintegrating the [joint law](Sharp/PathDensity.lean) of the scaled Brownian endpoint and the [scalar signal](Sharp/PathSpectrum.lean) (`path_iff`) and, for $q>0$ and a nonnegative tangent parameter, the normalized tangent law (`tangent_iff`). Among weakly continuous versions this kernel is unique at every endpoint. It equals the pinned mixture there, and depends jointly and weakly continuously on the endpoint, shift and additional variance, including variance zero. For each fixed shift and variance, an arbitrary regular conditional distribution still agrees with this kernel almost everywhere in the endpoint. The exceptional set may depend on the two parameters. The [original identification](Sharp/Tangent30Bridge.lean) and the [Brownian realization](Sharp/TangentSpectral28.lean) give the underlying laws.

### Proof development

The following sections record successive estimates and reductions. The results at the top of this page give the final status. Several stronger sufficient conditions in alternative arguments are not needed by the final proof.

- [Pointwise and extended-real formulations](Sharp/Target.lean) and [Fisher information](Sharp/Fisher.lean) relate the original supremum to a bound for each positive time.
- [Entropy increments](Sharp/Entropy.lean) includes all normalized weak measure solutions, even with singular initial data.
- [Localization and the stochastic formulation](Sharp/Reduction.lean) proves that any strict violation in principal coordinates persists for bounded initial support at the same time and covariance. The proof uses [moment-preserving weights](Sharp/Reweight.lean) and [lower semicontinuity](Sharp/Transfer.lean).
- [Minimum score cost](Sharp/Minimum.lean) gives an attained variational formula for the closed Fisher information. An equivalent assertion is [BoundedScores](Sharp/Budget.lean). The theorem `Landau.Sharp.physical_reduction` establishes an equivalence with this assertion.
- [Projection](Sharp/Criterion.lean) and [the original late-time comparison](Sharp/Continuation.lean) have auxiliary hypotheses. [Cutoff](Sharp/Cutoff.lean) proves late-time continuation directly on normalized weak solutions by another argument.

The 37 initial Sharp modules were compiled with warnings treated as errors and replayed with `leanchecker -v Sharp` over the project imports. A combined import and separate axiom queries for all 117 exported theorems and lemmas reported only `propext`, `Classical.choice` and `Quot.sound`. The numerical comparisons from the research work are outside this formal proof.

### Matrix estimate and isotropic covariance

The [diffusion form](Sharp/DiffusionForm.lean), [skew trace estimate](Sharp/SkewTrace.lean) and [physical matrix](Sharp/FullMatrix.lean) give a pointwise bound without any lower bound on the initial temperatures. [Field factorization](Sharp/FieldFrame.lean), [reversing the two rotations](Sharp/RotationOrder.lean) and [the integrated matrix identity](Sharp/MatrixBlocks.lean) identify its terms with the original spatial functional. This yields [a differential inequality](Sharp/MatrixRate.lean) for regular slices.

[IsotropicCap.lean](Sharp/IsotropicCap.lean) proves the all-time bound with constant `d` for every normalized weak solution with identity initial covariance. No radial symmetry is required. It also proves the corresponding comparison between two times when the endpoints have densities. [Mixture](Sharp/Mixture.lean) and [Channels](Sharp/Channels.lean) prove weak-score identities for mixtures and rotations. [BoundedContinuation](Sharp/BoundedContinuation.lean) gives a conditional continuation criterion.

The 48 Sharp modules in this stage passed kernel replay over the project imports.

### All-time estimate in a covariance range

[IntegratedScale](Sharp/IntegratedScale.lean), [ThermalSource](Sharp/ThermalSource.lean), [BandRate](Sharp/BandRate.lean) and [SpectralCap](Sharp/SpectralCap.lean) apply the differential inequality almost everywhere to the actual regularized solutions. No derivative of the unsmoothed closed production is assumed. The result in [HotDirection](Sharp/HotDirection.lean) is

```text
max_i T_i ≤ 1 + 2(d-1)²/(7d²)  implies  (exp(2t)-1) D(t) ≤ d+1  for every t > 0.
```

Here the `T_i` are the initial covariance eigenvalues in principal coordinates. The theorem `hot_direction_iff` proves that it suffices to consider bounded starting laws above this cutoff. [ConditionalScores](Sharp/ConditionalScores.lean) uses real conditional expectation, and [AffineStein](Sharp/AffineStein.lean) and [AffineTests](Sharp/AffineTests.lean) prove the coordinate test identity for a nonsingular affine Gaussian. The 56 Sharp modules at this stage passed kernel replay over the project imports.

### Time and covariance restrictions

[PhysicalEarly](Sharp/PhysicalEarly.lean) proves the bound through time `t` if every initial diffusivity is at least `8 d (exp(2 t) - 1)`. [PhysicalLate](Sharp/PhysicalLate.lean) propagates the proposed bound after `(d-1) log(7 d + 1)/4`. Both results use the actual weak flow and regularized integral balances. The equivalence [remaining_iff](Sharp/Remaining.lean) combines the time restrictions with the covariance cutoff. At a potential violation one and the same coordinate must exceed both temperature thresholds.

[Duality](Sharp/Duality.lean) characterizes the closed Fisher bound by inequalities against bounded continuous tests, using the orthogonal projection in [TestProjection](Sharp/TestProjection.lean). [PullTest](Sharp/PullTest.lean) transports each test back to the initial law at fixed covariance. [AffineChannels](Sharp/AffineChannels.lean) supplies all the score identities for nonsingular affine Gaussians. [RateFromTrace](Sharp/RateFromTrace.lean) gives identities for the change of clock. All 70 Sharp modules in this stage passed kernel replay.

### Centered source and logarithmic time cutoff

[Centered](Sharp/Centered.lean) and [CenteredRate](Sharp/CenteredRate.lean) subtract the equilibrium contribution before estimating the signed source. [LogSlice](Sharp/LogSlice.lean) and [LogPass](Sharp/LogPass.lean) prove propagation for the weak solution from `log(16 d)/2` onward. The equivalence `gap_iff` retains the smaller of the two certified cutoff times. This gives a continuation result, with no assumption of finite initial Fisher information.

[SourceSlice](Sharp/SourceSlice.lean) gives a second form of the signed source on regularized slices. [CoordinateRate](Sharp/CoordinateRate.lean) derives a local evolution identity and a differentiation criterion with explicit domination hypotheses. [ScaledDual](Sharp/ScaledDual.lean) proves that one continuous test of the initial law detects any strict violation at fixed covariance. The nine added modules passed kernel replay.

### Exact reduction to measures with few atoms

The new all-time estimate [middle_cap](Sharp/MiddleCap.lean) holds whenever the largest initial principal temperature is at most `1 + 2 (d-1)^2 / (3 d^2)`. The proof uses [a scalar comparison](Sharp/MiddleScalar.lean) on [the actual regularized slices](Sharp/MiddleSlice.lean).

[Exact quadrature](Sharp/Quadrature.lean) preserves all first and second moments and one continuous observable of a bounded initial law. Combining it with localization and duality gives [atomic_violation](Sharp/AtomicWindow.lean). A strict violation on any standard flow would persist at the same time, with the same initial covariance, for a probability supported on at most `d^2 + d + 2` points. The atom positions have no fixed radius bound. The original sharp equality is equivalent to the bound on these measures in the remaining time and temperature window, by `atomic_window_iff`.

[KernelDual](Sharp/KernelDual.lean) shows that finite linear combinations of the specified Gaussian tests suffice. [FiniteWalk](Sharp/FiniteWalk.lean) computes test expectations in the limit of finite signed jumps. [CoordinateSource](Sharp/CoordinateSource.lean) proves a local derivative expansion. Each of these nine new modules was compiled with warnings treated as errors and replayed using LeanChecker's `replayFromImports` over its dependencies.

### Finite tests and coordinatewise time balance

[window_tests_iff](Sharp/WalkBound.lean) replaces the sharp equality by a bound on finite jump averages up to every positive tolerance along the mesh filter defining the solution. [finite_witness](Sharp/FiniteTests.lean) shows that a violation would give fixed atoms and fixed kernel tests with a positive margin on arbitrarily fine finite meshes. This necessity does not provide a stopping criterion for a numerical search.

[CoordinateAC](Sharp/CoordinateAC.lean) proves absolute continuity and the almost-everywhere integral derivative formula for each coordinate Fisher information on the actual smoothed weak flow. It uses the [local balance](Sharp/CoordinateTransport.lean), [joint continuity](Sharp/CoordinateContinuity.lean) and [space-time integrability](Sharp/CoordinateEnvelope.lean). [TranslationDefect](Sharp/TranslationDefect.lean) bounds the translation contribution. The seven new modules passed compilation and kernel replay.

### Coordinate comparison and integrated profiles

[MaxInfo](Sharp/MaxInfo.lean) proves a product comparison for a finite family of absolutely continuous functions with a common lower diffusion coefficient. [AxisRate](Sharp/AxisRate.lean) and [RotationDefect](Sharp/RotationDefect.lean) handle the scalar and angular terms. [UniformBudget](Sharp/UniformBudget.lean), [ShortBudget](Sharp/ShortBudget.lean) and [AxisBudget](Sharp/AxisBudget.lean) estimate the signed source. [AxisPass](Sharp/AxisPass.lean) and [Profile](Sharp/Profile.lean) turn coordinate bounds into estimates for the original dissipation, including a quadratic profile in the variable `1-exp(-2t)`. These implications take a coordinate bound as input. All ten modules in this step passed compilation and kernel replay.

### Bounds for the actual flow and a smaller test region

[AxisFlow](Sharp/AxisFlow.lean), [FisherClock](Sharp/FisherClock.lean) and [Dominance](Sharp/Dominance.lean) prove the required coordinate bound for the smoothed weak solution. In [PhysicalProfile](Sharp/PhysicalProfile.lean), let `s = 1-exp(-2t)`, `n = d/(d-1)` and let `δ` be the least initial diffusivity `(d-max_i T_i)/(d-1)`. If `δ > 0`, then

```text
(exp(2t)-1) D(t) ≤ d + n² (3s/(2δ) - (1/δ - 1/6) s²).
```

This gives the proposed bound through the range `3 n² s/2 ≤ δ`, and for all times when `9 n² ≤ 16 δ - (8/3) δ²`. For example, [high_band](Sharp/WideTemperature.lean) suffices if `d ≥ 40` and every initial temperature is at most `1 + (d-1)/3`. Without any positive lower bound on initial diffusivities, a cap valid at any time from `log(10)/2` onward propagates forward.

[core_tests_iff](Sharp/Core.lean) is an equivalence between the original sharp equality and the remaining tests on finitely supported initial measures. The time and covariance restrictions are consequences of the preceding bounds. The later [three-dimensional line theorem](Sharp/Beam28Weak.lean) discharges the rank-one case of this test in dimension three. All six modules in this step passed compilation and kernel replay.

### A uniform additive upper bound in all dimensions

[OffsetBound](Sharp/OffsetBound.lean), theorem `Landau.Sharp.offset_bounds`, establishes for the original supremum and every integer `d ≥ 2`

```text
d + 1 ≤ Twin.bestConstant d ≤ d + k_d < d + 3,
k_d + k_d²/d = 3 + 1/(2(d-1)),   k_d > 0.
```

The proof keeps the squared deviation from `d` in the [signed source estimate](Sharp/MassCost.lean), uses the [time-dependent coordinate bound](Sharp/DampedClock.lean) and integrates only over [positive excursions](Sharp/Excursion.lean). [CostCriterion](Sharp/CostCriterion.lean) and [OffsetRoot](Sharp/OffsetRoot.lean) give the comparison at the positive root. [Supremum](Sharp/Supremum.lean) proves the equivalence for every real candidate bound. The weak-solution estimate `offset_weak` requires no positive lower bound on the initial covariance eigenvalues or finite initial Fisher information.

All seven modules passed strict compilation and kernel replay. This leaves an additive gap of less than two. It gives no proof of equality with `d+1` or of the full finite-initial-production comparison at this new constant.

### Dimension limit and a necessary pattern for a counterexample

[DimensionRatio](Sharp/DimensionRatio.lean) proves `Twin.bestConstant d / d → 1` and the explicit planar interval `[3, 1+sqrt(8)]`. [InteriorData](Sharp/InteriorData.lean) shows that a strict violation could be witnessed by a full-rank atomic starting measure. The lower eigenvalue bound is allowed to depend on this measure.

[PersistentExcess](Sharp/PersistentExcess.lean) proves a two-way statement about failure of the equality. The initial measure, strict margin and positive lower time can be fixed. Every sufficiently fine Gaussian smoothing would then have a regular time in that same compact interval with excess in both the value and the rate estimate. [ActiveSlice](Sharp/ActiveSlice.lean) identifies a direction where both the initial temperature and the Fisher information of the smoothing satisfy strict lower bounds. The time and direction may vary with the smoothing index. The nine modules in this step passed compilation and kernel replay.

### Time-dependent bounds without restrictions on initial covariance

[SmallLate](Sharp/SmallLate.lean) proves the proposed upper bound directly for every normalized weak solution when `1-exp(-2t) ≥ 7/12` in dimension two or `1-exp(-2t) ≥ 7/8` in dimension three. No earlier bound on the solution is assumed. The proof uses the signed [cold-direction trace](Sharp/ColdTrace.lean), an [exact source bound](Sharp/ExactCold.lean), [rational polynomial identities](Sharp/CurveCertificates.lean) on whole intervals and [time comparison](Sharp/CurveComparison.lean).

[Fading](Sharp/Fading.lean) gives the all-dimensional bound `d + k_d - 5 (1-exp(-2t))² / (6+4 k_d/d)`, strictly below `d + k_d` at each positive time. The [physical cap](Sharp/OffsetPhysical.lean) transfers the additive estimate to arbitrary positive mass in the physical normalization. All fourteen modules in this step passed compilation and kernel replay.

### The region after the first cutoffs

[FixedBounds](Sharp/FixedBounds.lean) transfers the recent bounds to the exact fixed-time supremum. [SmallStrips](Sharp/SmallStrips.lean) and [HighStrip](Sharp/HighStrip.lean) use rational polynomial comparisons in time and dimension. The resulting all-time cap is `d+1` whenever the greatest initial principal temperature is at most

| Dimension | Upper threshold for the greatest initial temperature |
| --- | --- |
| 2 | 169/100 |
| 3 | 11/5 |
| 4 and above | 1 + 2(d-1)/5 |

[frontier_iff](Sharp/Frontier.lean) combines the time and temperature cutoffs with the restriction to full-rank atomic inputs. This is an equivalence for the original supremum. It does not assert that the remaining test inequalities hold. The nine modules in this step passed compilation and kernel replay.

### An early-time bound up to the moving temperature threshold

For a normalized measure flow in principal coordinates and any positive time, [ramp_temperature](Sharp/RampEarly.lean) proves the sharp upper estimate whenever every initial temperature is at most `d exp(-2t)`. The proof uses a cubic comparison on the interval `0 ≤ x ≤ 1`, where `x = d (1 - exp(-2t)) / ((d-1) δ)` for a positive lower bound δ on the initial diffusivities. The comparison is integrated on the regularizations and passed to the original flow.

[transition_iff](Sharp/Transition.lean) gives an equivalence for the original `Twin.bestConstant`. Any failure would have a witness with an initial direction strictly above both the fixed threshold in the table and the moving threshold.

The eight new modules passed strict compilation and kernel replay. At this stage, all 458 public theorem and lemma queries across the 158 Sharp modules reported only `propext`, `Classical.choice` and `Quot.sound`.

### How much is lost by the common clock?

[band_obstruction](Sharp/BandObstruction.lean) checks a limitation of the scalar upper bound used in [band_cost](Sharp/BandCost.lean). When `0 < s = 1 - exp(-2t) ≤ 1/20` and `0 ≤ δ ≤ d s/(d-1)`, even the best admissible choice of the scalar denominator in that formula gives an upper estimate strictly above `1+1/d`. This is a statement about the estimate alone. It gives no lower bound on the actual differential cost.

[TiltClock](Sharp/TiltClock.lean) keeps the mean of the directional informations in the comparison. [RidgeStep](Sharp/RidgeStep.lean) supplies the exact rational inequalities used with this comparison. The ten modules in this step passed strict compilation and kernel replay.

### An all-time cap when no direction carries more than half the energy

[half_cap](Sharp/HalfCap.lean) proves for every normalized measure flow in principal coordinates in dimension at least two, with no restriction on positive time, that

```text
max_i T_i(0) ≤ d/2    implies    (exp(2t) - 1) D(t) ≤ d + 1.
```

[TraceAxis](Sharp/TraceAxis.lean) and [TiltPhysical](Sharp/TiltPhysical.lean) control the coupling between the directional quantities using the trace estimate on the actual regularized flow. [dominant_iff](Sharp/Dominant.lean) reduces the original equality to tests on full-rank atomic inputs with a unique direction carrying more than half of the initial energy. Its diffusivity δ must satisfy both `0 < δ < width d` and `δ < d (1 - exp(-2t))/(d-1)`. No uniform positive lower bound on δ is assumed.

The four additional modules passed strict compilation and kernel replay. The axiom audit of 483 public theorems and lemmas across 172 Sharp modules reported only `propext`, `Classical.choice` and `Quot.sound`.

### The entropy argument for the limiting shift

[BridgeAverage](Sharp/BridgeAverage.lean) proves the pairing inequality for a Gaussian endpoint in arbitrary dimension by central inversion around a midpoint. [BridgeGrowth](Sharp/BridgeGrowth.lean) justifies integrability of the weighted entropy under a uniform density bound and linear growth of the second moment. [LineSemigroup](Sharp/LineSemigroup.lean) verifies composition and interchange of the two independent scalar noises. These eleven preparatory modules passed strict compilation and kernel replay.

[CellEntropy](Sharp/CellEntropy.lean) integrates the logarithmic inequality on a product probability space. [NoiseComparison](Sharp/NoiseComparison.lean) then proves that the entropy increase from one convolution decreases when the other noise is added. In particular, the proof does not require a uniform positive lower bound on the densities.

[Line bridge theorem](Sharp/BridgeConvolution.lean) combines these steps. For a two-parameter convolution family with the stated measurability, positivity, normalization, boundedness and moment hypotheses, its Gaussian-weighted entropy is nondecreasing along every nonnegative ray. This proves the entropy comparison after the convolution representation is available. It does not construct a Brownian bridge, identify its conditional law or establish the positive-time estimate. The four additional modules passed compilation and kernel replay. All 517 public theorem and lemma queries across 187 Sharp modules returned only the three standard axioms.

### Fourier criterion for the limiting entropy sign

[FourierSplit](Sharp/FourierSplit.lean) uses uniqueness of characteristic functions to recover independent convolution increments when probability laws exist for both characteristic exponents. [FourierBridge](Sharp/FourierBridge.lean) proves the ray comparison and the sign of any existing derivative from this factorization, a bounded positive smoothing density of unit mass, second moment bounds and joint measurability. The construction below discharges these hypotheses for the specified infinite product.

All four modules passed strict compilation and kernel replay. At that stage the audit covered 523 public theorem and lemma statements in 191 Sharp modules. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

### Entropy of the infinite product model

[SineProduct](Sharp/SineProduct.lean) defines the factors for the sine modes `j = n + 1` with scales `2/(j²π²)` and proves convergence of their product. [SpectralSign](Sharp/SpectralSign.lean) constructs the probability laws and proves uniqueness after smoothing by a Gaussian of any positive variance. The proof uses independent Gaussian products for the central factors and compound Poisson sums of symmetric Laplace jumps for the odd and even factors. It derives second moment bounds and joint measurability.

[SpectralBridge](Sharp/SpectralBridge.lean) proves that the Gaussian average of the one-dimensional entropy is finite and nondecreasing in the Euclidean radius of the starting point. The theorem `spectral_bridge` constructs the laws with the specified characteristic functions for every transverse dimension and every positive smoothing variance. It also proves the sign of each existing ray derivative. The theorem `endpoint_radial` transfers the comparison to any family with those characteristic functions for almost every endpoint at each starting point. It permits the exceptional set to depend on the starting point.

The 17 new modules passed strict compilation and kernel replay. All 54 new public theorem and lemma queries returned only `propext`, `Classical.choice` and `Quot.sound`.

### Brownian conditional law and joint entropy

Let W have q independent standard real Brownian coordinates, and let N be an independent standard normal. With the endpoint listed first, the variables in [PathSpectrum](Sharp/PathSpectrum.lean) and [PathDensity](Sharp/PathDensity.lean) are

```text
(√2 W(1), N √(c + ∫₀¹ |z + √2 W(t)|² dt)).
```

[BrownianEnergy](Sharp/BrownianEnergy.lean) derives the almost sure energy expansion from the covariance of the pinned process, finite orthogonal projections, and matching expected energies. The coefficients have independent standard Gaussian finite-dimensional laws. [RawConditional](Sharp/RawConditional.lean) identifies the regular conditional distribution given the endpoint by proving independence of the pinned path statistics and the endpoint. The result uses mathlib's `IsBrownianReal` and `condDistrib`. The independent normal is realized on a product space.

[BrownianSpectrum](Sharp/BrownianSpectrum.lean) establishes the sine product for Lebesgue-almost every endpoint for each z. The spectral identity allows c = 0. For c > 0, [BrownianPsi](Sharp/BrownianPsi.lean) proves the joint entropy decomposition and `brownianPsi_radial`, monotonicity in the radius of z. [JointEntropy](Sharp/JointEntropy.lean) checks absolute integrability before applying Fubini.

### Positive time

[PreciseCap2](Sharp/PreciseCap2.lean) and [PreciseCap3](Sharp/PreciseCap3.lean) prove the bound for normalized weak solutions when `s = 1 - exp(-2t)` satisfies `s ≥ 113/200` in dimension two or `s ≥ 108/125` in dimension three. [RefinedWindow](Sharp/RefinedWindow.lean) proves an equivalence between the original sharp equality and the tests left after these exclusions.

The separate axial comparison uses [verified rational inequalities](Sharp/AxialRows.lean) and [a two-component differential comparison](Sharp/CooperativeBound.lean) with continuity at zero. For `x = 1 - exp(-t)`, [PositiveAxial](Sharp/PositiveAxial.lean) covers `0 < x ≤ 9/50` in dimension two and `0 < x ≤ 13/50` in dimension three, conditional on `ResidualFlow` and [ScoreData](Sharp/AxialScores.lean). [AxialCap](Sharp/AxialCap.lean) also requires domination of the physical dissipation by the information quantity in those identities. The final proofs in dimensions two and three use other arguments.

The 63 modules in this update passed strict compilation and kernel replay over the pinned imports. The 157 public theorem and lemma queries reported only `propext`, `Classical.choice` and `Quot.sound`.

### A uniform cutoff for the remaining time interval

[Cutoff](Sharp/Cutoff.lean) proves `cutoff_continue` for every normalized weak solution in dimensions d ≥ 2. Once the scaled dissipation is at most d + 1 at any time with s ≥ 13/16, it remains at most d + 1 at all later times. This implication does not give the starting bound at s = 13/16. The proof no longer needs a trajectory approximation or an assumed directional Fisher bound.

[FullTrace](Sharp/FullTrace.lean) controls the trace of the Fisher information without any positive lower bound on initial diffusivity. The proof uses [directional comparison](Sharp/CovAxes.lean), [the variance of the regularized temperatures](Sharp/VarianceCold.lean) and [a cost bound](Sharp/CovCost.lean) valid separately for every regularization. [SliceContinue](Sharp/SliceContinue.lean) passes the positive-excursion estimate to the actual curve.

[MovingWidth](Sharp/MovingWidth.lean) proves the bound at an early time for a standard moment flow if every initial directional diffusivity is at least

```text
(9/10 - m/20) (1+m) s / (1 - (1-m)s),    m = 1/(d-1).
```

This threshold is 17s/10 in the plane. [NarrowWindow](Sharp/NarrowWindow.lean) takes the minimum with the preceding bounds. In [Cutoff](Sharp/Cutoff.lean), `bounded_short_iff` and `cutoff_iff` each give a two-way reduction of the original sharp equality. The latter leaves the tests on the narrow window with s ≤ 13/16. They include arbitrarily small positive initial diffusivities. The tests in dimensions two and three follow from the sharp results above.

The 26 additional modules passed strict compilation and kernel replay over the pinned imports. Across the two updates, 89 modules were checked and the 199 public theorem and lemma queries reported only `propext`, `Classical.choice` and `Quot.sound`.

### Quantitative entropy growth of the Brownian mixture

[BrownianGain](Sharp/BrownianGain.lean) proves a finite-increment estimate for the joint entropy defined in [BrownianPsi](Sharp/BrownianPsi.lean). For c > 0, h ≥ 0 and |w| ≥ |z|,

```text
2 (Ψ(c+h,w) - Ψ(c,z)) ≥ log(c+q+|z|²+h) - log(c+q+|z|²).
```

The proof applies [relative entropy contraction](Sharp/RelativeShift.lean) and uses the [exact average of the variance bound](Sharp/GainVariance.lean). [RankRay](Sharp/RankRay.lean) and [RaySlope](Sharp/RaySlope.lean) give a finite-increment and a lower right slope inequality when the transverse displacement scales by x and the extra variance by x². With u = qλ/n the lower slope at x = 1 is u/(3q+u+|b|²/k). These inequalities do not require differentiability. They apply to the limiting Brownian expression. A passage from the kinetic solution at positive times to this expression with controlled errors would require further estimates.

### Fixed-time upper bounds

[ExtremeCost](Sharp/ExtremeCost.lean) uses the chord between the two extreme initial temperatures to estimate the signed source. [CubicCost](Sharp/CubicCost.lean) integrates the resulting inequality. The following bounds hold for every normalized weak solution with no initial temperature cutoff, and also for the original fixed-time supremum.

| Dimension | Sufficient condition on s = 1 − exp(−2t) | Upper bound | Lean file |
| --- | --- | --- | --- |
| 2 | s ≥ 271/500 | 3 | [ExtremeCap2](Sharp/ExtremeCap2.lean) |
| 3 | s ≥ 821/1000 | 4 | [ExtremeCap3](Sharp/ExtremeCap3.lean) |
| 4 | s ≥ 493/500 | 5 | [ExtremeCap4](Sharp/ExtremeCap4.lean) |

### Exact limitation of the signed-source comparison

[SliceComparison](Sharp/SliceComparison.lean) determines the smallest uniform overhead M in this particular scalar test, even if the comparison profile p varies in time. With q = d − 1, the test is feasible exactly when

```text
M ≥ (d/2) (√(1 + (4/d) (3 + 1/(2q))) - 1) > 1.
```

The test uses all algebraic pairs satisfying [SliceBounds](Sharp/BarrierObstruction.lean) at each time. [ColdOptimum](Sharp/ColdOptimum.lean) constructs an extremizing pair. [ExtremeLimit](Sharp/ExtremeLimit.lean) and [BarrierFloor](Sharp/BarrierFloor.lean) give the obstruction as time tends to zero. The proof allows bounded profiles with no limit at zero. The extremizing pair has no demonstrated realization on a kinetic trajectory. The result limits this comparison method.

The 29 additional modules passed strict compilation and kernel replay over the pinned imports. Across these three updates, 118 modules were checked and the 256 public theorem and lemma queries reported only `propext`, `Classical.choice` and `Quot.sound`.

### Trajectories excluded by the final bound

[StrictComparison](Sharp/StrictComparison.lean) proves that the same comparison threshold persists with strictly positive temperatures and strict information bounds.

[CriticalTrajectory](Sharp/CriticalTrajectory.lean) proves `sharp_iff_no_critical_all`. In every dimension d ≥ 2 the original equality is equivalent to the absence of the following type of violation. One fixed standardized initial law supported on at most d²+d+2 points with interior data has a positive lower time and a fixed excess parameter k > 1. For all sufficiently large Gaussian regularization indices n, there is a time above that lower time with s < 13/16 (also s < 271/500 in the plane). The regularized initial law is in the narrow window at the sample time, the regularized scaled dissipation exceeds d + k, and the differential cost exceeds k + k²/d. The precise directional constraints are included in `ActiveSlice`. The sample time may depend on n. No common positive lower diffusivity across input laws is assumed.

The all-time estimate excludes such sequences in every dimension. The 3 additional modules passed strict compilation and kernel replay over the pinned imports. Across the four updates, 121 modules were checked and the 263 public theorem and lemma queries reported only `propext`, `Classical.choice` and `Quot.sound`.

### Entropy change under couplings of the actual laws

[EntropyCoupling](Sharp/EntropyCoupling.lean) proves a finite-step inequality for any coupling of the two Gaussian-regularized marginals. [SmoothedSlope](Sharp/SmoothedSlope.lean) identifies the entropy difference quotient at **every** positive time. [TravelIdentity](Sharp/TravelIdentity.lean) then gives the exact velocity formula for a two-sided mean-square tangent.

[TangentIdentity](Sharp/TangentIdentity.lean) removes the regularization. For a moment flow at t > 0 let Y have the law at t and let Y + h W(h) have the law at t + h for all sufficiently small nonzero h. If W(h) tends in mean square to V, optimal weak scores U exist on that probability space and

```text
dissipationAt ν t = Σᵢ E[Uᵢ Vᵢ].
```

The coordinate score convention in this formula is minus the logarithmic derivative. [SpreadLimit](Sharp/SpreadLimit.lean) and [VelocityError](Sharp/VelocityError.lean) control the error in each coordinate using the gap in the full weighted score cost. Existence of the tangent is a hypothesis of this identity.

[RawSecant](Sharp/RawSecant.lean) and [Displacement](Sharp/Displacement.lean) also give one-sided bounds without a tangent. Fix the initial observation Y at time t and a bound on the mean square of the forward velocity. For all sufficiently small h > 0, the displacement cost exceeds any fixed number strictly below the dissipation, uniformly in the transports on that space with the stated speed bound. [ResidualSteps](Sharp/ResidualSteps.lean) uses the known covariance evolution to give a sufficient test based only on second moments of the positions and displacements. [Predictor](Sharp/Predictor.lean) allows nonlinear corrections given by finite Gaussian kernel sums, including the zero correction.

[TransportTests](Sharp/TransportTests.lean) and [PredictorSteps](Sharp/PredictorSteps.lean) give **sufficient** conditions for the original sharp constant. The later proof excludes the critical trajectories by a different argument. These tests have not been shown necessary. No such existence assertion has been added to the definition of the original constant.

These 29 additional modules passed strict compilation and kernel replay over the pinned imports. Across the five updates, 150 new modules were checked and the 307 public theorem and lemma queries reported only `propext`, `Classical.choice` and `Quot.sound`.

### A time coupling and directional information for every positive time

[ClockedFlow](Sharp/ClockedFlow.lean) constructs a coupling of the actual time marginals. [ClockTangent](Sharp/ClockTangent.lean) proves existence of a mean-square tangent at every positive time, even when the initial diffusion has a zero eigenvalue. The theorem `clock_entropy` identifies the closed production with its pairing against the minimum-cost scores. [ClockEnergy](Sharp/ClockEnergy.lean) bounds the total squared speed. [ClockAxisLimit](Sharp/ClockAxisLimit.lean) and [ClockCentered](Sharp/ClockCentered.lean) compute its directional and centered second moments.

[ChordBessel](Sharp/ChordBessel.lean) projects compact test functions onto the additive signs of a finite walk with the rotation history held fixed. [ChordUniform](Sharp/ChordUniform.lean) and [ChordModes](Sharp/ChordModes.lean) pass the covariance estimates to the limit. This proves a reciprocal-chord bound on each directional Fisher information for a [single starting point](Sharp/ChordKernel.lean) and for [general initial laws](Sharp/ChordPhysical.lean). It does not require a Gaussian conditional-law assumption.

[ChordGlobal](Sharp/ChordGlobal.lean) combines the velocity and score estimates. Its `chord_global_zero` is an unconditional upper bound for a normalized moment flow at every positive time. [ChordSplit](Sharp/ChordSplit.lean) sums the transverse bounds before estimating them. [ChordParabolic](Sharp/ChordParabolic.lean) computes the limits of these upper bounds as the initial covariance approaches rank one with time. The limits concern the bounds and need not be attained by the true scores.

The finer [finite-support estimate](Sharp/ChordTagged.lean) uses the time derivative of a Gaussian convolution of each residual branch. The derivative appears as a hypothesis of `chord_finite_of_deriv`. [TagHeatDerivative27](Sharp/TagHeatDerivative27.lean) handles a Gaussian sample centered at the starting point. [TagHeatAverage](Sharp/TagHeatAverage.lean) allows the Gaussian center to vary independently of that starting point. [StrictBridge](Sharp/StrictBridge.lean) independently proves strict entropy gain in the Brownian model for a positive floor and a positive increment.

All 97 new modules passed strict compilation and Lean kernel replay over their imports. A combined audit of all 455 Sharp modules reported only `propext`, `Classical.choice` and `Quot.sound`.

### Short-time bounds with moving initial data

Write `S_d(t) = scaledSupremum d t` for the original fixed-time supremum multiplied by `exp(2t) - 1`. The initial density may depend on time. For every integer `d ≥ 2`, [Small.short_time_bounds](Sharp/SmallQuantitative28.lean) proves

```text
d + 1 ≤ liminf S_d(t) ≤ limsup S_d(t) ≤ d + 1 + 1/8    as t ↓ 0.
```

The upper estimate holds for every sufficiently small positive time, with a threshold that may depend on the dimension. It imposes no restriction on the initial covariance. The proof uses [the explicit speed formula](Sharp/AxisExplicit.lean), [a rational bound on the axial integral](Sharp/AxisRational28Bound.lean) and [uniformity in the diffusivity-to-time ratio](Sharp/SmallRationalUniform28.lean).

In a principal frame write `δ = (d - T_max)/(d - 1)`, where `T_max` is the largest initial principal variance, and `L = 4d/(d - 1)`.

- [Small.cap_outside](Sharp/SmallTunedTransfer28.lean) proves the sharp bound `d + 1` for normalized moment flows when `δ ≥ (7/25) L t` and time is sufficiently small.
- [Tube.sharp_limit](Sharp/TubeLimit28.lean) proves that the supremum restricted to `δ ≤ η(t)` tends to `d + 1` after scaling, for every eventually positive function with `η(t)/t → 0`. [Tube.near_iff](Sharp/TubeClass28.lean) specifies the frame and variance condition. The lower bound uses smooth strictly positive approximations of two beams.
- [Small.short_limit_iff](Sharp/SmallCritical28.lean) characterizes failure of the unrestricted limit by a sequence of normalized measures with at most `d² + d + 2` atoms. The excess stays strictly positive and `δ/(L t)` converges to some `r` with `0 < r < 7/25` and `120 r³ + 114 r² - 5 r ≤ 10`. Neither the weights nor the locations have to stay fixed.
- [Small.price_cutoff_iff](Sharp/SmallPriceCutoff28.lean) gives an equivalent test for the all-time equality. It combines the previous time cutoff with a necessary inequality involving only the initial covariance and time.

[TagBranchSolution28](Sharp/TagBranchSolution28.lean) proves the derivative needed for the finite-support argument and transfers the resulting bound to arbitrary normalized moment flows. [TagRestartKernel28](Sharp/TagRestartKernel28.lean) constructs a common Markov transition between any two positive times for all labels of a finite initial law.

[Moving.tag_eq](Sharp/MovingProject28.lean) identifies the rescaled affine system with an actual tagged branch. [Moving.component_limit](Sharp/MovingRegular28.lean) and [Moving.increment_limit](Sharp/MovingIncrement28.lean) give entropy convergence for convergent rescaled labels and diffusivity ratios. [TangentEntropy28](Sharp/TangentEntropy28.lean) proves the limiting entropy comparison `Moving.TangentOrder`.

All 78 modules added in this update passed strict compilation and kernel replay over their imports. The combined audit of 533 Sharp modules found only `propext`, `Classical.choice` and `Quot.sound`.

### The unrestricted sharp short-time limit

For every integer `d ≥ 2`, [physical_short_time](Sharp/SharpStatement28.lean) proves

```
lim_{t ↓ 0} (exp(2t) - 1) sup_{f} D(f(t)) = d + 1.
```

The supremum ranges over the full smooth [testData](Beams/Statement.lean) class and uses the extended nonnegative integral `Paper.production`. The initial density may depend on time. The theorem `smooth_near_sharp` supplies smooth witnesses within any positive tolerance at every sufficiently small positive time. [sharp_short_time_weak](Sharp/SharpShortTime28.lean) gives the upper estimate with `d + 1 + ε` for all normalized weak solutions with one time threshold depending only on the dimension and the tolerance.

The argument identifies the actual limiting diffusion. Write `q = d - 1`, `n = d/q`, `a = v_j`, `K = n + a²/q` and `z = v_⊥/√K`. Let `c ≥ 0` be the limiting ratio of the smallest initial diffusivity to time. For longitudinal and transverse terminal coordinates `(X,Y)` of this diffusion, [the normalized pair](Sharp/TangentShape28.lean)

```
(Y/√K, (X + a + a/(qK) (v_⊥ · Y + |Y|²/2))/√(2n/q))
```

has the law of

```
(√2 B₁, G √(2q + qc/n + ∫₀¹ |z + √2 Bᵣ|² dr)),
```

where `B` is standard q-dimensional Brownian motion and `G` is an independent standard normal. The proof uses [independent projections](Sharp/TangentIndep28.lean), [finite partitions](Sharp/TangentFinite28.lean) and [quadratic variation](Sharp/TangentQVLimit28.lean). [conditional_spectrum](Sharp/TangentSpectral28.lean) identifies the regular conditional law given the first coordinate `w` with the spectral density at parameters `|w + 2z|²` and `|w|²` for Lebesgue-almost every `w`.

The [exact entropy identity](Sharp/TangentEntropy28.lean) and [strict comparison](Sharp/TangentStrictOrder28.lean) combine with [entropy loss for mixtures](Sharp/TagEntropy28Main.lean), [averaged moment control](Sharp/MovingEnergy28.lean) and the [reduction to moving labels](Sharp/MovingCriterion28.lean). This allows label velocities to escape and initial temperatures to degenerate. The separate all-time bound rules out a strict excess at positive time.

All 52 new modules passed strict compilation and kernel replay. The axiom check over 6,036 declarations in 585 Sharp modules found only `propext`, `Classical.choice` and `Quot.sound`.

### A compact maximum at every positive time

For every `d ≥ 2` and `t > 0`, [physical_maximum](Sharp/PeakOriginal28.lean) gives an equality for the supremum over exactly the original six conditions in [testData](Beams/Statement.lean). Write `S_d(t)` for this supremum with the prefactor `exp(2t) − 1`. It is a maximum of the following Fisher expression on a finite union of compact sets.

```text
S_d(t) = max (exp(2t) − 1) (Fisher(u, M(t)) − d)
```

The [parameters](Sharp/PeakFrame28.lean) are at most `d² + d + 2` pairs `(p_k,y_k)`, with nonnegative masses of sum one, `Σ √p_k y_k = 0` and diagonal `T = Σ y_k y_kᵀ` of trace `d`. Every such point is a [limit of genuine normalized clouds](Sharp/PeakRotate28.lean). The visible initial law puts mass `p_k` at `y_k / √p_k` for each positive mass. A zero mass may still contribute to `T`. Its [covariance contribution](Sharp/PeakCovariance28.lean) stays in the prescribed temperature determining `M(t)`. The log density `u` is the [unique smooth representative](Sharp/PeakCompactMax28.lean) of the [physical evolution](Sharp/PeakPhysical28.lean) of the visible law with this temperature.

The proof identifies the [Gaussian representation](Sharp/PeakHeat28.lean) and the [two-sided entropy derivative](Sharp/PeakFisher28.lean) at each positive time. [Convergence of the production](Sharp/PeakConverge28.lean) allows both the time and the initial atoms to vary. The [objective is jointly continuous](Sharp/PeakCompactMax28.lean) on the algebraic domain at positive times. [The optimal envelope](Sharp/PeakEnvelopeTime28.lean) extends continuously to zero with value `d+1`.

If `C*_d > d+1`, [attain_fisher](Sharp/PeakCompactMax28.lean) produces a maximizing configuration at a positive time with `1 − exp(−2t) ≤ 13/16`. A maximizing configuration can lie on the boundary, so this does not assert attainment by smooth data. [physical_iff](Sharp/PeakOriginal28.lean) proves both directions of the reduction.

All 50 new modules passed strict compilation and kernel replay. The axiom check over 6,448 declarations in 635 Sharp modules found only `propext`, `Classical.choice` and `Quot.sound`.

### Sharp short-time regimes under a transverse moment constraint

For a normalized initial law, let $\delta$ be its least initial diffusivity. Equivalently, $(d-1)\delta$ is the minimum mean squared distance to a line through the origin. Write $S_d(b,t)$ for the supremum of $(e^{2t}-1)D(f_t)$ over the original six-condition smooth data with $\delta\ge b$. The definition in [ThinAway28](Sharp/ThinAway28.lean) uses the extended-real production before conversion to a finite real value. Taking $b=0$ leaves the entire smooth class.

[CenterEndpoints28](Sharp/CenterEndpoints28.lean) proves both endpoint characterizations for arbitrary thresholds $0\le b(t)\le1$ as $t\downarrow0$.

* `Center.sharp_iff` gives $S_d(b(t),t)\to d+1$ exactly when $b(t)/t\to0$.
* `Center.elliptic_iff` gives $S_d(b(t),t)\to d$ exactly when $b(t)/t\to+\infty$.
* `Center.between` gives uniform separation from both endpoints on $0<k\le b(t)/t\le K<\infty$. More precisely, if $b(t)/t\to c>0$, then
  $d+d/(3d+(d-1)c)\le\liminf S_d(b(t),t)\le\limsup S_d(b(t),t)<d+1$.
  Existence of a limit in the intermediate regime remains open here.

[CenterBound28](Sharp/CenterBound28.lean) proves an explicit lower bound at every $t>0$. With $n=d/(d-1)$ the bound is
$S_d(b,t)\ge d+n(1-b)^2 e^{-8nt}/(3n+b/t)$.
The proof uses the [exact second moments](Sharp/CenterMoments28.lean) of a single visible atom with covariance retained in zero-weight coordinates, the directional information inequality, and [approximation at the boundary](Sharp/CenterBorder28.lean) of the original constraint. The endpoint $d+1$ uses a separate [entropy secant argument](Sharp/CenterLower28.lean).

[ThinConcentration28](Sharp/ThinConcentration28.lean) proves a necessary condition for every short-time sequence of original smooth solutions with scaled production tending to $d+1$, from either side. There are unit directions along which the initial mean squared distances to the corresponding lines are $o(t)$. The proof joins a [strict gap on finite positive intervals](Sharp/MovingGap28.lean) with the [large-ratio estimate](Sharp/ThinOuter28.lean). [ThinCap28](Sharp/ThinCap28.lean) also localizes a possible violation to a shrinking range of ratios at small time.

[ShiftTransfer28](Sharp/ShiftTransfer28.lean) gives a conditional criterion for controlling displacement derivatives via fixed secants. [PlaneAxis28](Sharp/PlaneAxis28.lean) computes the planar rank-one residuals for the linear time coupling.

### A smaller exact support bound

[PeakReduce28](Sharp/PeakReduce28.lean) and [PeakReduce28Iterate](Sharp/PeakReduce28Iterate.lean) reduce the label count in the compact maximum to `1 + d + d*(d+1)/2` (ten labels in dimension three). For a fixed separating test, a linear dependence among the constant, first moments and symmetric second moments gives a direction in which to vary the weights. Choosing its sign so the test value does not decrease and stopping when a weight reaches zero preserves the entire covariance. Iteration gives a finite witness for every strict violation. Compactness then gives an exact maximum, retaining the energy of zero-mass labels in the limiting covariance.

`Peak.physical_maximum_symmetric` proves equality with the scaled fixed-time supremum over the original smooth data. `Peak.physical_iff_symmetric` gives an equivalent test of the all-time upper bound using the reduced compact parameter space and the same time range. Neither theorem assumes finite support on the original solution side.

### Point kernels and transverse derivatives

[CommonLinear.unique](Sharp/LinearUnique28.lean) gives uniqueness of the linear equation for a fixed continuous, allowed coefficient. Its initial probability law may have any finite second moment. In particular, the prescribed coefficient can be kept fixed while the starting point varies. [LinearPoint28](Sharp/LinearPoint28.lean) and [LinearBoundary28](Sharp/LinearBoundary28.lean) give the Gaussian decomposition and the short-time entropy limit for such kernels.

Write the starting velocity as `a e_j + sqrt(t) z w`, where `w_j = 0`. The entropy convention is `H = ∫ f log f`. [ShiftEven28](Sharp/ShiftEven28.lean) proves reflection symmetry in `z`. [ShiftControl28](Sharp/ShiftControl28.lean) deduces derivative bounds from a sixth-moment bound and an almost-sure bound on the random linear response. These hypotheses concern the response to a velocity perturbation. [ShiftRadial28](Sharp/ShiftRadial28.lean) gives radial monotonicity of the limiting entropy, including zero limiting diffusivity ratio. [ShiftBounded28](Sharp/ShiftBounded28.lean) transfers this to an upper bound tending to zero on positive entropy increments at fixed step, uniformly over compact axial and transverse ranges. This is a short-time assertion.

### Uniform estimate for transverse velocities

Let `μ` be a standard law in dimension `d ≥ 2`, choose a coordinate `j` with largest temperature, and write `δ = (d − T_j)/(d − 1)`. Keep the linear equation prescribed by `μ` fixed. Multiply just the transverse part of a starting point by `s`. Denote the kinetic entropy of the resulting point kernel at time `t` by `H(t,x,s)`, and its average over `x ~ μ` by `A(t,s)`. In particular, `A(t,1)` averages the entropies of the individual kernels.

[ShiftMain28](Sharp/ShiftMain28.lean) proves that for every `ε > 0`, at all sufficiently small positive times depending only on `d, ε`,

- `∂ₛ H(t,x,s) ≤ ε s |x⊥|²/t` for all starting points and `s ≥ 0`,
- `∂ₛ A(t,1) ≤ ε (d − 1) δ/t`,
- `A(t,v) − A(t,u) ≤ (ε/2) (v² − u²) (d − 1) δ/t` for `0 ≤ u ≤ v`.

The differentiated average also allows a separate finite averaging measure with second moments. The estimates are one-sided. They include `δ = 0`, unbounded supports, and unbounded `δ/t`. [ShiftMotion28Experiment](Sharp/ShiftMotion28Experiment.lean) proves the required sixth-moment estimate on the random linear response. [AlignFlow28](Sharp/AlignFlow28.lean) treats large axial labels by rotating the angular drivers. [AlignWide28](Sharp/AlignWide28.lean) treats large diffusivity ratios by translation. [AlignVerified28](Sharp/AlignVerified28.lean) converts these couplings into entropy comparisons. [ShiftUniformAll28](Sharp/ShiftUniformAll28.lean) combines both regimes with the tangent limit. This controls the transverse term. The full positive-time bound uses additional estimates.

### Comparison with the axial Fisher information

Put `S = 1 − exp(−2t)` and keep the preceding notation. [ShiftInformation28](Sharp/ShiftInformation28.lean) bounds the average conditional variance by `4 S² + 2 δ S`. For a finite cloud this yields `S² I_j ≥ 1/(4+2K)` whenever `δ ≤ K S`, where `I_j` averages the directional Fisher information of the individual point kernels. [ShiftAbsorbed28](Sharp/ShiftAbsorbed28.lean) gives `∂ₛ A(t,1) ≤ ε δ S I_j` for every `ε > 0`, every fixed `K ≥ 0`, and sufficiently small times, uniformly over the number, weights and locations of the points satisfying the standard moment conditions and this range of diffusivities. Here the derivative is in the transverse dilation parameter. [ShiftVelocity28](Sharp/ShiftVelocity28.lean) expresses that derivative for each label as an integral against the score using the same drivers as the time coupling. The estimate alone does not bound the remaining terms of the time derivative.

### Splitting off an independent Gaussian and computing the reference velocity

[BlurSplit28](Sharp/BlurSplit28.lean) proves an identity for the actual prescribed point kernels. If both input laws are standard and their diagonal temperatures satisfy `T_i(mu) = delta + a^2 T_i(rho)` with `a^2 = 1-delta`, `a >= 0` and `delta > 0`, the kernel for `mu` from `a x` is the law of a sample from the kernel for `rho` from `x`, multiplied by `a`, plus an independent centered normal with covariance `delta * (1-exp(-2t)) Id`. No relation between the two initial distributions beyond these moment conditions is needed. [BlurAxis28](Sharp/BlurAxis28.lean) obtains this representation from a rank-one reference in dimension two when the least diffusivity belongs to `(0,1)`. [BlurEndpoint28](Sharp/BlurEndpoint28.lean) handles zero diffusivity by equality of point kernels.

[BlurSection28](Sharp/BlurSection28.lean) computes the two-time coordinate products for each fixed starting point, including points outside the support. [BlurCov28](Sharp/BlurCov28.lean) averages them over the original labels with a different prescribed reference law. [BlurQuotient28](Sharp/BlurQuotient28.lean) and [BlurResidual28](Sharp/BlurResidual28.lean) give the strong mean-square time derivative of the scaled reference process and its projected residual. [ShiftVelocity28Cloud](Sharp/ShiftVelocity28Cloud.lean) identifies the entropy derivative under transverse dilation with the signed score pairing for finite clouds.

[PlaneBudget28MarginIdentity](Sharp/PlaneBudget28MarginIdentity.lean) proves the scalar comparison for two explicit candidate envelopes when `0 < t` and `1-exp(-t) <= 3/25`. It uses the exact polynomial conversion and coefficient checks in [PlaneBudget28MarginJoin](Sharp/PlaneBudget28MarginJoin.lean). Bounding the true clock residuals by those envelopes is a separate analytical step. These results do not establish the sharp all-time upper bound.

### Signed Gaussian contribution and planar reduction

[BlurVerified28](Sharp/BlurVerified28.lean) derives a dissipation estimate for the true point kernels under diagonal temperature interpolation. The proof computes both the transverse two-time covariance and the pairing of the score with the independent Gaussian. The latter retains its sign after subtracting the variance projection. [BlurEdge28](Sharp/BlurEdge28.lean) treats zero added variance directly in the plane.

[BlurReduction28](Sharp/BlurReduction28.lean) reduces a sharp uniform short-time upper bound in dimension two to two explicit input estimates. These are [ScoreControl](Sharp/BlurUniform28.lean) for the averaged kernel information and [ReferenceBounds](Sharp/BlurRails28.lean) for the two rank-one linear-clock residuals. Subject to these estimates, the reduction proves a margin of `(2/25)(exp(2t) - 1)` when the least diffusion is at most `(1 - exp(-2t))/10000`. The conclusion covers arbitrary moment flows. This reduction is conditional on those two estimates.

### Planar comparison and the six-point test

[BlurControl28](Sharp/BlurControl28.lean) proves the score estimate used above. [PlaneCert28Strict](Sharp/PlaneCert28Strict.lean) checks two strict differential inequalities for explicit supersolutions and a strict information margin when `0 < 1 - exp(-t) ≤ 1/5`. [PlaneBox28Combine](Sharp/PlaneBox28Combine.lean) certifies the scalar upper bound in four regions by polynomial identities, including all `3/10 ≤ s ≤ 9/25` with `s = 1 - exp(-2t)`.

[PlaneBox28Strip](Sharp/PlaneBox28Strip.lean) gives a conditional equivalence for the original extended-real production on the smooth class. It suffices to test standardized initial laws on at most six points with `5ε/12 < s < 3/10` and `max(ε, s³/2) < δ < min(1/6, 12s/5)`, where δ is the smallest initial diffusivity and ε is a fixed positive constant supplied by the theorem. There are no equal-weight or radius restrictions. [PlaneBox28Sharp](Sharp/PlaneBox28Sharp.lean) also treats a uniform neighborhood of rank-one covariance under the same conditions. These two results take three explicit inputs from [PlaneMix28Application](Sharp/PlaneMix28Application.lean), namely comparison for the actual beam residuals, convexity under diagonal mixing and propagation from `s = 9/25`. Checking the scalar supersolutions alone does not supply those inputs.

### Unconditional planar bounds and the remaining window

[PlaneProof28](Sharp/PlaneProof28.lean) discharges all three inputs of the previous reduction. The [two exact differential equations](Sharp/PlaneODE28HasDeriv.lean) and [continuity at zero](Sharp/PlaneCert28Initial.lean) establish comparison for the true rank-one residuals. [ClockConvex28](Sharp/ClockConvex28.lean) proves convexity at each fixed projection coefficient in every dimension. [PlaneLate28](Sharp/PlaneLate28.lean) proves propagation in dimension two from any starting time with `s ≥ 9/25`.

Write `s = 1 - exp(-2t)`. The following results use the same normalization and make no higher-moment assumption.

- `Planar.early` bounds the full smooth-class supremum by 3 at all sufficiently small positive times. The time threshold is uniform over initial data.
- `Planar.original_after` gives the upper bound 3 for the original extended-real supremum at every time with `s ≥ 3/25`.
- `Planar.near_rank_one` gives the exact all-time supremum 3 for every sufficiently narrow positive-width neighborhood of the rank-one covariance cone in the [smooth class](Sharp/TubeClass28.lean). The theorem guarantees a common positive width without specifying a numerical value.
- [The signed Gaussian calculation](Sharp/PlaneHeat28Window.lean) retains a variance term before applying Young's inequality. For a standardized moment flow with smallest initial diffusivity δ, `Planar.necessary` shows that any violation requires `s < 3/25` and `5s³/4 < δ < s(3/5 - 4s) ≤ 9/400`. The upper cutoff 9/400 concerns possible violations. The width in the neighborhood theorem is a separate existential constant.

The equivalence `Planar.physical` preserves the original production and quantification over positive times. It suffices to check the [remaining six-point test](Sharp/PlaneHeat28Original.lean) with both time and diffusivity bounded away from zero. The [final planar theorem](Sharp/Planar28Exact.lean) settles this test.

### A single-label obstruction and a finite sufficient test

Theorems `PlaneTilt.exact_test` and `PlaneTilt.exact_physical` in
[PlaneTilt28Witness](Sharp/PlaneTilt28Witness.lean) sharpen the planar
six-atom criterion. The original bound is equivalent to the restricted
six-atom production test for a suitable positive cutoff. Each tested
configuration must include a label that passes an additional entropy
test. The production still refers to the entire cloud.

More precisely, let $s=1-e^{-2t}$, $p=1-s$, $y=\delta/s$, where
$\delta$ is the least diffusivity, in direction $j$. For a fixed label
$v$, write $v_\perp=v-v_j e_j$. Let $F(b)$ be the kinetic entropy
$\int f\log f$ of the time-$t$ kernel started at $v_j e_j+bv_\perp$
with the prescribed matrix **held fixed**. The function and its matrix
are defined in [PlaneTilt28Kernel](Sharp/PlaneTilt28Kernel.lean).
A strict violation requires a label with

$$
F'(1)>\frac{|v_\perp|^2}{s(1+p)(1+p+yp^2)}
 +s\left(\frac{21}{100}-\frac{s}{4}\right)\frac{2+|v|^2}{4}.
$$

[PlanePoint28](Sharp/PlanePoint28.lean) controls the square of the
derivative by $2|v_\perp|^2/s$. Hence this label satisfies
$s^3/250<|v_\perp|^2<55s$ and $s(2+|v|^2)<58$.
The cutoff in the six-atom test puts these parameters in an explicit
compact set depending on the cutoff.

[PlaneTilt28Net](Sharp/PlaneTilt28Net.lean) proves
`PlaneTilt.sample_criterion`. At a single sufficiently small uniform
step $h>0$, a violation forces an excess
$F(1+h)-F(1)-h|v_\perp|^2/(6s)>h\varepsilon/8$ at some point of
any sufficiently fine net for one of the two axes. The proof establishes
joint continuity, a uniform modulus in the sense of `Accurate`, and
existence of finite nets. It does not compute the cutoff or mesh,
or verify the sample inequalities. Excluding all such excesses would
suffice for the bound. An excess alone would not prove a counterexample.

In every dimension [ClockSimplex28](Sharp/ClockSimplex28.lean)
bounds the projected clock residual at fixed projection coefficient
by a mixture of axial two-beam residuals with weights $T_{ii}/d$.
Permutation symmetry reduces these to two reference values.

### A first-order planar deficit and two sufficient tests

For every real `c < 21/50`, [PlaneBlend.physical_gap](Sharp/PlaneBlend28Main.lean)
proves that for all sufficiently small positive times the supremum of
`(exp(2t) - 1) * production` over the original two-dimensional test class
is at most `3 - c*t`. This follows from the uniform bound
`3 - s*(21/100 - s/4)`, with `s = 1 - exp(-2t)`, in
[PlaneGap28.scaled_supremum_gap](Sharp/PlaneGap28All.lean).
The time cutoff can depend on `c`. The estimate implies a lower
bound of `21/50` for the limit inferior of the deficit divided by time.
The optimal first-order coefficient remains undetermined.

For the finite test above, [PlaneBlend.ten_percent](Sharp/PlaneBlend28Main.lean)
allows a fixed dilation from 1 to 1.1. The cutoff and the mesh remain
existential. A separate route uses
[PlaneBlend.sufficient](Sharp/PlaneBlend28Sharp.lean).
For standardized clouds of at most six points in the remaining window,
it suffices to bound the derivative of their mean conditional kinetic
entropy under transverse dilation at 1 by `(9/4)*s*sqrt(delta/s)`.
[PlaneBlend.rectangle_sufficient](Sharp/PlaneBlend28Rectangle.lean)
reduces that estimate to a four-term entropy difference at two strictly
positive times. Its near-zero boundary argument only needs a one-sided
increment estimate. [TiltMixed.moment_bound](Sharp/TiltMixed28Square.lean)
gives a posterior fluctuation bound retaining a mixed fourth moment.
The finite-mixture argument below handles these positive-time tests.

### The planar estimate from finite mixtures

[TiltMixed.estimate_mixture](Sharp/TiltMixed28Estimate.lean) bounds a
weighted mixed score for finite mixtures in terms of twelve scalar
statistics, including the total mass. It keeps the posterior term and
the correlation with the second coordinate. The second moments of the
labels in [cloud_labels](Sharp/TiltMixed28Labels.lean) are taken at the
terminal time. The intermediate covariance need not match those labels.

[TiltMixed.Targets.allowance](Sharp/TiltMixed28Targets.lean) and
[from_moments](Sharp/TiltMixed28Limit.lean) give a sufficient route to
the finite difference bound. Write `x = 1 - exp(-2t)` for the
running time parameter and hold the terminal ratio `y = delta/x_final`
fixed. The rate allowance is
`(17/8 + 25*x/12)*sqrt(y)`. Its average from 0 to x is at most
`(9/4)*sqrt(y)` for `x <= 3/25`. Two mean-value points and a subsequence
argument suffice. For the entropy one only has to pass the four corner
values, and the statistics may be evaluated along moving points.
[TiltMixed.sufficient](Sharp/TiltMixed28Pass.lean) states the precise
implication used below.

[Transverse28Finite](Sharp/Transverse28Finite.lean) proves invariance
of a linear law under orthogonal maps fixing the axis when the initial
law is a point mass on that axis and all transverse coefficients agree.
[AngleLaw28Wave](Sharp/AngleLaw28Wave.lean) computes the two planar
Fourier symbols, and [AngleLaw28Weak](Sharp/AngleLaw28Weak.lean)
gives a quadratic bound for the cutoff cosine generator.

### Exact moments for the planar rotation approximation

[Arc.moment_convergence](Sharp/Arc28Tree.lean) treats the actual
uniform average over all sign patterns of a finite rotation tree.
The grid is uniform in the exponential of physical time. A step of
damping v multiplies the complex rotation by
`v^2 ± i*v*sqrt(1-v^2)`. The state includes the traceless covariance
and the two clock derivatives. The endpoint damping can vary along
the sequence in the compact interval [1/2, 1].

[Arc.correct](Sharp/Arc28DriftAll.lean) checks the 56 generator
relations directly from that step. [Arc.starts](Sharp/Arc28Solution.lean)
and [Arc.equations](Sharp/Arc28EquationAll.lean) verify the polynomial
initial values and equations with exact coefficients. The convergence
argument uses [uniform local consistency](Sharp/Arc28Uniform.lean)
with fourth-moment growth and a [stability estimate](Sharp/Arc28Control.lean).
[Arc.path_control](Sharp/Arc28Score.lean) bounds the relevant quantities
on each path in the smaller time window, and
[Arc.time_expectation](Sharp/Arc28Evaluate.lean) reduces the majorant
for the squared time score to a linear combination of these moments.

[AngleLaw28Balance](Sharp/AngleLaw28Balance.lean) supplies the weak
cosine and sine equations for planar linear laws.
[AngleMix28Gaussian](Sharp/AngleMix28Gaussian.lean) proves the
conditional integration by parts formula for finite affine Gaussian
mixtures under explicit integrability hypotheses.

### Limiting bounds for the twelve planar statistics

For every fixed `0 ≤ y ≤ 3/5` and `0 < a ≤ x ≤ 3/25`,
[Arc.converges](Sharp/Arc28Moving.lean) proves the moment hypothesis of
[TiltMixed.from_moments](Sharp/TiltMixed28Limit.lean) for the finite
rotation trees. This includes varying evaluation points and subsequences.
[Arc.endMeans_eq](Sharp/Arc28Sample.lean) identifies all twelve finite
averages over signs with the corresponding expressions in the 56 moments.
[Arc.targets](Sharp/Arc28Targets.lean) verifies the limit conditions.
In particular, the corrected velocity second moments are bounded by
28/100 and 501/1000. The limiting mean of the time-score majorant is at
most 152/100 by [Arc.time_bound](Sharp/Arc28Allowance.lean), using
exact rational polynomial identities and positivity on the specified range.

[AngleLaw28Kernel](Sharp/AngleLaw28Kernel.lean) gives the Fourier formula
for each path and its uniform average. [AngleLaw28Grid](Sharp/AngleLaw28Grid.lean)
controls the physical time mesh and proves a uniform Euler estimate for a
continuous generator on a compact set of frequencies.
[AngleMix28PathDerivative](Sharp/AngleMix28PathDerivative.lean)
derives the pointwise score derivative under component identities.
[Transverse28Cancel](Sharp/Transverse28Cancel.lean) removes transverse
angular terms in the weak equation under rotational invariance.

### Differentiation of the finite rotation paths

[Arc.sample_velocities](Sharp/Arc28Transport.lean) identifies the four
derivative coordinates of every finite sign path with actual derivatives
in `x = 1 - q^2`, multiplied by `2 q^2 (1-q)`.
[Arc.smooth_sample](Sharp/Arc28Smooth.lean) proves smoothness at each
positive point of the window. [Arc.Velocities.mean_deriv](Sharp/Arc28Mean.lean)
and [Arc.Velocities.tensor](Sharp/Arc28Covar.lean) compute the derivatives
after the local change of coordinates.

[Arc.Sym.Pos.density_eq](Sharp/Arc28Density.lean) identifies the explicit
Gaussian density with a nonsingular affine image of a standard Gaussian.
[Arc.Proper.entropy_integrable](Sharp/Arc28Superpose.lean) proves
integrability of the entropy of each finite mixture.
[Arc.physical_relation](Sharp/Arc28Physical.lean) computes the entropy
correction exactly. It is independent of the transverse amplitude and
therefore cancels in its entropy difference.

[Arc.path_statistics](Sharp/Arc28Family.lean) and
[Arc.Sym.Pos.score_moments](Sharp/Arc28Gram.lean) match the mean,
covariance and derivative parameters with the five entries of the
Gaussian moment calculation. [ScoreMom28](Sharp/ScoreMom28.lean)
checks the standard Gaussian fourth moments and the squared centered
quadratic score. [AngleLaw28FourierLaw](Sharp/AngleLaw28FourierLaw.lean)
proves uniform Euler error estimates for the Fourier weak equation
given joint continuity of the generator.

### Entropy of the finite mixtures and the planar limit

[Arc.analytic_integrals](Sharp/Arc28Gaussian.lean) evaluates the Gaussian
integrals entering the moment estimate. [Arc.Slide.derivative](Sharp/Arc28Action.lean)
differentiates the entropy when the component means move linearly. The
proof translates each component to a fixed integration variable, supplies
a common integrable bound and cancels the mean score by integration by
parts. [Arc.entropy_line](Sharp/Arc28First.lean) applies the result to every
positive finite tree depth.

[Arc.physical_bv](Sharp/Arc28EnsembleBV.lean) bounds the spatial variation
independently of tree depth. Together with the second moment identity this
gives [entropy convergence under weak convergence](Sharp/Arc28Weak.lean).
[Arc.kernel_order](Sharp/Arc28OrderLaw.lean) transfers the result to either
choice of principal axis by uniqueness for the weak equation.

[Arc.planar_of_weak](Sharp/Arc28Plane.lean) deduces the planar equality from
two explicit hypotheses. The weak limit must be the physical kernel, and
the finite trees must satisfy the derivative and integrability conditions
in [FiniteCalculus](Sharp/Arc28Sharp.lean).

### Mixed derivative and one-step Fourier comparison

[Arc.integrable_terms](Sharp/Arc28Finite.lean) proves all three fixed-time
integrability statements in the finite Gaussian moment estimate. The
[posterior gradient](Sharp/Arc28Posterior.lean) has polynomial growth.
[Spatial integration by parts](Sharp/Arc28Integration.lean) therefore
applies to the posterior time score. The log density and the time score
are both quadratic in the observation. Their centered differences give
the exact coordinate derivatives, which yields [compatibility](Sharp/Arc28Compatibility.lean)
and the [pointwise time derivative](Sharp/Arc28Pointwise.lean).
[Arc.planar_of_domination](Sharp/Arc28Finite.lean) now requires a local
integrable majorant for this time derivative and the weak limit.

[Pulse.step_change](Sharp/Pulse28Symbol.lean) computes the change of an
individual Fourier wave in one discrete transition. The normalized change
extends continuously to step zero and agrees there with the physical
generator. Its norm is at most `(1 + 2 R) (1 + |v|²)` for squared
frequencies at most `R`. [Pulse.jump_expected](Sharp/Pulse28Jump.lean)
integrates the identity. [Pulse.physical_iteration](Sharp/Pulse28Physical.lean)
converts the joint continuity and time remainder tests into convergence
of the Fourier recursion for each starting point. Both tests and the connection to
the finite mixture measures are proved in the final step below.

### Sharp planar constant at all positive times

[Planar28Exact](Sharp/Planar28Exact.lean) proves both
`Landau.Velocity.Twin.bestConstant 2 = 3` and
`Landau.Paper.TwoBeamAudit.allTimes 2 = 3`. The second expression
takes the supremum in the extended nonnegative reals throughout.
For every solution in [testData](Beams/Statement.lean) and every
$t>0$, the bound is
$$
(e^{2t}-1) D(f_t) \le 3 .
$$
There is no covariance cutoff or extra moment assumption.
`Planar.weak_bound` includes normalized measure data.
For each $\varepsilon>0$ and all sufficiently small $t>0$,
`Planar.approach` supplies a smooth strictly positive admissible datum
with scaled production above $3-\varepsilon$. The datum may depend
on $t$ and $\varepsilon$.

Two arguments discharge the hypotheses of [Arc.planar_of_weak](Sharp/Arc28Plane.lean).

* [Arc.Bayes.calculus](Sharp/Arc28Done.lean) justifies differentiating the finite
  Gaussian mixtures. A local integrable bound controls the mixed derivative
  even when the branch likelihoods are small.
* [Pulse.physical_weak](Sharp/Pulse28Conclusion.lean) identifies the limit
  by characteristic functions. The [tree identity and joint continuity](Sharp/Pulse28Actual.lean),
  the [time-integrated equation](Sharp/Pulse28Equation.lean) and a
  [uniform first-order estimate](Sharp/AngleLaw28Time.lean) imply convergence
  for the physical kernel starting at each velocity. The entropy limit
  then follows from the variation and second-moment estimates above.

The all-dimensional short-time limit gives the lower bound for the uniform constant.

### Polynomial comparison at positive time

[Dual.Scheme.Valid.polynomial](Sharp/Poly28Multi.lean) compares the gradient
energy of terminal polynomials on finitely many labelled curves. It uses the full
Landau generator in the evolution equation. A mask may delete angular terms only
when the additional integral identity in [Matches](Sharp/Poly28Integrated.lean)
holds. The proof transports polynomials on finite-dimensional spaces and
completes squares before averaging.

[Dual.Scheme.Valid.price_bound](Sharp/Energy28Main.lean) gives a **conditional**
bound on the dissipation of the original moment flow. Its hypotheses include
the polynomial moment equations on each branch, integrability of exponential
weights, [Detect](Sharp/GradDense28Detect.lean), score bounds and a scalar cost
inequality. [Gradient closure](Sharp/Energy28Dense.lean) uses a single
polynomial potential for all Cartesian and angular derivatives.
[Projection](Sharp/Energy28Project.lean) removes the conditional means and
uses the variance averaged over the labels. These comparison results do not
by themselves give the sharp constant in higher dimensions.

In dimensions $d\ge 4$, [fast_cutoff_continue_weak](Sharp/FastLate28Actual.lean)
propagates the bound $d+1$ from an actual positive time $a$ with
$1-e^{-2a}\ge 4/5$ to every later time for normalized weak solutions.
The bound at $a$ is an explicit hypothesis.

### Initial laws on a line in dimension three

[Dual.Three.supported](Sharp/Beam28Weak.lean) proves
$(e^{2t}-1)D(t)\le 4$ for **every positive time** for normalized weak solutions
in dimension three whose initial velocities lie almost surely on a line
through the origin. The direction is arbitrary. The same file gives the
equivalent zero-transverse-energy form and the principal-axis version.
The initial law may have unbounded support. No density or entropy bound at
time zero is required for this statement. Positive transverse variance
remains outside this theorem.

[Dual.rich](Sharp/Beam28Rich.lean) proves the analytic hypotheses of the
polynomial comparison in every dimension $d\ge 2$. It uses the actual
[tagged moment equations](Sharp/MomentLaw28PolyLaw.lean), exponential
moments and the [Fourier test for gradient closure](Sharp/GradDense28DetectFinal.lean).
For a line in dimension three the [early comparison](Sharp/Beam28Three.lean)
ends at $1-e^{-t}=13/50$. The [late estimate](Sharp/FastLate28D3Actual.lean)
propagates the bound from $1-e^{-2t}=1131/2500$.
[The endpoints coincide](Sharp/Beam28Gate.lean). The
[finite-support reduction](Sharp/Beam28Lift.lean) preserves each diagonal
second moment, and [the change of frame](Sharp/Beam28Frame.lean) returns
to the original coordinates.

For more general initial laws, [Dual.Turn.physical](Sharp/Coupon28Actual.lean)
keeps an explicit cost for removing angular terms in the transverse block.
It requires equal transverse comparison weights and a scalar cost inequality.
[The extra cost](Sharp/Coupon28Exposure.lean) tends to zero at fixed time
and fixed weights as the least diffusivity tends to zero.
[Ray.action_rate](Sharp/Ray28Action.lean) transports the derivative with
respect to the initial label along the forced polynomial equation.

### Uniform bounds near a line in dimension three

[Dual.Three.sharp_line](Sharp/Beam28LineSharp.lean) proves that 4 is the
least uniform constant on the class of line-supported normalized weak
solutions. The lower bound uses two beams at arbitrarily small positive
times. Singular line data enter this weak class.

Let $e(\mu,w)=\int (|v|^2-(v\cdot w)^2)\,d\mu(v)$ for a unit vector $w$.
For each $a>0$ there exists $\varepsilon(a)>0$ such that
$e(\mu_0,w)\le\varepsilon(a)$ for **some** unit direction implies
$(e^{2t}-1)D(t)\le 4$ for **every** $t\ge a$.
The [weak theorem](Sharp/Vicinity28Tube.lean) and the
[original density theorem](Sharp/Vicinity28Paper.lean) use the same
quantifier order. The latter uses `testData` and `Paper.production`
directly. The proof transfers a strict inequality at line data through a
[uniform cost estimate](Sharp/Vicinity28Bound.lean) and a
[compact time interval](Sharp/Vicinity28Strip.lean), followed by the
late-time estimate.

There is also an [all-time estimate with a ratio condition](Sharp/Vicinity28Wedge.lean).
For every fixed $c>0$ a common neighborhood works when the smallest
initial diffusivity is at least $ct$. Consequently a
[hypothetical sequence of violations](Sharp/Vicinity28Needed.lean)
approaching line data has $t\to0$, scaled production tending to 4, and
transverse energy $o(t)$ in suitable directions. The directions may vary
with the data. The [uniform theorem](Sharp/Early28Complete.lean) below removes the ratio condition.

### Heat and initial-label perturbations

[Delta.estimate](Sharp/Drift28Cap.lean) bounds the physical dissipation
for a finite initial law in any dimension $d\ge 2$. The clock, scalar
heat perturbation, initial-label multiplier, weights and scalar budget
are parameters of this comparison. The statement gives its exact
hypotheses, including the cost of the initial perturbation and the sign
condition for using upper estimates on the directional information.
The time restriction $t\le 1/2$ is only needed when the multiplier of
the initial-label derivative is nonzero.

* The [quadratic response](Sharp/Response28Moments.lean) of the actual
  transition law and its [time derivative](Sharp/Response28Rate.lean)
  determine the correction to the scalar cost.
* The [polynomial estimate](Sharp/Drift28Poly.lean) passes to smooth tests
  by [continuity of the pulled-back gradients](Sharp/Drift28Pull.lean)
  and [joint approximation](Sharp/Drift28Limit.lean). The
  [entropy derivative](Sharp/Drift28Log.lean) then occurs in the
  [estimate for the physical solution](Sharp/Drift28Raw.lean).
* The [projected price](Sharp/Drift28Price.lean) retains the heat term
  in the information coefficient. Establishing a scalar budget and an
  admissible terminal price is a separate step.

In dimension four, [FastLateD4.d4_actual_continue_weak](Sharp/FastLate28MidD4.lean)
propagates a bound of 5 from any positive time $a$ satisfying
$1-e^{-2a}\ge 37/64$ to all later times. The bound at $a$ is a hypothesis.

### A three-dimensional all-time range and a short-time reduction

[FastLateD3Min.cap_all](Sharp/Middle28D3MinDiff.lean) proves the bound
$\mathrm{ScaledD}\le 4$ at **every positive time** for a three-dimensional
moment flow with $\min_i (3-T_i(0))/2\ge 1/5$. Here the $T_i(0)$ are the
initial diagonal temperatures in a principal frame. Equivalently, the
largest initial temperature is at most $13/5$.

[Delta.forcing_eq](Sharp/Residual28Force.lean) decomposes the scalar
error of the heat and label comparison. The
[comparison theorem](Sharp/Residual28Estimate.lean) only needs control
after summation against the evolving weights. In dimension three,
[the two transverse terms](Sharp/Early28Spin.lean) can be combined before
estimating them. The [terminal estimates](Sharp/Early28Slope.lean) keep
the ordinary time scale separate from the ratio of the smallest initial
diffusivity to time.

The [short-time implication](Sharp/Early28Small.lean) takes
[Early.Expansion](Sharp/Early28Uniform.lean) as an explicit premise.
This premise is [proved below](Sharp/Early28Complete.lean). For the
[resulting window](Sharp/Early28Window.lean), [Window.equivalence](Sharp/Early28Finite.lean) reduces the
unrestricted three-dimensional question to at most ten initial labels,
with time and diffusivity both bounded away from zero. The
[smooth lower witnesses](Sharp/Early28Original.lean) approach 4 inside
any prescribed positive time horizon and transverse width.

The four-dimensional [scalar comparison](Sharp/HigherBeam28HeatScalar.lean)
uses five local limits, all [verified below](Sharp/HigherBeam28HeatLimits.lean).

### Uniform short times and a neighborhood of lines in dimension three

The [moving-data estimates](Sharp/Response28SeriesLimits.lean) prove both
slopes needed by [Early.expansion](Sharp/Early28Complete.lean). They hold
also when the intermediate time divided by the terminal time tends to
zero. There are numbers $a>0$ and $\varepsilon>0$ such that every
normalized weak solution in dimension three satisfies the bound 4

- at every $0<t\le a$, for **all** initial data, and
- at every $t>0$ when some unit vector $w$ satisfies
  $\int (|v|^2-(v\cdot w)^2)\,d\mu_0(v)\le\varepsilon$.

Both thresholds are existential and independent of the solution. The
[original smooth-data theorems](Sharp/Early28Result.lean) use the
extended-real production integral. The same file proves that 4 is
optimal on each of these classes separately. In particular, the
all-time neighborhood requires no comparison of transverse energy
with time.

### A compact remaining maximum in dimension three

Write $\delta=\min_i (3-T_i(0))/2$ in principal coordinates.
The [time-dependent bound](Sharp/Middle28D3ScaleActual.lean) proves the
cap when $\delta\ge(9/4)(1-e^{-2t})$ and $0<t\le-\log(37/50)$.
[Continuation at arbitrary levels](Sharp/Slice28Above.lean) and
[the compact maximum](Sharp/Early28Maximum.lean) give an identity for
the **value** of the optimal constant. It is the maximum of 4 and the
remaining compactified scores. For some $a,b>0$ the remaining search
has at most ten labels and lies in

$$
a\le t\le-\log(37/50),\qquad
b\le\delta\le\min\{1/5,(9/4)(1-e^{-2t})\}.
$$

[The compact domain](Sharp/Early28Band.lean) includes energy at
vanishing weights. There is no velocity cutoff. [Early.reduction](Sharp/Early28Result.lean)
also proves the equivalence with the pointwise assertion on the
original smooth class. The later [three-dimensional theorem](Sharp/Spatial29Exact.lean)
bounds this maximum by 4.

### Sharp short-time bound on lines in dimension four

[The five limits](Sharp/HigherBeam28HeatLimits.lean) and the
[polynomial barriers](Sharp/Four28Short.lean) give
[Four.sharp](Sharp/Four28Local.lean). On a common interval $0<t\le a$
the optimal uniform constant for normalized weak solutions with
line-supported initial data in dimension four is 5. This conclusion
concerns exact line support and a short interval.

### An explicit positive-time bound in dimension three

For **every normalized weak solution** the upper bound 4 now holds at
all $t\ge\log(16/15)$, about 0.06454. The [same theorem for the
original smooth class](Sharp/Charge28Result.lean) uses the extended-real
production and the factor $\exp(2t)-1$.

Set $x=1-e^{-t}$ and $\delta=(3-\lambda_{\max})/2$, with $\lambda_{\max}$
the greatest initial principal temperature. At every positive time the
bound holds if

$$
\delta\le x^3 \quad\text{or}\quad \delta\ge(9/10)x-11x^2 .
$$

In particular $\delta\ge81/4400$ suffices at all times. The
[coordinate-free test](Sharp/Charge28Weak.lean) uses the initial energy
orthogonal to a unit direction. Its minimum is $2\delta$.

The [scalar comparison](Sharp/Charge28Cloud.lean) uses a heat correction,
the two transverse terms [combined before estimation](Sharp/Toll28.lean)
and a [terminal projection](Sharp/Prompt28Bound.lean). The differential
and terminal inequalities are certified over whole intervals.
[Integer digit bounds](Sharp/Digits28Calc.lean) and [four polynomial
checks](Sharp/Digits28Grid.lean) let the kernel check the signs by exact
arithmetic.

For some $a,b>0$, a strict violation of the all-time conjecture is
[equivalent](Sharp/Charge28Result.lean) to a strict violation on an
ordinary standardized probability law with at most ten atoms satisfying

$$
a<t<\log(16/15),\qquad
\max\{b,x^3\}<\delta<(9/10)x-11x^2.
$$

The [closed parameter set](Sharp/Charge28Lens.lean) also allows energy
at vanishing weights. The maximum of 4 and the scores on that compact
set is [exactly the all-time constant](Sharp/Charge28Peak.lean).
The [three-dimensional theorem](Sharp/Spatial29Exact.lean) identifies this maximum as 4.

### A necessary entropy increase for a three-dimensional violation

In the remaining region above, fix a principal axis $k$ of highest
temperature. Let $H_i(s)=\int p_{i,s}\log p_{i,s}$ where $p_{i,s}$
is the transition density at time $t$ from $v_{i,k}e_k+s v_{i,\perp}$.
The time-dependent diffusion coefficients stay fixed at those of the
initial law, even when $s$ varies. The sign convention for $H_i$ is the
negative of differential entropy.

For a finite initial law with weights $p_i$, the
[shifted estimate](Sharp/Slide28Cloud.lean) proves the cap 4 whenever
$$
\sum_i p_i H_i'(1)\le\left(\frac{1}{12x}+4\right)\delta .
$$
A [centered displacement estimate](Sharp/Slide28Step.lean) gives a
second sufficient condition involving only two evaluations per label,
$$
\sum_i p_i\{H_i(9/8)-H_i(1)\}\le\left(\frac{1}{192x}+\frac12\right)\delta .
$$

[Slide.reduction](Sharp/Slide28Reduction.lean) proves that a global
violation would yield a violating law with at most ten atoms where
both inequalities fail. Moreover, some label of that law satisfies,
with $u=|v_{i,\perp}|^2$ and a universal $A>0$,
$$
|v_{i,k}|<A,\qquad \delta^2 x<u<1024 x,\qquad
H_i(9/8)-H_i(1)>
\left(\frac{1}{768x}+\frac{3}{16}\right)u+\frac{\delta}{8}.
$$
The bound on the axial coordinate is existential and concerns that
one label. The converse in the formal equivalence retains the strict
production inequality. An entropy increase alone would not establish
a counterexample.

## A smaller three-dimensional domain and a first-moment criterion

Take $x=1-e^{-t}$ and let $\delta=(3-\lambda_{\max})/2$, where
$\lambda_{\max}$ is the largest eigenvalue of the initial covariance
in the mass-one, centered, trace-three normalization. The
[revised heat correction](Sharp/Boost28Gauge.lean) and
[polynomial inequalities](Sharp/Digits28BoostGrid.lean) give
[the upper bound 4](Sharp/Boost28Weak.lean) for every normalized weak
solution and for the original smooth class outside the open region
$$
0<x<1/39,\qquad x^3<\delta<\frac{43}{100}x-11x^2.
$$
In particular the estimate holds from $t=\log(39/38)$ on, and at
every positive time if $\delta\ge1849/440000$.
[Boost.reduction](Sharp/Boost28Result.lean) retains the exact compact
maximum and the equivalence with the smooth problem on the smaller domain.

For a unit principal eigenvector $w$ corresponding to $\lambda_{\max}$,
write $R=|v-(w\cdot v)w|$. The [all-time bound](Sharp/Half28All.lean)
also holds if $\sqrt{3}\,\mathbb E R\le 2\mathbb E R^2$.
This includes laws with $R=0$ or $R\ge\sqrt{3}/2$ almost surely.
[Half.sharp](Sharp/Half28Line.lean) gives the optimal constant 4
on the first-moment class of normalized weak solutions.
The lower bound on that class uses the line-supported beams.

The proof [preserves an extra integrable continuous statistic](Sharp/Lift28Witness.lean)
under finite reduction and [subtracts a centered Gaussian score](Sharp/Half28Response.lean)
to show $(2H_i'(1))^2\le |v_{i,\perp}|^2/x$.
The [joint reduction](Sharp/Half28Joint.lean) gives a necessary
condition for a failure on the full class. A violating law of at
most ten atoms would have to fail the two preceding entropy tests and
the first-moment test simultaneously. The same exceptional label also obeys
$$
\frac{\delta^2(1+48x)^2}{576x}<u<\frac{256x}{(1+48x)^2}.
$$
The final proof uses a different test to exclude violations throughout this window.

### A second entropy derivative test in dimension three

Keep the preceding open region and write $s=1-e^{-2t}$,
$r=\delta/x$ and $\lambda=\delta/s$. For each atom, dilate the two
transverse coordinates of its starting velocity by a factor $q$,
keeping the prescribed covariance fixed. Write $G$ for the weighted
average at $q=1$ of the derivatives of the individual kernel entropies
$\int f\log f$.

The [new clock correction](Sharp/Pivot28Data.lean) uses the initial
transverse energy. It leads to two [differential inequalities](Sharp/Digits28PivotBound.lean)
and a [polynomial comparison](Sharp/Digits28PivotGrid.lean).
[Pivot.cloud](Sharp/Pivot28Cloud.lean) proves the bound 4 whenever
$$
 G\le r/15+x(3/20+28r/5+6r^2/5)+x^2(13+7r+2r^2).
$$

[Pivot.tilt_le](Sharp/Pivot28Reduce.lean) shows that it suffices to prove
$$
 G\le (3/5+\lambda)\sqrt{s\delta}+37\delta/20+
 \sqrt{(17/10+8\lambda/5+\lambda^2)s\delta+5\lambda\delta/4}.
$$
The same file proves that this test on clouds of at most ten atoms
implies both the sharp constant 4 and the original smooth inequality.
[Pivot.Paths.control](Sharp/Pivot28Assemble.lean) proves the estimate
from three explicit scalar differential identities and bounds. The
[axial comparison](Sharp/Pivot28Path.lean) requires only a nonpositive
upper limit at zero and uses the damping term at nonnegative contacts.
The proof below constructs approximate paths and takes a limit of
their terminal derivatives.

### Closed moment equations for the three-dimensional comparison

Set $q=e^{-t/2}$, so $-q\,d/dq=2\,d/dt$. The simultaneous clock
variation has velocity $2(1-q)$ in physical time. In this paragraph
$q$ denotes the clock, independently of the dilation parameter used
above. [TriMoment.Model](Sharp/TriMoment28Model.lean) specifies the
drift, two noises and the product rule, with four times the physical
drift and twice the physical diffusion coefficients stored as
polynomials. The five independent entries of a symmetric traceless
matrix are ordered as $(11,12,13,22,23)$.

The [axial](Sharp/TriMoment28Ax.lean),
[transverse](Sharp/TriMoment28Side.lean) and
[covariance](Sharp/TriMoment28Cov.lean) instances check closure on 51,
45 and 208 monomials, respectively. Each instance also proves the
initial conditions and the exact differential equations for finite
polynomials of degree at most 90. The [polynomial checker](Sharp/Digits28UniODE.lean)
uses integer arithmetic with a proof excluding carries. The ten linear
combinations in [Ax](Sharp/Digits28UniAxHot.lean),
[Side](Sharp/Digits28UniSideCold.lean),
[Gamma](Sharp/Digits28UniCovGamma.lean),
[Cross](Sharp/Digits28UniCovCross.lean) and
[Difference](Sharp/Digits28UniCovDifference.lean) have certified bounds
throughout $76/77\le q\le 1$. The interpretation of these combinations
as matrix costs and the identification of the moments with the
physical evolution are separate proof obligations.

### Finite rotations and the ten moment bounds

At each step choose one of the two longitudinal–transverse planes and
one of two signs, all four choices equally likely. Put
$h=1-q_{i+1}/q_i$, $\rho=(1-h)^2$ and
$e=\pm\sqrt{h(2-h)(1+\rho)}$. The
[rotation rule](Sharp/TriMoment28Rotation.lean) carries a column or the
five independent entries of a traceless covariance, together with their
clock derivatives. [Grid.columns and Grid.covariances](Sharp/TriMoment28Carry.lean)
identify these derivatives path by path. The
[width parameter](Sharp/TriMoment28Root.lean) runs through
$0<s\le77/1521$, covering $s=1-e^{-2t}$ when $1-e^{-t}\le1/39$.

[Convergence](Sharp/TriMoment28Convergence.lean) uses a fourth-moment
bound and a uniform estimate of the local error. The
[finite tree](Sharp/TriMoment28Tree.lean) has the same averages as the
recursion, also when the terminal clock moves with the mesh. The
[ten polynomial statistics](Sharp/TriMoment28Input.lean) are
identified with the earlier rows by a checked sparse expansion.
For any sequence of meshes and clocks satisfying
[Approach](Sharp/TriMoment28Limit.lean), their normalized expectations
have limits with the following bounds.

| Statistics in declaration order | Upper bounds |
| --- | --- |
| [Axial, transverse, angle, direct, fourth](Sharp/TriMoment28MeanBounds.lean) | $2/5,\ 59/100,\ 5/3,\ 89/1000,\ 3$ |
| [Covariance, mixed, difference, transverse trace and its square](Sharp/TriMoment28CovBounds.lean) | $69/100,\ 31/100,\ 63/100,\ 7/4,\ 9/2$ |

[The scalar comparison](Sharp/Pivot28Half.lean) relates these constants
to the earlier budgets. Further results cover
[normalization](Sharp/TriGauss28Normalize.lean), [Gaussian moments](Sharp/TriGauss28Moments.lean),
[the derivative of a Gaussian with moving mean and covariance](Sharp/TriSpeed28Path.lean)
and [differentiation of finite mixtures under analytic hypotheses](Sharp/TriBayes28Differential.lean).
These estimates enter the entropy paths through the
[Gaussian derivative](Sharp/TriEntropy28Differential.lean) and the
[four moment bounds](Sharp/TriGauss28PosteriorMixedMomentRecord.lean).

### Finite estimates on compact intervals of positive width

The [matrix representation](Sharp/TriMoment28Word.lean) gives a
deterministic [covariance bound](Sharp/TriMoment28Range.lean) for every
path. The two prescribed transverse temperatures may be unequal.
For $|\eta|\le\delta/2$ the [change in covariance](Sharp/TriMoment28Restore.lean)
lies between $-(\delta/3)\Sigma$ and $(\delta/3)\Sigma$. Here $\Sigma$
is the conditional covariance for the pure rank-one prescription.
[Positive definiteness](Sharp/TriMoment28Blend.lean) holds along the
entire interpolation at positive time.

The ten polynomial tests now have an additional margin of $(1-q)/200$
in the limit. [Ready](Sharp/TriMoment28Ready.lean) expresses the bounds
on the finite tree in terms of the rescaled means, corrected covariance
velocities and the precision bound. For each $0<a\le b\le77/1521$,
all sufficiently fine meshes satisfy the ten bounds with the original
constants simultaneously for every $s\in[a,b]$. The proof uses the
[exact signed trace](Sharp/TriMoment28RawCosts.lean) and the
[mean costs](Sharp/TriMoment28PriceCols.lean).

A separate sign at each step produces a sum of angles with variance at
most $t$. The [discrete integration by parts estimate](Sharp/TriMoment28Stein.lean)
has error at most $2C\sqrt{2/N}$ times this variance for a test with
Taylor remainder bounded by $C|u-v|^2$. For arbitrary transverse
directions, [axial fourth moments](Sharp/TriMoment28PolesFour.lean)
and [transverse displacement moments](Sharp/TriMoment28Swing.lean)
follow from finite recursions. No continuous rotation invariance is
assumed for the four-point step.

[Pivot.test_of_finite](Sharp/Pivot28FinitePaths.lean) reduces the
remaining entropy estimate to approximate paths with vanishing errors
and convergence of the terminal entropy derivatives. Bounds for
[Gaussian posterior fluctuations](Sharp/TriGauss28Posterior.lean)
and [matrix costs](Sharp/TriSpeed28Cost.lean) support this comparison.
The [limit theorem](Sharp/TriEntropy28Time.lean) identifies the
terminal derivative with the physical one.

### Mean and covariance paths on the finite three-dimensional tree

The signed plane choices have two useful exact symmetries. A
[coordinate reflection and exchange](Sharp/TriMoment28Instances.lean)
give the [mixed cost estimate](Sharp/TriMoment28Pricing.lean) for every
transverse direction. A [single finite probability space](Sharp/TriMoment28Deck.lean)
carries the plane choices and the additional transverse angles. It also
gives the [fourth moment bound](Sharp/TriMoment28Sample.lean)
$56(sL_z)^2$ after centering by $q^3 z$, where $L_z=|z|^2/2$.

The [mean derivatives](Sharp/TriMoment28MotionPath.lean) and
[covariance derivatives](Sharp/TriMoment28QPath.lean) use the same
width parameter. With the diagonal change of coordinates, the
[corrected Gaussian score](Sharp/TriMoment28Align.lean) has the usual
linear and centered quadratic terms. The [averaged costs](Sharp/TriMoment28Tariff.lean)
bound both terms for the first path. The [physical mean](Sharp/TriMoment28Launch.lean)
is affine in the transverse dilation after rescaling and translation.

The [slope limit](Sharp/Pivot28Support.lean) is conditional on local
pointwise convergence and a uniform quadratic support. These two
inputs are used to pass from the finite tree to the physical kernel.

### Entropy slopes and the three-dimensional rotation step

For finite Gaussian mixtures the [quadratic lower support](Sharp/TriEntropy28Support.lean)
controls the transverse dilation at one, including mixtures with zero
prior weights. The [change of variables](Sharp/TriEntropy28Transfer.lean)
and [uniform support on the tree](Sharp/TriEntropy28Uniform.lean)
allow [passage to the limiting derivative](Sharp/TriEntropy28Weak.lean)
provided the individual kernels converge against compactly supported
continuous tests. The [covariance costs](Sharp/TriEntropy28Mixed.lean)
also cover the unequal transverse temperatures.

The [signed Fourier step](Sharp/TriPulse28Step.lean) uses two choices
of longitudinal plane and an independent transverse sign.
[The zero-step symbol](Sharp/TriPulse28Symbol.lean) is twice the
physical generator on the corresponding plane wave, since the
physical time increment is $-2\log(1-h)$. The [integrated identity](Sharp/TriPulse28Jump.lean)
holds for every finite measure. These statements alone do not
establish the kernel limit or the sharp positive-time estimate in
dimension three.

### From finite rotations to a derivative of entropy in dimension three

A [uniform one-step estimate](Sharp/TriPulse28Uniform.lean) and a
[contractive iteration](Sharp/TriPulse28Iterate.lean) control the accumulated
error on every bounded set of frequencies. The [characteristic function
of the Gaussian mixture](Sharp/TriPulse28Mixture.lean) includes the
transverse temperature difference. The [limiting derivative](Sharp/TriPulse28Limit.lean)
uses an explicit time expansion of the true tagged law.

The [reordered cloud](Sharp/TriEntropy28Cloud.lean) keeps the original
label weights and needs only averaged second moments. For the auxiliary
[starting estimate](Sharp/TriEntropy28Initial.lean) the prescribed
temperatures can differ from the moments of those labels. One chooses
the starting width before refining the tree.
The [reduction to three paths](Sharp/TriEntropy28Profile.lean) is conditional
on both the uniform time expansion and the finite path estimates.

### Reflected score and the three-dimensional comparison paths

For a first-order test of a finite Gaussian mixture, let $p$ be the
gradient of the log density and let $S$ be the negative score in a
component. The conditional mean of $S$ given the observation is $-p$.
Thus $2p+S$ and $S$ have the same second moment. The
[reflection estimate](Sharp/TriEntropy28Isometry.lean) bounds the
square of **twice** the score pairing. It applies to each coordinate
and to the full [transverse block](Sharp/TriEntropy28Blocks.lean),
without any nonzero lower bound on the test velocity.

The [three finite paths](Sharp/TriEntropy28Motion.lean) fit together
at [their actual endpoints](Sharp/TriEntropy28Join.lean).
The [starting comparison](Sharp/TriEntropy28Warm.lean) allows the
running angle and the scaled terminal angle to differ. The
[direct estimates](Sharp/TriEntropy28Direct.lean) bound both the
centered transverse contribution and the direct longitudinal motions.
The [finite angular identity with an error bound](Sharp/TriEntropy28Frozen.lean)
uses a Taylor estimate with the observed score held fixed. The
[remaining steps in the comparison](Sharp/TriEntropy28Links.lean)
include differential bounds along the paths.

### Three-dimensional reduction to finite Gaussian calculus

The [uniform first-order expansion for a logarithmic time step](Sharp/TriLaw28Log.lean) for the
characteristic function gives [convergence of the finite profiles](Sharp/TriEntropy28Time.lean)
to the transverse dilation derivative for actual initial clouds in
the residual window. The [strict endpoint used for differentiation](Sharp/TriEntropy28Combine.lean)
follows from the window inequalities.

The [conditional reduction](Sharp/TriEntropy28Conclusion.lean) gives
the original equality in dimension three from three explicit inputs:
a [derivative formula for Gaussian mixtures](Sharp/TriEntropy28Frame.lean),
[four moment estimates](Sharp/TriEntropy28Inputs.lean), and
[a uniform Taylor estimate for a single Gaussian](Sharp/TriEntropy28Taylor.lean).
The [bounds for the Taylor test](Sharp/TriEntropy28Select.lean)
are uniform on each closed interval away from zero.
The [Gaussian envelope](Sharp/TriEntropy28Envelope.lean) uses only
bounds on the mean, covariance and inverse covariance.
All three inputs are established below.

### Two heat coefficients in the positive-time comparison

The [evolution of a diagonal second derivative](Sharp/Aniso29MovingHeat.lean)
allows the distinguished axis and its orthogonal complement to have
different time-dependent coefficients. The
[angular square estimate](Sharp/SplitHeat29Boxes.lean) and a
[weak integration by parts bound](Sharp/SplitHeat29Charge.lean)
control the extra divergence term. The estimate passes through
[backward polynomial tests](Sharp/SplitHeat29Poly.lean) to
[the actual point kernels of a finite cloud](Sharp/SplitHeat29Smooth.lean).

In [the terminal comparison](Sharp/SplitHeat29End.lean),
`Profile.Terminal.upper` gives an upper bound for the physical
dissipation with an initial-label variation. For zero variation
and matched weights, `Profile.Terminal.matched` eliminates all
terminal directional information terms. The
[scalar rate identity on a line](Sharp/SplitHeat29Beam.lean)
and the [integral estimate for a first-order model](Sharp/SplitHeat29Margin.lean)
are separate calculations. The latter holds throughout
$0\le j\le 1/2$, where $j$ represents $1/(d-1)$.
The [short-time theorem on lines](Sharp/SplitHeat29LineSharp.lean)
uses both calculations and a uniform estimate for the rescaled rates.

### Sharp constant at all positive times in dimension three

[Spatial29Exact](Sharp/Spatial29Exact.lean) proves
`Landau.Velocity.Twin.bestConstant 3 = 4` and
`Landau.Paper.TwoBeamAudit.allTimes 3 = 4`. The entry points in
`Landau.Sharp.Spatial` separate the following statements.

* `weak_bound` gives the upper bound for every normalized weak solution
  at every positive time, including solutions with singular initial data.
* `bound` gives the inequality for the original `testData` class with
  the entropy production in extended nonnegative reals.
* `approach` produces a smooth admissible witness within any prescribed
  positive error of 4 at each sufficiently small positive time.
  This proves optimality of the uniform constant. The theorem does
  not assert equality of the fixed-time supremum with 4 at every time.
* `sharp` and `exact_value` give the equalities for the real and
  extended-real suprema, respectively.

In the remaining near-line region the proof controls a derivative of
the entropy under transverse dilation of the initial labels. It uses
[convergence for the actual law](Sharp/TriEntropy28Time.lean) and
three finite Gaussian estimates. A [change of variables](Sharp/TriEntropy28Change.lean)
and the [moving frame](Sharp/TriEntropy28Moving.lean) give the
[derivative of the score pairing](Sharp/TriEntropy28Differential.lean).
The [posterior moment bounds](Sharp/TriGauss28PosteriorMixedMomentRecord.lean)
control the covariance terms. For the angular test, the
[first derivative](Sharp/TriEntropy28TaylorAngularDerivative.lean)
equals a [differentiable Gaussian integral](Sharp/TriEntropy28TaylorSlopeValue.lean).
An integrable bound for its derivative gives the
[uniform second-order remainder](Sharp/TriEntropy28TaylorFinal.lean).

[TriEntropy28Smooth](Sharp/TriEntropy28Smooth.lean) applies these
estimates to arbitrary finite clouds. The residual window is a case
in the proof. Neither its time cutoff nor a covariance restriction
appears among the hypotheses of the final upper bound.

### A comparison retaining transverse rotations

The [comparison for finite clouds](Sharp/SplitHeat29OrbitComparison.lean)
uses the physical factor $2X(t)=e^{2t}-1$. It applies in all dimensions
$d\ge 2$ with a maximal principal axis $k$ and a pair of heat coefficients.
The proof [commutes the transverse rotations with the generator](Sharp/Aniso29Rotate.lean),
[uses the actual quadratic forcing](Sharp/Aniso29Ready.lean),
and [bounds the extra mixed term](Sharp/SplitHeat29OrbitCharge.lean)
by a weighted sum of directional information. The
[transport along the true laws](Sharp/SplitHeat29OrbitPhysical.lean)
requires a scalar differential inequality only in the open time interval.
A [new completion of squares](Sharp/SplitHeat29OrbitProjection.lean)
changes both terminal coefficients.

The [endpoint estimate](Sharp/SplitHeat29OrbitEnd.lean) retains the
derivative of the entropy under transverse dilation of the initial labels
and the angular Fisher information of the terminal kernels. The
[initial value of the potential](Sharp/SplitHeat29OrbitPotential.lean)
agrees with the initial cost even for zero variance in individual directions.
The comparison theorem does not estimate the combined endpoint remainder.
Proving the sharp bound by this route requires a bound for that remainder
and a scalar comparison on the whole time range of interest.

### Sharp short-time bound for line-supported laws in all dimensions

[BeamModel.sharp](Sharp/SplitHeat29LineSharp.lean) proves that for every
fixed dimension $d\ge 2$ there is a time $a_d>0$ such that the least
uniform bound on $(e^{2t}-1)D(t)$ for $0<t\le a_d$ is $d+1$ for
normalized weak solutions whose initial law is supported on a line.
The line may be arbitrary. The same time interval works for every
initial law in this class. The two-beam example approaches the bound
at arbitrarily small positive times.

The [weak-solution reduction](Sharp/SplitHeat29LineWeak.lean) uses only
the diagonal second moments to preserve the line constraint in the
finite reduction. In dimensions at least three, the
[two heat profiles](Sharp/SplitHeat29LineDesign.lean) and the
[rescaling identity](Sharp/SplitHeat29LineRescaling.lean) give a
[limit along moving times](Sharp/SplitHeat29LineObjective.lean), including
both endpoints of the interval of time ratios. The
[uniform estimate](Sharp/SplitHeat29LineUniform.lean) then constructs
a comparison on the entire short interval. Dimension two follows from
the planar all-time bound. The next calculation gives an explicit time interval and allows
positive transverse variance on compact subintervals.

### Explicit time interval for lines and stability on compact time intervals

Let $S(t)=1-\exp(-2t)$ and $d\ge4$. For every normalized weak solution
whose initial law is supported on a line, [Rectangle.line](Sharp/SplitHeat29RectangleWeak.lean)
proves

$$
 (e^{2t}-1)D(t)+S(t)/25\le d+1,\qquad 0<t\le 1/5 .
$$

For each $0<a\le 1/5$ there exists $\varepsilon>0$ such that the
[same bound with $S(t)/50$](Sharp/Peak29FixedBand.lean) holds throughout
$[a,1/5]$ whenever some unit vector $w$ satisfies
$\int(|v|^2-(v\cdot w)^2)\,d\mu_0(v)\le\varepsilon$.
The next theorem removes the dependence on $a$. The compactness argument uses
[approximation at exactly fixed covariance](Sharp/Peak29FixedApprox.lean)
even at a boundary point with some zero masses. Thus the limiting
[line estimate](Sharp/Peak29FixedLine.lean) also covers energy in labels
whose probabilities tend to zero.

The proof uses a [thermal comparison](Sharp/SplitHeat29RectangleThermal.lean)
and a [directional information bound](Sharp/SplitHeat29RectangleInformation.lean).
After normalizing the two heat shifts, the adjoint parameter lies between
[two explicit endpoints](Sharp/SplitHeat29RectangleWeights.lean).
A [quadratic identity](Sharp/Pack29Mix.lean) interpolates their
[polynomial inequalities](Sharp/Pack29Certificate.lean). A general
[integer sign test](Sharp/Pack29Rectangle.lean) proves the signs on
closed boxes. The actual integer equalities use kernel reduction.
Finally [the trial](Sharp/SplitHeat29RectangleTrial.lean) transfers the
estimates to the time-dependent comparison. No finite sampling of real
parameters enters the argument.

### Sharp initial interval for all data in every dimension

In each dimension $d\ge 2$ there exists $a_d>0$ such that, for **every**
$0<b\le a_d$, the supremum over the original smooth positive class and
$0<t\le b$ is exactly $d+1$. The [theorem and physical bound](Sharp/SplitHeat29TangentExact.lean)
are `Dual.SplitHeat.Tangent.sharp` and `physical_bound`. The upper bound
also holds for normalized weak solutions with arbitrary initial measures.
The time threshold is independent of the solution. The proof gives no
explicit value for the full threshold.

In dimensions $d\ge3$, [the stability estimate](Sharp/SplitHeat29TangentExact.lean)
also supplies $a,\varepsilon>0$ depending only on the dimension. For
each admissible solution there is a unit vector $w$, fixed over the whole
time interval, such that for $0<t\le a$,

$$
(e^{2t}-1)D(t)+\frac{t}{4}
 +\min\left\{\varepsilon,\,
 \frac{\int(|v|^2-(v\cdot w)^2)\,d\mu_0(v)}{32(d-1)t}\right\}
 \le d+1 .
$$

Consequently a deficit of order $t$ forces the mean squared distance
to a line to be of order at most $t^2$. The [defect theorem](Sharp/SplitHeat29TangentExact.lean)
gives an explicit one-sided inequality. The proof combines a
[comparison for finite clouds](Sharp/SplitHeat29TangentCloud.lean),
[control of the angular Fisher information](Sharp/Spin29UniformClose.lean)
and a [transfer to weak solutions](Sharp/SplitHeat29TangentGap.lean).

In dimensions $d\ge4$ the [combined bound](Sharp/Peak29FixedCombined.lean)
also makes the preceding $S(t)/50$ improvement valid on $0<t\le1/5$
for a single positive transverse width depending only on $d$.
On every smaller positive width and horizon in this range,
`Peak.Fixed.optimal` proves that the sharp uniform constant for the
original class is $d+1$. The [lower witnesses](Sharp/Peak29FixedApproach.lean)
belong to that class.

### A dimension-independent interval for arbitrary data

For all $d\ge2$ and $1/10\le 1-e^{-2t}\le1/3$ the unrestricted
fixed-time supremum satisfies $\operatorname{scaledSupremum}(d,t)\le d+1$.
The [statements in the original variables](Sharp/SplitHeat29BandExact.lean)
are `Dual.SplitHeat.Band.fixed`, `all_weak`, `physical_bound` and `middle`.
In particular the interval includes $\tfrac12\log(10/9)\le t\le1/5$.
Both endpoints are included. This bound makes no claim of equality
at a fixed time.

In dimensions at least four, the [reduction to finite clouds](Sharp/SplitHeat29BandWeak.lean)
preserves all the principal second moments. For a cloud with small
minimum diffusivity the proof [centers the transverse rotations](Sharp/Turn29CenterPhysical.lean)
using the actual initial labels. The [integrated estimate](Sharp/SplitHeat29BandCloud.lean)
uses a [differential inequality](Sharp/SplitHeat29BandRun.lean)
and a [terminal projection](Sharp/SplitHeat29BandCold.lean).
The [scalar comparison](Sharp/SplitHeat29BandSweep.lean) uses exact
polynomial inequalities on a closed parameter region and treats zero
transverse energy within the same argument. Larger diffusivities are
covered by the [moving temperature bound](Sharp/RampEarly.lean).

### A transverse energy criterion at short times

For $d\ge 2$ write $y=1-e^{-2t}$ and let $E(w)$ denote the initial
mean squared distance from the line through a unit vector $w$.
For $0<y\le1/3$ the upper bound $d+1$ holds if
$8E(w)\ge d\,y(1-10y)$ for every unit $w$. In particular, $E(w)\ge d/320$
for every unit $w$ suffices throughout this interval. This follows
by maximizing the quadratic at $y=1/20$.

[Wing.all_weak and Wing.physical_bound](Sharp/SplitHeat29WingExact.lean)
apply to normalized weak solutions and to the original smooth data,
respectively. For $d\ge4$, [Wing.failure](Sharp/SplitHeat29WingExact.lean)
combines this estimate with the strict improvement near a line. A violation
at $0<t\le1/5$ requires $0<y<1/10$ and **one** direction satisfying
$b_d<E(w)<d\,y(1-10y)/8\le d/320$, where $b_d>0$ is independent of
the solution. The proof does not show that this interval is empty.

The [hot heat coefficient](Sharp/SplitHeat29WingScheme.lean) uses
both the minimum initial diffusivity and the running clock. The
[scalar estimate](Sharp/SplitHeat29WingSweep.lean) and
[terminal comparison](Sharp/SplitHeat29WingFinish.lean) use
[five polynomial certificates](Sharp/Pack29WingCert.lean). The
[passage to arbitrary weak data](Sharp/SplitHeat29WingWeak.lean)
preserves the initial principal moments.

### All initial laws from a common positive time onward

Set $y=1-e^{-2t}$. For **every $d\ge2$ and every $t\ge\log(10/9)/2$**,
the full scaled supremum is at most $d+1$. No restriction on the
initial temperature eigenvalues is needed. [Arc.fixed, Arc.all_weak,
Arc.physical_bound and Arc.late](Sharp/SplitHeat29ArcExact.lean)
give the fixed-time, normalized weak, original extended-real and
physical-time statements.

For $d\ge4$, write $\delta=(d-T_{\max})/(d-1)$ with $T_{\max}$ the
largest initial temperature eigenvalue. For $\delta\le1/4$ and
$1/3\le y\le1/2$ the stronger upper bound $d+19/20$ follows from
[Cool.full_flow](Sharp/SplitHeat29CoolCloud.lean) in principal axes.
The [centered rotation estimate](Sharp/Turn29CoolingDirect.lean)
keeps the exponential decay inside the integral. The
[running and terminal inequalities](Sharp/Pack29CoolCert.lean)
are polynomial sign certificates. The other branch and the later
times use a [sharper differential inequality](Sharp/Tight29SliceCost.lean).
It retains angular dissipation when the regularized value is high.
[Comparison on excursions](Sharp/Spread29Continue.lean) permits a
time-dependent source that can change sign. [Arc.full_flow](Sharp/SplitHeat29ArcFull.lean)
joins the intervals and both initial-temperature regimes.

[Arc.parabola, Arc.near and Arc.far](Sharp/SplitHeat29ArcFinal.lean)
apply at every positive time. In particular, a violation in $d\ge4$
requires a unit direction $w$ and a dimension-dependent $b_d>0$ with

$$
\frac{8b_d}{d}<y<\frac1{10}-\frac{8b_d}{d},\qquad
 b_d<E(w)<\frac{d}{320},\qquad 8E(w)<d\,y(1-10y).
$$

Here $E(w)$ is the initial mean squared distance from the line through
$w$. [Arc.original_iff](Sharp/SplitHeat29ArcFinal.lean) reduces equality
for the original extended-real supremum to tests in this remaining
region with at most $1+d+d(d+1)/2$ atoms. The weights, positions and
times still vary continuously. The proof gives existence of a positive
$b_d$. The subsequent estimates treat the region inside these cutoffs.

### A signed moment estimate for the short-time problem

For a finite initial cloud with diagonal covariance, choose a hottest
axis $k$ and write $z$ for the projection of an initial point onto its
orthogonal complement. For the law $\nu_s$ from that point with the
prescribed coefficients of the entire cloud, define $W_0=0$ and

$$
\frac{d}{ds}W_s(f)=W_s(L_s f)+
\frac1{d-1}\sum_{i\ne k}z_i \int R_{ik}f\,d\nu_s,
\qquad R_{ik}=x_i\partial_k-x_k\partial_i.
$$

[Hot.construct](Sharp/Lift29HotGlue.lean) solves these equations for
all polynomials at once. [Hot.model](Sharp/Lift29HotModel.lean)
also bounds the second moment and constructs a continuous functional
on $L^2$ at the terminal time. [Hot.laws](Sharp/Lift29HotActual.lean)
applies this to each actual tagged law. The [uniqueness theorem](Sharp/Lift29HotUnique.lean)
makes the value on the axial score independent of all extensions
chosen in the construction.

Let $P$ be twice the cloud average of $W_t(\partial_k\log f_t)$,
where each score is taken for its own tagged density. Write
$\delta=(d-T_{\max})/(d-1)$, $K=t e^{-2t}\delta$, and let $I,V$ be the
averages of the tagged axial Fisher informations and variances.
[Hot.projected](Sharp/Lift29HotPaid.lean) proves, for every real $a$,

$$
aP\le I+\tfrac12 a^2t\delta-\frac{(1+aK)^2}{V}.
$$

[Hot.matched](Sharp/Lift29HotSigned.lean) gives a bound on the
dissipation of the **whole mixture** using $P$, an explicit cost and
an extra terminal subtraction. It assumes a valid comparison profile
and a scalar running estimate. The signed moment equations and their
realization are proved internally. This result alone does not bound the
full supremum in the remaining region for $d\ge4$.

### An explicit short-time region around a line

Let $y=1-e^{-2t}$, and let $E(v)$ be the initial mean squared distance
to the line through a unit vector $v$, in the normalized coordinates.
For $d\ge4$, [Flame.tube](Sharp/SplitHeat29FlameWeak.lean) proves the
upper bound $d+1$ whenever **some** such direction satisfies
$8E(v)\le d y^3$. This includes singular normalized weak initial laws
and requires no bound on higher moments. The direction need not be
a covariance eigenvector.

Conversely [Arc.parabola](Sharp/SplitHeat29ArcFinal.lean) applies when
$8E(v)\ge d y(1-10y)$ in **every** unit direction. Consequently the
full scaled supremum is at most $d+1$ for **all** $d\ge2$ whenever
$10y+y^2\ge1$, equivalently $y\ge\sqrt{26}-5$.
[Flame.fixed, Flame.after_root, Flame.physical_bound and
Flame.physical_tube](Sharp/SplitHeat29FlameExact.lean) include the
fixed-time and original extended-real statements.

For the finite cloud proof, write $w=(d-T_{\max})/(dy)$.
When $0<y\le1/10$ and $0\le8w\le1$,
[Flame.excess](Sharp/SplitHeat29FlameCloud.lean) bounds the scaled
production by
$$
d+1+P-\left(\frac y4+\frac{2w}5\right),
$$
where $P$ is the unique signed pairing defined in [the signed moment construction](Sharp/Lift29HotSigned.lean).
The [five polynomial tests](Sharp/Pack29FlameCert.lean) certify the
[running estimate](Sharp/SplitHeat29FlameRun.lean) and
[terminal comparison](Sharp/SplitHeat29FlameFinish.lean).
The [signed estimate](Sharp/SplitHeat29FlameTube.lean) gives
$P\le y/4+2w/5$ for $8w\le y^2$.

[Flame.original_iff](Sharp/SplitHeat29FlameReduction.lean) further
restricts the finite tests to $y^2<8w<1-10y$ and
$P>y/4+2w/5$ within the region of Arc. In particular, by
[Flame.criterion](Sharp/SplitHeat29FlameCriteria.lean), it would
suffice throughout the open strip to prove
$$
P\le \tfrac{11}{6}y\sqrt w+\tfrac35\sqrt y\,w+
            \tfrac52 y w\sqrt w.
$$
The [scalar comparison](Sharp/SplitHeat29FlameEnvelope.lean) and
[three cost estimates under explicit hypotheses](Sharp/SplitHeat29FlameTriple.lean)
are proved. The later cost estimates control the physical signed pairing throughout the strip.

### Comparing signed score integrals in arbitrary dimension

For a finite Gaussian mixture with means $Y_i$, positive definite
covariances $C_i$ and fixed weights, let $H_i$ be a scalar attached
to each component. Write $A$ for the average of $H_i\partial_k\log f(X)$
when $f$ is the mixture density and $X$ is drawn from component $i$.
The [moving frame derivative](Sharp/Sway29Differential.lean) and
[axial estimate](Sharp/Sway29Square.lean) give
$$
(A'+M_k A)^2 \le 2cL\,\mathcal I
$$
for [smooth paths satisfying the stated bounds](Sharp/Sway29Track.lean).
Here $M$ is a diagonal frame, $(C_i^{-1})_{kk}\le c$, and the second
and fourth moments of the motion $H$ are at most $L$ and $3L^2$.
For $V=Y'-MY$ and $D=C'-MC-CM$, the cost $\mathcal I$ averages
$V^T C^{-1}V+\tfrac12\operatorname{tr}((D C^{-1})^2)$.
[Aggregation](Sharp/Sway29Aggregate.lean) uses the mean of $L$ over
initial labels. The fourth moment condition is imposed on the auxiliary
motion conditional on each label.

[Two successive comparisons](Sharp/Sway29Route.lean) give a bound
that persists under [vanishing errors](Sharp/Sway29Approx.lean).
The [scale estimates](Sharp/Vista29Scale.lean), [two predictors](Sharp/Vista29Predict.lean),
[orientation cost](Sharp/Vista29Label.lean) and
[aggregation over the given cloud](Sharp/Vista29Entrance.lean)
supply the scalar inequalities used by this criterion.

[Vista.of_comparisons](Sharp/Vista29Assembly.lean) is **conditional**.
For each cloud in the remaining strip and every positive tolerance
it requires finite paths satisfying the initial and terminal score
comparisons, inverse covariance bounds and moment and cost estimates.
In particular the limiting costs on the two paths are bounded by
$5/4$ and $3\delta^2/2$, where $\delta$ is the minimum initial
diffusivity. Constructing these approximations for the physical law
remains open in this proof.

### Recovering the physical signed observable from polynomial moments

[Chime.physical](Sharp/Chime29Physical.lean) identifies the limit of the
signed score averages of finite Gaussian mixtures with the actual
$\mathrm{Hot.payment}$ at a positive time. The number of components may
vary with the approximation index. For each initial label the
[endpoint conditions](Sharp/Chime29Endpoint.lean) ask for convergence
against all polynomials, both for the ordinary law and for the law
weighted by the scalar motion. They also require uniform bounds on
all diagonal entries of the component precisions and on the second
moment of that motion. The target signed functional is twice the
solution of the [signed moment equation](Sharp/Lift29HotSigned.lean).

The [weak convergence proof](Sharp/Chime29Pass.lean) uses tails of the
target tagged law. [Directional finite differences](Sharp/Glide29Difference.lean)
and [clipping](Sharp/Glide29Upper.lean) transfer estimates to the
[observed scores](Sharp/Glide29Observed.lean) without a uniform positive
lower bound on the mixture densities. [Restoring the physical variables](Sharp/Chime29Restore.lean)
also accounts for the change in the scalar motion.

[Vista.of_sequences](Sharp/Vista29Sequence.lean) is a **sufficient
condition** for the higher-dimensional result. In addition to the
polynomial limits it requires [controlled finite comparisons](Sharp/Chime29Trial.lean),
including the initial estimate, on the remaining strip. It does not
prove that such sequences exist.

### From local moment errors to the terminal comparison

[March.converge](Sharp/March29Converge.lean) controls variable-step
approximations of a linear evolution. It uses continuity at time zero
and a [reversed time interval](Sharp/March29Step.lean) to apply the
mean value theorem at positive times. On the finite-dimensional space
of pairs of polynomial tests the [joint generator](Sharp/March29Operator.lean)
has the off-diagonal term $4\,\mathrm{twist}/(d-1)$ because the
second readout tracks twice the signed functional.
[March.Scheme.moments](Sharp/March29Moments.lean) derives both polynomial
limits from the [two local residual bounds](Sharp/March29Scheme.lean).
[March.Delivers.endpoint](Sharp/March29Delivers.lean) passes these
limits to the score comparison. The resulting
[mesh criterion](Sharp/Vista29Meshes.lean) still requires the construction
of the controlled tracks and verification of the local errors.

Two estimates for that construction are independent of the mesh
criterion. For a fixed label, [independent random signs](Sharp/Coins29Moments.lean)
give the [second and fourth motion moments](Sharp/Coins29Path.lean) on
an arbitrary finite grid with fixed transverse lengths. For two finite
mixtures $f,g$ of centered one-dimensional Gaussians with the same
probability weights $p_i$ and standard deviations
$\sigma_i,\tau_i\ge\sqrt c>0$, the
[scale interpolation bound](Sharp/Veil29FiniteMixtureBound.lean) is
$$
\int f(x) \left(\partial_x\log f(x)-\partial_x\log g(x)\right)^2\,dx
\le \frac{423}{32c^2}\sum_i p_i(\tau_i-\sigma_i)^2 .
$$
The theorem named `scaleMixture_score_energy_le_423` gives this estimate.
The original `scaleMixture_score_energy_le` follows by rounding up to $40/3$.
The [posterior formula](Sharp/Veil29MixtureDefinitions.lean) defines
the two scores in this estimate. The proof integrates the derivative
of their [difference weighted by the square root of the density](Sharp/Veil29MixturePathEndpoint.lean).

### Covariance bounds for the second comparison

For the [specified step variances](Sharp/Trace29PhysicalTrace.lean),
write $Q$ for the sum of their orthogonal conjugates and $A$ for
the derivative of this sum in the interpolation parameter. The
[rotated mixture estimate](Sharp/Trace29PhysicalFisher.lean) gives
$$
\operatorname{tr}(A Q^{-1} A Q^{-1}) \le 3\varepsilon^2
$$
when the perturbation has Euclidean norm at most $\varepsilon$,
the stepwise inequalities $\lvert l_i a_b\rvert\le\varepsilon v_{ib}$
hold, and the stated sign, trace and size conditions are satisfied.
The [Schur complement argument](Sharp/Trace29Schur.lean) allows the
rotations to differ between increments.

Separately, on $d\ge4$, $0<y=1-e^{-2t}\le1/10$, $0\le\delta\le y$,
the [pathwise lower bound](Sharp/Trace29PhysicalPathPrecision.lean)
is $Q\ge(39/40)(1+1/(d-1))y^2 I$ under the indicated assumptions
on the weights and anisotropy, with $j=1/(d-1)$.
[Rescaling](Sharp/Trace29SwayBridge.lean) supplies the inverse entry
bound used in [Sway](Sharp/Trace29SwayPhysical.lean) for any such
family with the required regularity and motion moments. These
estimates do not construct the full comparison paths.

### Uniform expansions at possibly singular starting points

[Seed.Wick](Sharp/Seed29Wick.lean) expresses the Gaussian integration
by parts rule on polynomials. It holds for a point mass and for
[a Gaussian with positive definite covariance](Sharp/Seed29Gaussian.lean).
For any polynomial test, [Seed.exists_rep](Sharp/Seed29Rep.lean) gives
a smooth representative in the entries of the mean and covariance.
Its derivative for $\dot m=A m$ and
$\dot Q=AQ+QA^T+2\operatorname{diag}(a)$ is the expectation of the
[linear drift and diagonal diffusion generator](Sharp/Seed29Generator.lean).
The [segment estimates](Sharp/Seed29Control.lean) control the cubic
Taylor remainder and the changes of the first two generator iterates
on bounded sets. No uniform positive lower bound on the eigenvalues is
needed for these estimates. [Finite mixtures](Sharp/Seed29Mixture.lean)
recover the ordinary and signed polynomial integrals of the endpoint
packet under the respective hypotheses.

### Finite rotations recover the signed physical score

[Flux.payment](Sharp/Flux29Payment.lean) proves, for every fixed
finite cloud with standard initial law, $d\ge2$, $T>0$ and coordinate
$k$, convergence of the weighted Gaussian mixture actions to the
actual payment $\mathcal P$ in the short-time estimate. It applies
to every sequence of strictly increasing grids whose maximum
step tends to zero. The [uniform grid](Sharp/Flux29Even.lean) is
an explicit choice. [Flux.uniform](Sharp/Flux29Uniform.lean)
makes the convergence uniform over all sufficiently fine grids for
this fixed input.

On an interval $[s,s+h]$ choose an ordered coordinate pair and a
vector of independent signs. Apply the corresponding
[cold and hot rotations](Sharp/Roll29Average.lean), contract by
$e^{-h}$ and add a centered Gaussian with diagonal variance
$$
1-e^{-2h}+(M_b(s)-1)\operatorname{driftWidth}_d(h)
$$
on coordinate $b$. The [averaged generator](Sharp/Roll29Leading.lean)
and the [weighted increment](Sharp/Roll29Hot.lean) have exactly the
coefficients of the prescribed backward equation and twice the
signed equation. [One-step remainders](Sharp/Stage29Local.lean),
[accumulated motion bounds](Sharp/Branch29Moment.lean), and
[the exact diagonal heat](Sharp/Flux29Supply.lean) yield the
[local estimates](Sharp/Branch29Scheme.lean) required by March.
The [lower covariance bound](Sharp/Flux29End.lean) is
$\operatorname{fisherClock}_d(T) I$ on every terminal path, including
when the initial minimum diffusivity is zero.

For any real $P$, [Flux.bound_iff](Sharp/Flux29Uniform.lean) gives
$\mathcal P\le P$ exactly when every $\varepsilon>0$ admits a grid
with positive increments below $\varepsilon$ on which the finite
mixture action is at most $P+\varepsilon$. This still involves
integrals of Gaussian mixture scores. [Vista.of_costs and
Vista.of_trials](Sharp/Vista29Finite.lean) are sufficient criteria
for the higher-dimensional bound. Separate quantitative estimates on the strip follow below.

### Removing the cold anisotropy and comparing positive times

The following results apply on the [remaining strip](Sharp/Vista29Strip.lean)
with $d\ge4$, $y=1-e^{-2T}$, $j=1/(d-1)$ and
$\delta=(1+j)yw$ the initial diffusivity of the distinguished
coordinate $k$. They keep every initial label and its probability.

* [Rim.difference](Sharp/Rim29Reduction.lean) bounds the cost of
  restoring the actual cold diffusivities on **every** strictly
  increasing finite grid. The initial prescription in this comparison
  has the same hot diffusivity and uses the arithmetic mean of the cold
  diffusivities. On the affine path between prescriptions the Gaussian
  covariance contribution to the parameter Fisher information is at
  most $3\delta^2/2$ on each label. [Rim.trace_le](Sharp/Rim29Rate.lean)
  uses the [two-scale trace bound](Sharp/Trace29FisherTwoScale.lean).
  The relative matrix bound uses $\delta/(1-\delta)$ while the squared
  Frobenius estimate uses $\delta^2$. The [damped sum](Sharp/Rim29Discount.lean)
  is at most $y(1-y)$ and $\delta\le y/6$, giving the
  [remainder bound](Sharp/Rim29Budget.lean) $(1-\delta)^2$.
  No inequality between $\delta$ and $2j$ is assumed.
* [Arch.track](Sharp/Arch29Track.lean) is a concrete family of
  finite Gaussian mixtures indexed by $0<\xi\le y$. The grid keeps
  its fractions of the [intrinsic clock](Sharp/Arch29Warp.lean).
  Only the hot rotation angle changes. The word, signed motion and
  cold rotations are fixed. The intermediate starting labels are
  rescaled along this comparison, and the [endpoint labels](Sharp/Arch29Label.lean)
  are the original ones. The [conditional covariances](Sharp/Arch29Shape.lean)
  are positive definite with normalized axial precision at most one.
  The [derivatives](Sharp/Arch29Lift.lean) are taken from the actual paths,
  and [Arch.joined](Sharp/Arch29Join.lean) identifies the final score
  with the start of the cold comparison up to the stated price.
* [Arch.of_endpoints](Sharp/Arch29Reduction.lean) is a sufficient
  criterion for the original all-time equality. The two hypotheses
  [Arch.AtZero and Arch.AtPositive](Sharp/Arch29Separate.lean)
  ask for an upper limit on the signed score as $\xi$ goes to zero
  and a bound of $5/4$ on the limiting label-averaged parameter Fisher
  information at positive $\xi$, respectively, along refining grids.
  In the second estimate a diagonal frame velocity with nonnegative
  axial entry can be chosen. The [compactness argument](Sharp/Arch29Limits.lean)
  and [integration](Sharp/Arch29Comparison.lean) take place at strictly
  positive parameters. These reductions do not prove the two estimates
  or the full equality in dimensions four and higher.

### Two-coordinate tests and precision near zero

[Keel.of_corners](Sharp/Keel29Corners.lean) separates the two remaining
estimates for $d\ge4$. The positive-parameter test now has no input
cloud. Its prior on words, heat prescription and derivatives all come
from the [normalized finite comparison](Sharp/Arch29Track.lean).

* [Keel.exact_rate](Sharp/Keel29Average.lean) proves that the
  label-averaged rate depends on the initial law through its diagonal
  second moments. The mean velocity is linear in the original label
  even after taking the parameter derivative.
  [Keel.total_le](Sharp/Keel29Weights.lean) reduces the test to weights
  $d-(d-1)\delta$ on the axis $k$ and $(d-1)\delta$ on one other
  coordinate $b$. The same frame must work for every $b\ne k$.
* If $lI\le Q\le uI$ with $l>0$, the [matrix chord bound](Sharp/Trace29Chord.lean)
  gives $Q^{-1}\le((l+u)I-Q)/(lu)$.
  [Keel.path_bound](Sharp/Keel29Chord.lean) justifies the replacement
  in **both** the mean and covariance parts of the Gaussian score
  cost. The [resulting test](Sharp/Keel29Majorant.lean) is polynomial
  in the path means, covariances and their parameter derivatives.
* Near $\xi=0$ the proof uses the [exact trace](Sharp/Vane29Trace.lean)
  $\operatorname{tr}Q=l+(d-1)u$ of each unnormalized covariance.
  For the normalized covariance $C$ and $b\ne k$,
  [Vane.off_precision](Sharp/Vane29Leak.lean) gives
  $(C^{-1})_{bb}\le C_{kk}$. Its prior average is bounded by the
  [observed axial second moment](Sharp/Vane29Moment.lean).
  [Vane.caps](Sharp/Vane29Packet.lean) obtains the required bounds
  from ordinary polynomial moment convergence for a fixed label.
  The [variation bound](Sharp/Vane29BV.lean) uses only average
  precision off the axis.

The final proof uses a separate zero-width estimate and a sufficient positive-width cost bound of 2. In particular, the moment convergence used in
[Vane.caps](Sharp/Vane29Packet.lean) is a hypothesis of that result.

### Comparing scores before and after the cold rotation

[Beryl.of_joint](Sharp/Beryl29Joint.lean) gives a further sufficient
criterion for $d\ge4$. It retains the positive-parameter
[corner bounds](Sharp/Keel29Corners.lean). At the other endpoint it
uses a joint limit for each fixed input velocity. There is no restriction
on that velocity. [Beryl.combine](Sharp/Beryl29Zero.lean) integrates the
single-label bound using the original second moments.
[Beryl.motion_eq](Sharp/Beryl29Signal.lean) checks that the signed
motion is independent of the chosen heat input on every finite word.

For each word let $Y_i$ be the normalized observation and $U_i$ its
image under the [inverse accumulated cold rotation](Sharp/Beryl29Undo.lean).
The [joint criterion](Sharp/Pearl29Joint.lean) uses ordinary mixed
polynomial tests on both outputs and an upper signed test on $U_i$
alone. [Pearl.before_of_sign](Sharp/Pearl29Prior.lean) supplies this
last test given a square-integrable limiting motion and a sign
inequality against the finer score.

* [Pearl.common](Sharp/Pearl29Common.lean) constructs one polynomial
  approximating the observed scores on all sufficiently fine meshes.
  The [density argument](Sharp/Lyre29Dense.lean) assumes polynomial
  determinacy for measures with one positive exponential moment.
* [Pearl.Compared.upper](Sharp/Pearl29Orient.lean) bounds the upper
  limit of the signed score action by $\sqrt{L D}$, where $L$ bounds
  the second moment of the full motion and $D$ bounds the mean square
  error of predicting the finer score from the rotated observation.
  [Beryl.price_bound](Sharp/Beryl29Bill.lean) verifies the scalar
  budget for that full second moment.

The theorem takes [Pearl.Method](Sharp/Pearl29Joint.lean) as a
hypothesis for determinacy and weak convergence. The required joint
limit, signed test, score prediction bound and positive-parameter
estimate are not established by this reduction.

### Exact path formulas and the moment criterion

[Beryl.of_endpoints](Sharp/Beryl29Endpoints.lean) removes the method
hypothesis from the joint-limit reduction.
[Pearl.method_of_one_exp](Sharp/Trace29WaveMethod.lean) uses
[characteristic functions](Sharp/Trace29Wave.lean) to obtain determinacy
and convergence against compactly supported continuous tests from
polynomial moments and a single positive exponential moment of the
limiting probability law.

* [Intrinsic.grid](Sharp/Intrinsic29Grid.lean) uses one clock on
  $[0,1]$ for all comparison parameters. The [two heat increments](Sharp/Intrinsic29Deposit.lean)
  include the original terminal damping. The [normalized coefficients](Sharp/Intrinsic29Limits.lean)
  have limits as both the parameter and step size vanish, with
  no ordering of these two limits. Derivatives are taken at strictly
  positive parameters.
* For each finite word, [Hinge.point_eq and Hinge.spread_eq](Sharp/Hinge29Trace.lean)
  recover the original centered mean and covariance from an affine
  recursion and the terminal cold rotation. The [signed motion](Sharp/Hinge29Signal.lean)
  keeps its original time scale. [Hinge.point_deriv and Hinge.spread_deriv](Sharp/Hinge29Jet.lean)
  identify the actual parameter derivatives by differentiating the
  same recursion.
* [Hinge.bound_eq](Sharp/Hinge29Bound.lean) gives the exact prior
  average for the polynomial precision majorant in a frame with
  one axial and one common transverse rate. The final rotation cancels
  in the score cost. Pulling back a sign direction preserves its
  [first two moments](Sharp/Hinge29Sym.lean). The
  [deterministic cold-word test](Sharp/Hinge29Criterion.lean) is a
  sufficient condition for the positive-parameter estimates.
* [Loom.Matching.moments](Sharp/Loom29Matching.lean) compares moment
  recursions with matching limiting first and second coefficients.
  [Loom.Paired.projection](Sharp/Loom29Projection.lean) permits a
  closed system on selected moments.

The later argument establishes the labelwise joint limit. The earlier target $5/4$ is not needed.

### Terminal moments and the fourth-order test

The positive-parameter sign average now has an explicit limit. For
$d\ge4$ on the remaining strip, [LimitCost.test_iff](Sharp/LimitCost29Finite.lean)
proves an equivalence between the earlier deterministic cold-word
test for one vertex and a bound on two fourth-order linear systems.
The same two rates must still work for all vertices and all
$0<\xi\le 1-\exp(-2T)$.

* [Recursion.update_pack](Sharp/Recursion29State.lean) encodes the
  finite affine update on a row with a constant coordinate. At
  [positive width](Sharp/Recursion29Jet.lean) it carries the mean,
  covariance and their actual parameter derivatives. The
  [zero-endpoint comparison](Sharp/Recursion29Marked.lean) carries
  the signed motion instead.
* [March.solve_linear](Sharp/March29Solve.lean) supplies a solution
  on the entire unit interval for any continuous family of bounded
  linear operators. [Recursion.jet_limit](Sharp/Recursion29Reach.lean)
  identifies the limiting moments of each fixed degree for arbitrary
  refining grids, comparison widths tending to a positive limit and
  arbitrary deterministic cold words. The [coefficient](Sharp/Recursion29Flow.lean)
  and initial vector are independent of those words.
* [LimitCost.corner_limit](Sharp/LimitCost29Corner.lean) evaluates
  the limiting sign average with the original vertex weights.
  The mean part uses at most three slots, the covariance part
  [at most four](Sharp/LimitCost29Degree.lean). [Padding](Sharp/Moment29Pad.lean)
  with the constant coordinate lets both use only fourth moments.
* At zero, [Recursion.compare](Sharp/Recursion29Compare.lean)
  compares every terminal moment to a [fixed-coordinate Euler
  recursion](Sharp/Recursion29Shadow.lean) in which only the extra
  signed coordinate retains the cold frames. The width and maximum
  step tend to zero with no prescribed relative rate.

[LimitCost.of_fourth](Sharp/LimitCost29Finite.lean) is a sufficient
criterion for the all-time equality. The later criterion uses the weaker
positive-width bound 2. The zero-width condition is now a theorem
for every dimension at least four, as proved in
[LimitCost.zero](Sharp/LimitCost29Reduction.lean).

### From sign words to the tangent process

At the zero endpoint, [ShadowLaw.tests](Sharp/ShadowLaw29Tests.lean)
identifies both expectations in [FrameLaw.Tests](Sharp/FrameLaw29Tests.lean).
It works for every input velocity and every refining sequence of grids
on the remaining strip. The observed velocity is an affine image of
the actual terminal tangent process. The signed expectation uses the
same Brownian drivers, with an explicit square-integrable weight.

* [Orientation.first_axis and Orientation.axial](Sharp/Orientation29Axis.lean)
  compute two limiting moments of the terminal rotation. Every sequence
  has a [subsequence of frame laws](Sharp/FrameLaw29Frames.lean)
  converging to a measure on the orthogonal matrices fixing the hot axis.
* [Reference.ordinary and Reference.tilted](Sharp/Reference29Transfer.lean)
  compare unrotated polynomial tests at vanishing width to the
  zero-width recursion. The ordinary comparison allows arbitrary
  deterministic cold words. For signed tests the cold rotations are
  averaged, and [the damping cancels](Sharp/Reference29Cancellation.lean)
  in the limiting weight.
* [Finite quadrature](Sharp/Quadrature29Rule.lean) and the
  [Gaussian moment identity](Sharp/WickSum29Wick.lean) give the
  [same sign expectations](Sharp/SignKernel29Reconcile.lean) with
  explicit heat innovations. [Draw.transfer](Sharp/Draw29Transfer.lean)
  compares them to Brownian Euler sums at every fixed polynomial degree.
  [ShadowLaw.approaches](Sharp/ShadowLaw29Approach.lean) proves the
  terminal convergence used there from the tangent integral equation.

[FrameLaw.limit](Sharp/FrameLaw29Limit.lean) also needs integrability,
a distributional score with the sign estimate and an error estimate
for prediction after rotation. This does not yet prove the full
zero-endpoint condition or the uniform positive-width bound.

### The axial score and its signed expectation

Let $V,W$ be measurable variances on one probability space with
$V,W\ge c>0$ almost surely and $\mathbb E[(V-W)^2]<\infty$.
Each component in $f_V$ is a centered Gaussian with variance $V$,
and likewise for $f_W$. The theorem
[log_derivative_risk](Review/GaussianRisk.lean#L70) proves integrability and

$$
\int_{\mathbb R} f_V(x)\left|\partial_x\log f_V(x)-\partial_x\log f_W(x)\right|^2\,dx
\le \frac{423}{128c^3}\,\mathbb E[(V-W)^2].
$$

The [posterior score](Review/GaussianRisk.lean#L53) equals the derivative
of the log density. The proof [interpolates the standard deviations](Sharp/Veil29MeasureRootEndpoint.lean)
and uses the [quadratic majorant](Sharp/Veil29Algebra.lean#L12)
$M(z)=(z-1)^2+(3z-16)^2/32$. For a standard normal $Z$ the
[Gaussian moment](Sharp/Veil29GeneralMoments.lean#L61) is
$\mathbb E[Z^2M(Z^2)]=423/32$. The inequality
$(\sqrt V-\sqrt W)^2\le (V-W)^2/(4c)$ then gives
[AxialMix.component_risk](Sharp/AxialMix29Risk.lean#L25). There is no upper
bound on $V,W$ and no optimality claim for this auxiliary coefficient.
[AxialMix.risk](Sharp/AxialMix29Risk.lean#L55) retains the coefficient $10/3$
used in the [conditional comparison](Sharp/ScoreChart29Cost.lean#L41).
It follows from the new estimate since $10/3-423/128=11/384$.

A shared translation can be removed before applying the estimate.
[CenteringTest.aggregate_centering_fails](Review/Centering.lean#L124)
compares the equal mixture of $N(-1,1)$ and $N(1,1)$ with $N(0,1)$.
Both distributions have mean zero and all component variances are one,
yet their score discrepancy is strictly positive.

* [PinForm.identity](Sharp/PinForm29Identity.lean) gives the bridge
  energy using a common measurable vector and a quadratic expression.
  [PinForm.fiber_eq and PinForm.slope_congr](Sharp/PinForm29Fiber.lean)
  identify its Gaussian mixture with the spectral density and prove
  pointwise invariance of its score under simultaneous rotations.
* A [quadratic lower bound on the log density](Sharp/AxialMix29Lower.lean)
  gives [integration by parts](Sharp/LogSupport29Parts.lean) on
  polynomial tests. Coupling [the two displacements](Sharp/ShadowLaw29Displace.lean)
  on the same Brownian paths gives [the sign inequality](Sharp/ShadowLaw29Sign.lean)
  by the radial entropy comparison.
* [ScoreChart.properties and ScoreChart.of_prediction](Sharp/ScoreChart29Support.lean)
  apply these facts to the unrotated limiting observation. The
  [rotation comparison](Sharp/ScoreChart29Bound.lean) integrates
  against the actual normalized terminal law. [ScoreChart.prediction](Sharp/ScoreChart29Criterion.lean)
  reduces the remaining prediction inequality to scalar estimates and
  a second moment of a linear bridge functional.

### A larger allowance for the fourth-order test

[LimitCost.of_two](Sharp/LimitCost29Two.lean) proves that a common
upper bound of **2** in the positive-width test suffices for the same
all-time value $d+1$, provided the zero endpoint also holds. In
particular the earlier $5/4$ target can be relaxed. Both drift
corrections are still common to every cold vertex and every positive
width in the interval. [LimitCost.uniform](Sharp/LimitCost29Uniform.lean)
passes from the deterministic systems to a uniform bound on fine grids
away from zero, with the original labels and second moments.

The change comes from a sharper terminal estimate on the same strip.
A [polynomial certificate](Sharp/Pack29WideCert.lean) increases the
amount available for the signed pairing there.
[Flame.wide_excess](Sharp/SplitHeat29WideCloud.lean) applies this
estimate to the actual cloud. A [sixth-degree inequality](Sharp/SplitHeat29WideEnvelope.lean)
then pays for the three errors with the larger rate.
[LimitCost.payment](Sharp/LimitCost29Payment.lean) also allows a rate
depending on the strip parameters.

The next results prove the zero-width test and reduce the positive-width
test to finitely many scalar moments.

### The bridge tail and weighted integral

[ScoreChart.regularity](Sharp/ScoreChart29Endpoint.lean) proves the
exponential integrability and polynomial moment conditions needed in
the zero-width test for the Brownian observation. The estimates apply
to every input vector on the strip. They require no additional
moments of the initial distribution.

For one coordinate $B$ of standard Brownian motion, set
$P_t=B_t-tB_1$. [Trace29Pin.average_scalar](Sharp/Trace29Pin.lean)
gives the mean and second moment of the weighted integral

$$
A=\int_0^1(1-t)P_t\,dt,\qquad
\mathbb E A=0,\qquad \mathbb E A^2=\frac1{45}.
$$

[ScalarRisk.linear_error_risk](Sharp/ScalarRisk29LinearRisk.lean)
evaluates the squared error of the affine predictor at a fixed
direction. [PinForm.centered_from_brownian](Sharp/Trace29Center.lean)
combines the one-dimensional identity with
[independence and the vanishing cross moments](Sharp/Trace29PinVector.lean).
The resulting [ScoreChart.brownian](Sharp/ScoreChart29Brownian.lean)
reduces the endpoint to a finite-dimensional prediction estimate
averaged over admissible frames.

### A change of coordinates for the fourth moments

The mean and its first variation use $F,H,G,J$. The
covariance uses two vectors $R,U$ and two symmetric matrices $C,D$
on the cold subspace. [Sill.step](Sharp/Sill29State.lean) specifies
their increments. The hot initial amplitude is a fixed parameter.

* [SingleAxis.same](Sharp/SingleAxis29Step.lean) replaces the sign
  average by a uniform cold coordinate at the generator level. It
  preserves the drift and the second moments of the first increment.
* [LatticeFlow.law](Sharp/LatticeFlow29Law.lean) constructs a finite
  set of evaluation points and **signed** weights for polynomial
  tests. [LatticeFlow.Model.terminal](Sharp/LatticeFlow29Terminal.lean)
  identifies the fourth tensor by uniqueness of the linear ODE.
  [LatticeFlow.Model.prices](Sharp/LatticeFlow29Price.lean) then
  recovers both original terminal costs.
* [Sill.Prepared.cost_eq](Sharp/Sill29Cost.lean) gives an equality
  with `LimitCost.amountAt` for the original two vertices and both
  drift parameters. It assumes the [scalar identities, regularity
  and initial values](Sharp/Sill29Recovery.lean) of the coordinate
  change. [Sill.local_fit](Sharp/Sill29Local.lean) accounts for the
  time derivative of the change as well as the evolution of the state.

[Rill.ready](Sharp/Rill29Prepared.lean) proves the hypotheses of
this coordinate change for the original coefficients. The
[mixed partials](Sharp/Rill29Mixed.lean) account for the derivatives
of the varying hot and cold scalar blocks.

### A closed system of 113 moments

[Rill.realize](Sharp/Rill29Realize.lean) applies on the original
strip at every positive width up to and including the outer width.
It constructs the two signed polynomial evaluation rules and recovers
`LimitCost.amountAt` exactly, for every pair of drift parameters,
from the corresponding finite weighted costs.

Both sets of moments satisfy the same [linear ODE](Sharp/Splice29System.lean).
The dimension enters through the coefficients. The list of
[113 scalar tests](Sharp/Splice29Book.lean) is fixed. The proof
[contracts the summation indices](Sharp/Splice29Contract.lean)
and [checks every row](Sharp/Splice29Table.lean) against the generator.
The [initial values](Sharp/Splice29Seed.lean) follow by evaluating
these tests on the two initial states.

[Quarry.block_trace](Sharp/Quarry29Split.lean) expands the ordered
matrix trace, keeping the two cold matrices in their original
product order. [Crate.high](Sharp/Crate29Norm.lean) bounds the tail
of an encoded polynomial after checking cancellation of its low
degrees. The next step gives a sufficient cost bound at positive widths.

### Proof of the zero-width estimate

[ScalarRisk.frame_predictor_choice](Sharp/ScalarRisk29Choice.lean)
computes the risks of two predictors under the same observation law
and selects one of them. The proof includes integrability for every
frame and for the outer average. [ScoreChart.limit_strip](Sharp/ScoreChart29Limit.lean)
uses the result to prove the original endpoint condition for every
initial velocity in dimensions at least four.

[LimitCost.of_positive](Sharp/LimitCost29Reduction.lean) now needs
one estimate. With the correction pair fixed at $(2/5,0)$, the cost
must be at most 2 on the entire positive interval for each cold
direction. The theorem retains the original all-time conclusion.
The proof of its hypothesis is [Closure.positive](Sharp/Finish30Positive.lean).

### Estimates for the moving coefficients

[Splice.cold_course](Sharp/Splice29Course.lean) restricts the second
system to its relevant coordinates. [Quarry.matrix_cov and
Quarry.matrix_mean](Sharp/Quarry29Total.lean) express both terminal
matrix quantities in the moment basis. [Calm.wave_approx](Sharp/Calm29Wave.lean)
bounds a scalar coefficient and its derivative by applying a
[differential inequality](Sharp/Calm29Control.lean) to the remainder
of the degree-five expansion.

The [cubic tables](Sharp/Crate29Catalog.lean) give candidate
approximations. [Crate.Chart.valid_bound](Sharp/Crate29Valid.lean)
turns a successful arithmetic check into a residual estimate for one
row. The next results verify all the rows and apply them to
the two systems of moments.

### Identification at fixed and random endpoints

[BridgeSpectrum.pinned](Sharp/Brownian30Pinned.lean) identifies the
explicit pinned mixture for **every** endpoint, including zero added
variance. [BridgeSpectrum.identify](Sharp/Brownian30Canonical.lean)
uses the same spectral family for all shifts and variances. For each
fixed shift and variance, the equality for a regular conditional
distribution holds for Lebesgue-almost every endpoint.

[Tangent.bridge_identification](Sharp/Tangent30Bridge.lean) relates the
actual tangent law, the conditional law from independent Brownian
coordinates, the pinned mixture and the spectral convolution in one
statement. It includes the transverse marginal.

### Enclosures for the positive-width estimate

[Crate.checked](Sharp/Crate29All.lean) verifies 113 rows in each of the
two moment systems. [Delta.endpoint](Sharp/Delta29Course.lean)
uses the [comparison theorem](Sharp/Deficit29BarrierCourse.lean)
and the [coefficient estimates](Sharp/Calm29Chart.lean) to bound the
errors at the endpoint of both systems. These estimates apply to the
original signed moment curves, with the cold projection justified by
[Market.projected](Sharp/Market29Outcome.lean).

[Delta.charge](Sharp/Delta29Charge.lean) gives the bound 2 for the
weighted scalar expression whenever its thirteen coefficients satisfy
the indicated enclosures. The arithmetic behind this step is
$1.03\cdot0.51+0.125\cdot1.11+2.57/2=1.94905<2$.
[Facet.checked](Sharp/Facet29Checked.lean) certifies the 24 polynomial
inequalities for the twelve variable coefficients. The last coefficient
is constant. [Delta.controlled](Sharp/Delta29Local.lean) explains how
the bounds on scalar functions and derivatives enter these estimates.

[Delta.basin](Sharp/Delta29Basin.lean) identifies the two scalar
functions using the physical clock. [Lagoon.System.errors](Sharp/Lagoon30Four.lean)
bounds two remainders and their derivatives from the numerator
equations. The next step matches these equations and the matrix cost to the physical parameters.

### The positive-width bound and the all-time equality

For $d\ge4$, [LimitCost.of_positive](Sharp/LimitCost29Reduction.lean) reduces the upper bound to a single cost inequality. It suffices to use the same correction pair $(2/5,0)$ for every transverse index and every $0<\xi\le 1-e^{-2T}$. The [zero-width limit](Sharp/ScoreChart29Limit.lean) is proved separately.

1. [The numerator equations](Sharp/Basin30System.lean) give the derivatives before division by the width. [Closure.norm_system](Sharp/Finish30Dynamic.lean) proves the residual equations, with both initial values zero. [Closure.scalar](Sharp/Finish30Region.lean) passes to the two quotients only at positive width. [Closure.parameters](Sharp/Finish30Parameters.lean) bounds all thirteen coefficients for the actual frame.
2. [The block identity](Sharp/Aperture30Rill.lean) computes the precision matrix. [The restored covariance, rate and mean](Sharp/Ledger30Cost.lean) give [the two pointwise costs](Sharp/Quoted30Evaluate.lean). [Closure.account](Sharp/Finish30Account.lean) takes the signed moment averages and applies the certified bound.
3. [Closure.positive](Sharp/Finish30Positive.lean) supplies the entire positive-width interval, including its right endpoint. The same file proves `Closure.higher` under the sole assumption $4\le d$. [Optimal.exact_value](Sharp/Optimal30Exact.lean) joins the three dimension ranges.

All 27 modules added in this step passed strict compilation and kernel replay over their imports. The combined axiom check of 3,038 `Sharp` modules covered 50,391 declarations including 39,902 theorems. Its axiom union was `propext`, `Classical.choice` and `Quot.sound`.

A separate `leanchecker --fresh` run replayed a single module importing `Sharp.Optimal30Audit`, `Sharp.Optimal30Physical`, `Sharp.Optimal30Classical` and `Sharp.Tangent30Bridge` with their dependencies. The two additional modules on initial densities were checked separately. The [extension checks](#extension-checks) below include all of them.

## Radial supremum with an initial cap

For mass one, zero mean and second moment `d`, take any `t > 0` and `0 ≤ E ≤ ∞`. In `Landau.Velocity.Round`, `roughSup d t E` takes the supremum of the closed production at time `t` over weak solutions whose initial production is at most `E` and whose initial density agrees almost everywhere with a radial function.

The theorem `rough_optimal` gives the value `u E / (1 + (1 - u) E / d)` for finite `E`, where `u = exp (-2*t)`. For infinite `E` the value is `d u / (1 - u)`. The theorem `rough_eq_smooth` identifies this supremum with the one over smooth, strictly positive initial data. The upper bound `rough_upper` applies to the full class, and `zero_attained` gives a standard Gaussian witness at cap zero.

## Two-beam lower bound

In namespace `Landau.Velocity.Twin`, `bestConstant d` is the supremum over `t > 0` of `(exp (2*t) - 1) * S_d(t)`. Here `S_d` takes all smooth, strictly positive initial densities of mass one, mean zero and second moment `d`. For every `d ≥ 2`, `proposition_eight` proves `d + 1 ≤ bestConstant d ≤ Improved.bound d`. The theorem `paper_necessary` proves the same necessary lower bound on any candidate denominator in the full mass-dependent comparison, including infinite starting production.

For each `0 < h < 1`, `beam_family` supplies a solution starting from two equally weighted Gaussians with covariance `h² I` and centers `±√(d(1-h²)) eᵢ`. Integrated production from `h` to `1` is at least `(d+1)/2 * log(1/h) - K` with `K` independent of `h`. The proof uses [Gaussian smoothing](Beams/Smooth.lean), [rescaled second moments](Beams/Scale.lean), [entropy estimates at both endpoints](Beams/Entropy.lean) and [the logarithmic integral bound](Beams/Integral.lean). It does not use the earlier pointwise short-time lower bound. The variance formulas and their remainders are checked separately. The [planar upper bound](Sharp/Planar28Exact.lean), [three-dimensional upper bound](Sharp/Spatial29Exact.lean) and [higher-dimensional upper bound](Sharp/Finish30Positive.lean) match the lower bound in every dimension.

[Statement audit](Beams/Statement.lean) defines the two suprema directly using `Landau.Paper.Solution` and `Landau.Paper.production` in the extended nonnegative reals. In namespace `Landau.Paper.TwoBeamAudit`, `same_class` and `same_production` identify the admissible data and the fixed-time supremum. The theorems `same_constant` and `extended_bounds` identify the all-time constant and prove both bounds and finiteness.

The argument uses the derivative formula, coordinate-plane estimates and regularization of [Jiang, Qiu, Hao and Liu, §§3–4](https://arxiv.org/abs/2611.40863). Their [§8](https://arxiv.org/html/2611.40863v1#S8) asks about removing the waiting time in [Tabary, Theorem 1.3](https://arxiv.org/abs/2601.03107). The source uses strengthened static estimates.

## Snapshot integrity

[SHA256SUMS](SHA256SUMS) covers 3,502 Lean files, two Lean audit templates, three build inputs and the [proof export selection](Review/ProofSelection.json). The lockfile pins nine dependencies, including Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Documentation and Git settings are outside the manifest. Each entry has the SHA-256 of the exact file bytes, two spaces, its repository-relative path and LF. Entries are sorted by path using ASCII order.

| Digest | SHA-256 |
|---|---|
| SHA256SUMS itself | `b936f022c77d490229d8394b9bd6655d6db85528b2ed792273c48b619d981ff8` |
| Lines of SHA256SUMS ending in `.lean`, including LF | `c275358427347254548c06e3dc1aa91f8d128c613db8476b44bd7c46e0fbd812` |

From the repository root on a system with GNU coreutils, Lean 4.37.0 via elan, and Python 3.10 or newer, run the following commands. The first three verify the snapshot. Lake downloads the pinned dependencies if needed.

```sh
sha256sum -c SHA256SUMS
sha256sum SHA256SUMS
grep '\.lean$' SHA256SUMS | sha256sum
cd Lean
lake exe cache get
lake --wfail build Landau
```

## Extension checks

From the same `Lean` directory, this optional Bash block builds the extension modules in dependency order and checks the proof entry points. It then runs the semantic audit and replays the base library, all 3,161 extension modules and their dependencies in a fresh kernel environment. It uses a temporary directory and keeps all project sources unchanged. The two optional exporter programs that import `LeanExport.Basic` are outside the proof dependency graph.

To reproduce the selected proof export, install the compatible `leanexport` binary (lean4export 3.1.0) on the path and set `LANDAU_EXPORT` to a new output file before running this block. The file requires about 2.4 GB of disk space. The module and root order come from [Review/ProofSelection.json](Review/ProofSelection.json).

```bash
lake env python3 - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, os, re, subprocess

root = Path.cwd().parent
files = {}
for group in ("SemanticAudit", "NewBounds", "Brief", "Review", "Beams", "Sharp"):
    for path in (root / group).rglob("*.lean"):
        if path.name in {"ExportAll.lean", "Audit.lean"}:
            continue
        files[".".join(path.relative_to(root).with_suffix("").parts)] = path
assert len(files) == 3161
deps = {name: set(re.findall(r"^(?:public )?import ([\w.]+)", p.read_text(encoding="utf-8"), re.M)) & files.keys()
        for name, p in files.items()}

with TemporaryDirectory() as tmp:
    out = Path(tmp).resolve()
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])
    done = set()
    while len(done) < len(files):
        ready = sorted(n for n in files if n not in done and deps[n] <= done)
        if not ready:
            raise RuntimeError("cyclic imports")
        for name in ready:
            obj = out / (name.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "--error=warning", "--root=" + str(root),
                            "-o", str(obj), str(files[name])], env=env, check=True)
            done.add(name)
    # The audit reads source paths relative to the repository root.
    subprocess.run(["lean", "--error=warning", str(root / "SemanticAudit/Audit.lean")],
                   env=env, cwd=root, check=True)
    # leanchecker --fresh accepts a single module, so import everything into one.
    replay = out / "Replay.lean"
    replay.write_text("".join(f"import {name}\n" for name in ["Landau", *sorted(files)]),
                      encoding="utf-8")
    subprocess.run(["lean", "--root=" + str(out), "-o", str(out / "Replay.olean"), str(replay)],
                   env=env, check=True)
    subprocess.run(["leanchecker", "--fresh", "-v", "Replay"], env=env, check=True)
    if target := os.environ.get("LANDAU_EXPORT"):
        selection = json.loads((root / "Review/ProofSelection.json").read_text(encoding="utf-8"))
        with Path(target).open("xb") as stream:
            subprocess.run(["leanexport", *selection["entries"], "--", *selection["roots"]],
                           env=dict(env, LEAN_NUM_THREADS="1"), stdout=stream, check=True)
        digest = hashlib.sha256()
        with Path(target).open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(block)
        print("Export SHA-256", digest.hexdigest())
PY
```

For this revision, all 71 modules affected by the change of envelope were recompiled with warnings treated as errors. The two new review modules each compiled twice with identical object hashes. The remaining 3,424 modules were checked against source and object hashes from the previous clean build. The five audit and export programs were typechecked again. A fresh kernel replay covered all 3,497 project modules.

The [54 selected roots](Review/ProofSelection.json) include the sharp production result, the bridge law, the explicit log-derivative estimate and the centering counterexample. The export contained 108,317 constants including complete inductive groups. Its only axioms were `propext`, `Classical.choice` and `Quot.sound`. Nanoda, Lean4Lean and con-ron in verified mode checked this selection. The export SHA-256 is `ac37c93378661376d68361ed20ade42ce5b8858574a0ca9873de33b01cc17a77`.

### Independent checks of the selected export

The full replay includes both versions of the finite-mixture bound. The separate export selects the stronger finite-mixture theorem and both general risk bounds. It also includes the explicit log-derivative formulation and a counterexample to centering the mixture as a whole.

With `LANDAU_EXPORT` set to the file created above and compatible builds of `nanoda_bin`, `con-ron` and `lean4lean` on the path, the following commands reproduce the external checks. The three programs read the same uncompressed NDJSON file.

```bash
python3 - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import json, os, subprocess

p = Path(os.environ["LANDAU_EXPORT"]).resolve(strict=True)
cfg = dict(use_stdin=False, export_file_path=str(p),
           permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
           unpermitted_axiom_hard_error=True, num_threads=2,
           nat_extension=True, string_extension=True)
env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
with TemporaryDirectory() as tmp:
    config = Path(tmp) / "nanoda.json"
    config.write_text(json.dumps(cfg), encoding="utf-8")
    subprocess.run(["nanoda_bin", str(config)], env=env, check=True)
subprocess.run(["con-ron", "--verified", "--jobs=2", str(p)], env=env, check=True)
subprocess.run(["lean4lean", "--import", str(p)], env=env, check=True)
PY
```

### Earlier verification

The original checks used the pinned Lean toolchain on Windows. The base library, semantic audit, NewBounds aggregate and Brief.Results were replayed together using `leanchecker --fresh`. The separate Review.Checks file was subsequently compiled with warnings treated as errors. The seven Beams modules were compiled with warnings treated as errors. All 20 axiom queries in `Beams.Results` and `Beams.Statement` report only `propext`, `Classical.choice` and `Quot.sound`. Running `leanchecker --fresh -v Beams.Results` replayed the new entry point and its imports from a fresh environment. The separate check `leanchecker -v Beams.Statement` replayed the physical statement over these imports. The new module `NewBounds.RoughRadial` compiled with warnings treated as errors and passed `leanchecker -v NewBounds.RoughRadial` over the previously replayed imports. Its four axiom queries report only the same three axioms. The source snapshot does not include build caches or third-party sources.
