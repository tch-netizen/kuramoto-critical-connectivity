# Reading the proof

Start at [Round12Exact.lean](../lean/Round12Exact.lean). Its final term supplies two arguments to a conditional theorem. In the following logical dependency tree, names are shortened after their namespace becomes clear. [deps.json](../scripts/deps.json) is the full direct import graph in topological order. Each key `M` denotes `lean/M.lean`.

```text
criticalConnectivity_eq                                 Round12Exact
└─ SmallArc.critical_eq_of_twelve                         SmallArcReduction
   ├─ SectorTrial.critical_eq_of_atlas                    SectorAssembly
   │  └─ critical_eq_of_sector_trials                     SectorEndpoint
   │     └─ Current.critical_eq_mu0_iff_residual_empty    CurrentHardFinal
   │        ├─ closed_endpoint_iff                        ClosedCriticalDensity
   │        │  └─ S7Analytic.mu0_le_criticalConnectivity  S7AlgebraicLower
   │        ├─ Arc.sync_closed_6975                       HullEndpoint6975
   │        └─ residual_of_closed, residual_refined        CurrentHardFinal
   │           ├─ narrowWitness_of_closed_degree          ConeRootBand
   │           └─ hard_valid                             CurrentHardFinal
   ├─ SmallArc.all_excluded                              SmallAllExcluded
   │  └─ excludes00, …, excludes27                        SmallSealXX (12 files)
   └─ Rays.covers_atlas                                  RayRowAtlas
      └─ Cell00.covers, …, Cell23.covers                  RayCellXXRows (24 files)
```

## 1. A scalar and a lower bound

[S7Algebra](../lean/S7Algebra.lean) proves `exists_unique_root` by a sign change and a scaled polynomial comparison. [ExplicitCandidate](../lean/ExplicitCandidate.lean) identifies the polynomial cut. [CandidatePolynomial](../lean/CandidatePolynomial.lean) proves `mu0_unique_root` directly in the threshold variable.

For every smaller proposed threshold, [S7TemplateExists](../lean/S7TemplateExists.lean) gives `exists_rational_template`. Its conditions include a positive quadratic form on relative motions of the seven clusters and positivity on variations within each cluster. [S7RationalBridge](../lean/S7RationalBridge.lean) transports these inequalities to the finite template. [RationalTemplateFull](../lean/RationalTemplateFull.lean) proves `nonsynchronousLocalMinimumExists_of_rational_full_template`. The conclusion in [S7AlgebraicLower](../lean/S7AlgebraicLower.lean) is a finite witness below every proposed endpoint and hence a lower bound on the infimum.

## 2. From a counterexample to a residual region

[CutRotation](../lean/CutRotation.lean), [HessianNecessity](../lean/HessianNecessity.lean) and [CubicNecessity](../lean/CubicNecessity.lean) give stationarity, a nonnegative quadratic form and a cubic equality along null directions. [WeightedOrientationTransport](../lean/WeightedOrientationTransport.lean) and [QuadrupoleCap](../lean/QuadrupoleCap.lean) control the first two harmonics.

Write $D=1-|n^{-1}\sum_i e^{4i\theta_i}|$. The value zero corresponds to support on four quarter turns, up to rotation. The [weak-neighbourhood proof](../lean/AbsoluteQuarterRoot.lean) gives `absolute_quarter_root_sync` for sufficiently small $D$, without imposing a separate phase cutoff on every vertex. [QuarticFourth60](../lean/QuarticFourth60.lean) and [GaugeQuarticFourth90](../lean/GaugeQuarticFourth90.lean) imply $D<1/10$ for any remaining witness. [ConeRootBand](../lean/ConeRootBand.lean) bounds the squared first harmonic by $2353/10^6$.

[CurrentReduction](../lean/CurrentReduction.lean) defines `Residual` using the four actual masses. [CurrentHardFinal](../lean/CurrentHardFinal.lean) verifies the current inequalities and reduces the equality to excluding the remaining mass and deficit region. The intermediate upper bound actually used here is [0.6975](../lean/HullEndpoint6975.lean).

## 3. Two overlapping closed ranges

* **Large deficit.** On $1/200\le D\le1/10$, [SectorAssembly](../lean/SectorAssembly.lean) defines eight mass regions and `CoversRange.join`. [RayRowAtlas](../lean/RayRowAtlas.lean) combines 24 certified pieces. For a representative case follow [RayCell00Rows](../lean/RayCell00Rows.lean) through its imports to the scalar tests, matrix identities and polynomial signs. The Lean angular trees check 13,824 polynomial conditions across the atlas, with 129,933 terminal leaves. The larger count in the research journal describes a separate arithmetic replay.
* **Small positive deficit.** For $0<D\le1/200$, [SmallArcReduction](../lean/SmallArcReduction.lean) obtains nonnegative barycentric weights in one of twelve tetrahedra via `small_weights`. [SmallAllExcluded](../lean/SmallAllExcluded.lean) dispatches all twelve exclusions. [SmallJetStar](../lean/SmallJetStar.lean) gives `starLead_eq`, the exact leading square at the singular slope. [SmallSeal00](../lean/SmallSeal00.lean) is one complete application. The small angular tests cover 1,728 signed pairs, including 24 singular cases.

The two inequalities include $D=1/200$ on both sides. [SectorEndpoint](../lean/SectorEndpoint.lean) uses a total order split there. [ClosedCriticalDensity](../lean/ClosedCriticalDensity.lean) and [ThresholdAttainment](../lean/ThresholdAttainment.lean) return to the original universal threshold and justify its endpoint.
