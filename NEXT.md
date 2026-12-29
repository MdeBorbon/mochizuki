# Next proof session

## Verified starting point

[GitHub Actions run 52505135395](https://github.com/MdeBorbon/mochizuki/actions/runs/52505135395) checked the Lean sources at [335bd5b](https://github.com/MdeBorbon/mochizuki/commit/335bd5bc15c4b07e4e210be225945bba628e4ef6). All three modules built. The five axiom reports in [Tests/Check.lean](Tests/Check.lean) contained only `propext`, `Classical.choice` and `Quot.sound`.

* [Flag.lean](Mochizuki/Parabolic/Flag.lean) defines `Flag`, `lower`, `Gr` and `GradedAction`. It proves preservation, identifies the two steps and derives `Flag.hyperplane_residue` from the graded actions.
* [Residue.lean](Mochizuki/Parabolic/Residue.lean) proves `TwoStepResidue.kernel_eq`, `quadratic` and `trace_eq` by a quotient factorization. This gives the fibre identities used in PK 5.14 once the geometric residue is supplied.
* [LatticeOrder.lean](Mochizuki/Parabolic/LatticeOrder.lean) proves periodicity, the shifted residue interval, the cut test and the fixed-lattice exponent. Tests distinguish weight zero at level one from the untruncated periodic family.

No geometric existence assumption is declared in this package. Both principal theorems are open. The status of PaperLib and Tau Ceti is source inspection only.

## Session progress (flag graded maps)

The build was reproduced on the committed Lean 4.37 toolchain after fetching the v4.37 mathlib cache. `bash scripts/check.sh` passes. New module [GradedMap.lean](Mochizuki/Parabolic/GradedMap.lean) provides:

* `Flag.Preserves` and `Flag.Preserves.lower`: invariance of every step implies invariance of every strictly lower step.
* `Flag.grMk`, `Flag.gradedMap` and `Flag.gradedMap_mk`: the induced endomorphism on the existing quotient `Flag.Gr t`, via `Submodule.mapQ` on the restricted map of `Flag.step t`.
* `Flag.gradedAction_iff_gradedMap` and `Flag.GradedAction.preservesFlag`: for a preserving map, the graded action is equivalent to all induced graded maps being scalar multiplication by the level; a graded action supplies preservation.
* `Flag.twoStep_gradedAction_iff`: for `0 < a`, the graded action of `Flag.twoStep T a` is equivalent to `TwoStepResidue T (a : ℂ)`.

The new `#print axioms` reports in [Tests/Check.lean](Tests/Check.lean) for `Flag.gradedAction_iff_gradedMap` and `Flag.twoStep_gradedAction_iff` depend only on `propext`, `Classical.choice`, and `Quot.sound`. Matrix tests in the same file check on $\mathbb C^2$ with initial line $\ker(\mathrm{snd})$ that the matrix with columns $(0,0)$ and $(u,a)$ (for $a>0$) induces the graded action and has kernel the initial line and trace $a$, independently of $u$; a matrix with nonzero first column is rejected.

New module [DoubleGrade.lean](Mochizuki/Parabolic/DoubleGrade.lean) provides `Flag.doubleStep`, `Flag.doubleLower`, `Flag.DoubleGr`, `Flag.doubleGrMk`, symmetry `Flag.doubleGrComm` up to linear equivalence, `Flag.gradedRank`, `Flag.doubleRank`, `Flag.gradedRank_add_finrank_lower`, and the telescoping identity `Flag.sum_gradedRank_levels`:
`∑ t ∈ F.levels, finrank (F.Gr t) = finrank V` for finite-dimensional `V`.
Tests cover the zero initial space, full initial/repeated-weight plane, two transverse flags, a nested pair, and three distinct lines in $\mathbb C^2$ with no common coordinate splitting. Axiom reports for `Flag.doubleGrComm` and `Flag.sum_gradedRank_levels` use only the three standard axioms.

Plan A is complete at the fibre/algebra level: `LatticeOrder` now also has `latticeOrder_mono_left`, `latticeOrder_antitone_right`, and the arbitrary-integer `latticeOrder_shift` law.

New module [ChernRankAdapter.lean](Mochizuki/Parabolic/ChernRankAdapter.lean) bridges actual flags to class-valued finite rank inputs: `Flag.prod` on product fibres, componentwise lower/double filtrations, off-support vanishing of graded/double ranks, product additivity of `gradedRank`/`doubleRank`, and `weightedRankSum`/`weightedSqRankSum` with finite-support enlargement and product additivity, plus rank-one/two-jump regressions.

New module [ChernLaws.lean](Mochizuki/Parabolic/ChernLaws.lean) adds a second typed `Datum` with separate component class spaces `D2 i` and evaluations `evalD i`, explicit `Laws` (rank sums, double-rank marginals, Gysin sum, intersection product, projection formula, cup commutativity, evaluation compatibility), and proves weight-shift/twist invariance `parC_shift`/`parB_shift`, refinement invariance `parC_of_refines`/`parB_of_refines`, `half_ordered_eq_unordered`, evaluation/pairing corollaries, plus nonzero witnesses `Witness.model` and `Witness.model2`.

New modules [ChernData.lean](Mochizuki/Parabolic/ChernData.lean) and [RankCombinatorics.lean](Mochizuki/Parabolic/RankCombinatorics.lean) implement the finite parabolic Chern arithmetic and double-rank combinatorics: typed real carriers `H2`/`H4`, `Cup`, `Eval4`, finite `ChernDatum`, the exact formulas `ChernDatum.C` and `ChernDatum.B`, ordered/unordered pair equivalence, `IntersectionProductLaw`, the rank-one line regression `lineDatum_B_eq_half_C_sq`, direct-sum additivity, unweighted reduction, concrete nonzero models, and the double-rank inclusion-exclusion/row-column-total decompositions `Flag.sum_doubleRank_right`, `Flag.sum_doubleRank_left`, `Flag.sum_doubleRank_total`. Axioms are standard only. A compatibility field relating `r` and `r2` to actual flags should be added when these data are instantiated geometrically. [StabilityArithmetic.lean](Mochizuki/Parabolic/StabilityArithmetic.lean) adds the elementary slope consequences at `C=0`: `parabolicDegree_eq_zero_of_C_eq_zero` and `strictSlopeInequality_iff_degree_neg_at_C_zero`.

New module [MultiGrade.lean](Mochizuki/Parabolic/MultiGrade.lean) generalizes the double grade to any finite-family index: `Flag.multiStep`, `Flag.multiOtherStep`, `Flag.multiPieceLower`, `Flag.multiLower`, `Flag.MultiGr`, and `Flag.multiGrEquivSpanExact` identify the multi-graded piece in a common adapted basis with the span of basis vectors carrying the exact multiweight; `Flag.multiRank_eq_finrank_adapted` records the rank corollary. This covers the finite-family stratum statement of Plan A item 2.

New module [AdaptedBasis.lean](Mochizuki/Parabolic/AdaptedBasis.lean) supplies the common-adapted-basis computation of double graded pieces: `Flag.IsAdaptedBasis`, `Flag.lower_eq_span_of_isAdaptedBasis`, `Flag.doubleStep_eq_span_of_isAdaptedBasis`, `Flag.doubleLower_eq_span_of_isAdaptedBasis`, `Flag.doubleGrEquivSpanExact`, `Flag.doubleRank_eq_finrank_adapted`, the general basis quotient lemma `basis_quotientSpanEquiv_spanDiff`, and `Flag.twoStep_isAdaptedBasis`. Tests instantiate the two-step flag on `ℂ²` with the standard basis.

New modules [GradedMapRank.lean](Mochizuki/Parabolic/GradedMapRank.lean) and [LatticeOrderCut.lean](Mochizuki/Parabolic/LatticeOrderCut.lean) add `Flag.PreservesBetween`, `Flag.gradedMapBetween`, `Flag.gradedEquivBetween`, `Flag.activeLevels`, `Flag.gradedRank_eq_zero_of_not_mem_levels`, `Flag.sum_gradedRank_activeLevels`, `Flag.activeLevels_eq_of_gradedEquivBetween`, `Flag.insertLevel`, and the cut normalization `cutWeight`, `cutSpectrum`, `cutWeight_add_one`, `cutSpectrum_idempotent`. Axioms remain standard only.

New module [LogarithmicForms.lean](Mochizuki/Parabolic/LogarithmicForms.lean) begins the one-variable residue sequence: `simpleZeroCoord u z = z * u z`, `logPullbackCoeff`, `logResidue`, `deriv_simpleZeroCoord_zero`, residue invariance `logResidue_pullback` under a change of uniformizer with `u 0 ≠ 0`, and the pointwise form identity `logForm_coordinate_change` away from the zero. It also defines the holomorphic gauge change `gaugeLogCoeff B g = B - z g'/g` and proves residue invariance `logResidue_gauge` and gauge covariance `logNabla_gauge` of the Leibniz operator.

New module [LogConnectionLattice.lean](Mochizuki/Parabolic/LogConnectionLattice.lean) formalizes the rank-one logarithmic operator `logNabla B s = s' - B s/z` and the frame modification `z^m`: `logNabla_zpow_mul` proves `∇(z^m f) = z^m ∇_{B-m} f`, `logResidue_shift` records the integer residue shift, and `differentiableAt_logCoeff_sub_iff` gives the extension equivalence on modified lattices; `logNabla_latticeOrder` specializes to the `LatticeOrder` exponent.

New module [HolomorphicSheaf.lean](Mochizuki/Parabolic/HolomorphicSheaf.lean) begins Plan B's bundle/sheaf model on a complex chart: `holomorphicSections` is a complex submodule of functions on a chart, `holomorphicRestrict` is linear, and `holomorphicGlue` glues sections across two open sets agreeing on the overlap, with `holomorphicGlue_eq_left_on`, `holomorphicGlue_eq_right_on`, and uniqueness `eq_holomorphicGlue_on`. The carrier consists of functions on the open set admitting ambient holomorphic extensions, so restriction and gluing are genuine pointwise operations on the open set. `lineFrameChange` implements multiplication by a holomorphic nowhere-zero function as a linear automorphism of line sections, with `lineFrameChange_trans` proving the transition cocycle law. Higher-rank transition matrices and nontrivial bundles remain to be added.

New module [ChernChart.lean](Mochizuki/Parabolic/ChernChart.lean) begins the Plan B local connection model: `partialZ`, `chernCoeff` in the `∇ = d - Ω` convention, `rankOneMetric a z = (normSq z)^{-a}`, and `chernCoeff_rankOneMetric` proving `Ω = a dz/z` (the positive residue a of `docs/Boundary.md`), plus the flat constant metric check `chernCoeff_const`. It also defines the one-coordinate Leibniz operator `leibnizOperator Ω s = s' - Ω s`, proves additivity, scalar multiplication and the Leibniz rule `leibnizOperator_mul`, and checks `chernLeibniz_rankOne_frame`: the rank-one frame has `∇e = -(a/z)e`.

New module [SurfaceEnergy.lean](Mochizuki/Parabolic/SurfaceEnergy.lean) begins Plan F at the pointwise level. `matrixNormSq` is the Hilbert–Schmidt squared norm from the positive trace pairing; `matrixNormSq_nonneg`, `matrixNormSq_eq_zero_iff`, and `matrixNormSq_skew_eq_neg_trace_sq` establish positivity, rigidity and the skew-Hermitian square identity. For a `PrimitiveUnitaryForm` (skew-Hermitian valued 2-form in the oriented unitary coframe `e₀,…,e₃`, of type (1,1), primitive for `ω = e₀∧e₁ + e₂∧e₃`), `PrimitiveUnitaryForm.traceTopCoeff_eq_pointwiseNormSq` proves the pointwise identity `tr(F ∧ F) = |F|² vol` in the M06 normalization. The concrete rank-one form `I(e₀∧e₁ - e₂∧e₃)` checks both sides equal `2`; `PrimitiveUnitaryForm.pointwiseNormSq_nonneg`, `pointwiseNormSq_eq_zero_iff`, and `traceTopCoeff_eq_zero_iff` record nonnegativity and pointwise rigidity. The measure-theoretic rigidity step is in [MeasureEnergy.lean](Mochizuki/Parabolic/MeasureEnergy.lean): `continuousOn_eq_zero_of_setIntegral_eq_zero` proves that a continuous nonnegative integrable function on an open set with zero integral against a measure positive on open sets vanishes pointwise. [SurfaceEnergyIntegral.lean](Mochizuki/Parabolic/SurfaceEnergyIntegral.lean) combines the two: `primitiveForm_eq_zero_of_integral_energy_eq_zero` forces a continuous family of primitive unitary forms with zero integrated `|F|²` to vanish pointwise, and `primitiveForm_traceTopCoeff_eq_zero_of_integral_energy_eq_zero` records the vanishing of `tr(F∧F)`. Still missing for Plan F: the Chern–Weil comparison and the manifold-level construction of the curvature field. Conditional on an explicit Chern–Weil energy identity, [SurfaceBG.lean](Mochizuki/Parabolic/SurfaceBG.lean) proves `parabolicBG_nonpos_of_chernWeil` (`B ≤ 0`) and `surfaceCurvature_zero_of_chernWeil_eq_zero` (vanishing `∫B` forces pointwise zero curvature). These are named and documented as conditional intermediates.

## Multi-variable boundary (Plan D, in progress)

[MultiGrade.lean](Mochizuki/Parabolic/MultiGrade.lean) and the accepted statement/test layer [BidiscGrowth.lean](Mochizuki/Parabolic/BidiscGrowth.lean) define the exact punctured-bidisc quantifiers `BidiscGrowthBoundAtZero` and `HasBidiscHolomorphicFactorAtZero`, prove monomial factorization examples, arbitrary-axis update invariance, and scalar/bidisc `|z|^{-1/2}` obstructions. The general analytic existence theorem for two variables and the parameterized one-variable lemma are still open and being worked by Ultramath. [RankOneBoundary.lean](Mochizuki/Parabolic/RankOneBoundary.lean) packages the single-variable result with the logarithmic connection: `rankOne_growth_lattice_iff` restates weighted growth as an explicit `z ^ latticeOrder α b` factor, and `rankOne_lattice_and_connection` combines that factor, the integer residue shift `B ↦ B - latticeOrder α b`, and the covariance `∇(z^m f) = z^m ∇_{B-m} f` on the modified lattice.

## Single-variable boundary lemma (Plan D, first item)

The Ultramath swarm produced a complete sorry-free proof, independently re-elaborated and accepted, now integrated in [Removable.lean](Mochizuki/Parabolic/Removable.lean):

* `HolomorphicOnPuncturedAtZero`, `GrowthBoundAtZero`, `LittleOGrowthBoundAtZero`, `HasAnalyticFactorAtZero`, `HasHolomorphicFactorAtZero` (punctured holomorphy, quantified big-O and little-o growth, analytic and explicit-ball factor formulations; no condition on `f 0`).
* `growthBound_iff_hasHolomorphicFactor`: for arbitrary real `q`, growth bounds at all `ε > 0` imply a holomorphic factor `g` on a full ball with `f z = z ^ (⌈q⌉ : ℤ) * g z` on the punctured ball, and conversely. The forward direction sets `ε₀ = (q - ⌈q⌉ + 1)/2` and applies Mathlib's little-o removable-singularity theorem to `z ^ (-⌈q⌉) * f`, correctly avoiding any false boundedness claim at integer `q`.
* `growthBoundAtZero_iff_littleOGrowthBoundAtZero`: equivalence of the quantified big-O and little-o families.
* `hasHolomorphicFactor_iff_hasAnalyticFactor`, `growthBound_iff_hasAnalyticFactor`, `holomorphicOnPuncturedAtZero_zpow`, `growthBoundAtZero_zpow_of_le`, `hasHolomorphicFactorAtZero_zpow_intCast`, `growthBoundAtZero_update_zero`, and `hasHolomorphicFactorAtZero_update_zero`.

The build and `scripts/check.sh` pass; axioms for the main equivalences and update tests contain only `propext`, `Classical.choice`, `Quot.sound`. Tests cover `q = 1, 0, -1, -2, 1/2`, forward directions at `-2` and `1/2`, and changing `f 0`. New module [GrowthLattice.lean](Mochizuki/Parabolic/GrowthLattice.lean) translates the boundary weighted bound `|f| |z|^{-α} ≤ Cε |z|^{-b-ε}` into `GrowthBoundAtZero f (α-b)` and proves `weightedSectionGrowth_iff_hasHolomorphicFactor` and `weightedSectionGrowth_hasHolomorphicFactor`, giving the lattice monomial `z ^ latticeOrder α b` in a one-variable unitary frame.

## First assignment

All five items are complete: graded maps, two-step graded-action equivalence, the matrix/negative tests, and the single-variable boundary lemma.


## Independent tasks if several workers are available

* Prove the bigraded splitting and rank lemmas of Plan A in `Parabolic/DoubleGrade.lean`.
* Run the isolated [PaperLib experiment](docs/Libraries.md), then construct a trivial Hermitian line on a chart and test connection compatibility. Do not change the common pin without a working build.
* Develop the surface energy calculation of Plan F in a fixed orthonormal basis, then the measure-theoretic zero-energy lemma with explicit integrability and full support.

## External libraries

The isolated PaperLib v4.37.0 experiment succeeded in `.scratch/paperlib-test`: `lake exe cache get` restored TauCeti/PaperLib artifacts and `lake build PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein` completed. Source inspection confirms the Hermitian–Einstein definitions live in `TauCeti.IsBundleChernConnection`, `TauCeti.IsHermitianEinsteinMetric`, and `TauCeti.AdmitsHermitianEinsteinMetric`, with no extra axioms in the inspected files. The dependency has not been added to the root project or CI because the current root cache command does not fetch TauCeti/PaperLib artifacts and CI has a 45-minute timeout; adopt it only together with a tested cache/CI update and a concrete consuming module.

## Next executable tasks

1. Build the local Plan B model in several variables: logarithmic forms `Ω¹_X(log D)`, its residue sequence, and a trivial Hermitian line/connection compatibility check beyond the rank-one coefficient already in `ChernChart.lean`.
2. Extend the punctured-disc factorization to a multilinear/product-polydisc growth lemma with holomorphic parameters, feeding the Plan D lattice theorem `P_b(h)` and the log-connection extension clauses of PK 5.1.
3. Develop the Plan F Chern–Weil/measure comparison for top forms on a complex surface, connecting `PrimitiveUnitaryForm.traceTopCoeff_eq_pointwiseNormSq` and `MeasureEnergy` to the integrated curvature formula; then start the surface analytic existence theorem (M06 Proposition 6.1 zero-Higgs specialization) with explicit conditional interfaces.
4. For geometry-heavy stages B/G/H, decide whether to adopt PaperLib/TauCeti with a working CI cache setup or to vendor a small chart-local model over mathlib.

Each worker should own a distinct module. One integrator should handle the public imports, manifest, test file and this tracker. Move on through [Plan B–I](docs/Plan.md) until the endpoints are proved or concrete dependencies block further work.
