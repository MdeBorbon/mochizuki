# Lean libraries and how to reuse them

## Working baseline

The main Lake project uses Lean and mathlib **v4.37.0**. It imports the small set of mathlib modules needed for the current proofs. Commit the manifest with any future dependency change. Do not run `lake update` as a routine build step.

The following sources were checked at the indicated versions. Only the default mathlib project is tested by this repository's CI. The other entries are candidates for integration. A definition of a metric or stability condition says nothing about the existence of solutions.

| Source | Reusable content | What remains |
| --- | --- | --- |
| [mathlib vector bundles](https://github.com/leanprover-community/mathlib4/tree/v4.37.0/Mathlib/Geometry/Manifold/VectorBundle) | `VectorBundle`, `ContMDiffVectorBundle`, sections, local frames, Hom, pullback, `CovariantDerivative` and metric compatibility | Use complex differentiability for holomorphic transitions and the underlying real smooth bundle for the connection |
| [mathlib sheaves](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Algebra/Category/ModuleCat/Sheaf/LocallyFree.lean) | Locally free sheaves of modules | Link to the analytic bundle of sections, divisorial modifications, induced flags and saturation |
| [mathlib complex analysis](https://github.com/leanprover-community/mathlib4/blob/v4.37.0/Mathlib/Analysis/Complex/RemovableSingularity.lean) | `Complex.differentiableOn_update_limUnder_of_isLittleO`, Cauchy integrals, analytic and meromorphic order APIs | Scalar growth criterion in both directions, then parameter dependence and extension on crossings |
| [Tau Ceti on curvature](https://github.com/TauCetiProject/TauCeti/blob/v4.37.0/TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/Curvature/Tensor.lean) and [Dolbeault](https://github.com/TauCetiProject/TauCeti/blob/v4.37.0/TauCeti/Geometry/Manifold/DifferentialForm/Dolbeault/Complex.lean) | `CovariantDerivative.curvatureTensor` and `TauCeti.dolbeaultComplex` | Relate the holomorphic, logarithmic and smooth models and prove the exact form of Chern–Weil needed here |
| [Tau Ceti on normal crossings](https://github.com/TauCetiProject/TauCeti/blob/v4.37.0/TauCeti/AlgebraicGeometry/NormalCrossings/Strict.lean) | Scheme-theoretic `SNCData`, strata and transversality | An analytic SNC chart and a comparison theorem are still needed |
| [PaperLib, HermitianEinstein](https://github.com/google-deepmind/formal-papers/blob/v4.37.0/PaperLib/Geometry/ComplexGeometricAnalysis/SlopeStability/HermitianEinstein.lean) | `TauCeti.holomorphicDbar`, `IsBundleChernConnection`, `kahlerCurvatureEnd`, `IsHermitianEinsteinMetric` and `AdmitsHermitianEinsteinMetric` | Supply genuine holomorphic transition data, the adaptedness condition, singular estimates, existence and the integral identities |
| [PaperLib, HermitianYangMills](https://github.com/google-deepmind/formal-papers/blob/v4.37.0/PaperLib/Geometry/ComplexGeometricAnalysis/HermitianYangMills.lean) and [ChernConnection](https://github.com/google-deepmind/formal-papers/blob/v4.37.0/PaperLib/Geometry/Complex/ChernConnection.lean) | Pointwise Kähler contraction, subbundle inequalities and Hermitian bundle calculations | Compare metric, curvature and sign conventions. Check whether a lemma assumes a smooth subbundle where a saturated subsheaf is needed |

The strongest direct match found was PaperLib's general Hermitian–Einstein **predicate**. No proof of the required parabolic existence theorem or the two complete endpoints was located. This is a source survey, not a claim about all Lean projects.

## First integration experiment

[PaperLib v4.37.0](https://github.com/google-deepmind/formal-papers/blob/v4.37.0/lake-manifest.json) pins Tau Ceti `8da081f38942c3b2b4930ac863f772106d6ef9d8` and mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The second is the same revision used here. To check the APIs without changing the main package, use a separate work directory with adequate disk space.

```bash
git clone --depth 1 --branch v4.37.0 --filter=blob:none https://github.com/google-deepmind/formal-papers.git
cd formal-papers
lake exe cache get
lake build PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
lake env lean --stdin <<'LEAN'
import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
#check TauCeti.contMDiffVectorBundle_restrictScalars_real
#print TauCeti.IsBundleChernConnection
#print TauCeti.IsHermitianEinsteinMetric
#print TauCeti.AdmitsHermitianEinsteinMetric
#print axioms TauCeti.kahlerCurvatureEnd_eq_zero_of_curvatureTensor_eq_zero
LEAN
```

If this passes and a project module will use it, add the following dependency to a test branch of the root package. Update the manifest, inspect the diff, and check the cache setup and CI resource use before adopting it. Keep the algebra independent of geometric imports.

```toml
[[require]]
name = "PaperLib"
git = "https://github.com/google-deepmind/formal-papers"
rev = "v4.37.0"
```

Import specific files, as the top-level modules may be empty. Start with a trivial holomorphic line mapping into the Hermitian–Einstein API on an open Kähler chart, and show that the definitions genuinely compute its connection and zero contraction. In particular check the following.

* Require `ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)` for the holomorphic bundle. Establish the real smooth restriction, the fibre complex structure and invariance of the real metric under multiplication by $i$. A smooth connection on a real vector bundle alone has fewer conditions.
* Inspect the definition of the Kähler contraction. Flatness implies zero contraction. The converse in the present problem needs the surface energy argument.
* [PaperLib's README](https://github.com/google-deepmind/formal-papers#formalization-accuracy-expect-mistakes) describes its use of `@[megatheorem]` declarations backed by private axioms. Check actual theorem types, implicit hypotheses and transitive axiom reports. No extra axioms are acceptable for a completed result here.

## A separate newer option

The [Tau Ceti snapshot main-2026-12-27](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-27/lean-toolchain) uses Lean **v4.38.0-rc2**. Its [holomorphic Chern connection](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-27/TauCeti/Geometry/Manifold/VectorBundle/Holomorphic/ChernConnection.lean) contains `TauCeti.chernConnection`, the local Gram matrix formula and curvature of type $(1,1)$. It also has [ordinary principal-bundle Chern–Weil products](https://github.com/TauCetiProject/TauCeti/blob/main-2026-12-27/TauCeti/Geometry/Manifold/FiberBundle/Principal/ChernWeil/Product.lean). These do not account for parabolic boundary terms. Test this snapshot separately if construction of the Chern connection becomes the main obstacle. Do not silently mix it with the stable PaperLib pins.
