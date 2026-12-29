# Next proof session

## Verified starting point

[GitHub Actions run 52505135395](https://github.com/MdeBorbon/mochizuki/actions/runs/52505135395) checked the Lean sources at [335bd5b](https://github.com/MdeBorbon/mochizuki/commit/335bd5bc15c4b07e4e210be225945bba628e4ef6). All three modules built. The five axiom reports in [Tests/Check.lean](Tests/Check.lean) contained only `propext`, `Classical.choice` and `Quot.sound`.

* [Flag.lean](Mochizuki/Parabolic/Flag.lean) defines `Flag`, `lower`, `Gr` and `GradedAction`. It proves preservation, identifies the two steps and derives `Flag.hyperplane_residue` from the graded actions.
* [Residue.lean](Mochizuki/Parabolic/Residue.lean) proves `TwoStepResidue.kernel_eq`, `quadratic` and `trace_eq` by a quotient factorization. This gives the fibre identities used in PK 5.14 once the geometric residue is supplied.
* [LatticeOrder.lean](Mochizuki/Parabolic/LatticeOrder.lean) proves periodicity, the shifted residue interval, the cut test and the fixed-lattice exponent. Tests distinguish weight zero at level one from the untruncated periodic family.

No geometric existence assumption is declared in this package. Both principal theorems are open. The status of PaperLib and Tau Ceti is source inspection only.

## First assignment

1. Read `AGENTS.md`, [Targets](docs/Targets.md) and the current source. Reproduce the checks.
2. In `Mochizuki/Parabolic/GradedMap.lean` define `Flag.Preserves F A` by invariance of every step. Prove preservation of `F.lower t` using a comap or an induction on the supremum. Restrict `A` to `F.step t` and use `Submodule.mapQ` to construct `Flag.gradedMap` on the existing quotient `F.Gr t`.
3. Prove `Flag.gradedMap_mk`, and for a preserving map prove
   `F.GradedAction A ↔ ∀ t : ℝ, F.gradedMap A h t = (t : ℂ) • LinearMap.id`.
   Use the image of representatives and the kernel of `mkQ`. Show separately that `GradedAction` supplies `Preserves`. No choice of splitting should be needed.
4. Prove `Flag.twoStep_gradedAction_iff` for $a>0$. The forward implication already exists. For the reverse, check levels $0$ and $a$, and apply `lower_eq_of_not_mem` with preservation elsewhere. Add the matrix and negative tests in [Plan A](docs/Plan.md). Import the module, inspect dependencies, build, checkpoint and continue.
5. Next take the single-variable removable-singularity lemma in [Plan D](docs/Plan.md). For every real $q$ and holomorphic $f$ on a punctured disc, prove the equivalence of $|f(z)|=O(|z|^{q-\epsilon})$ for every positive $\epsilon$ and a holomorphic factorization $f=z^{\lceil q\rceil}g$ near zero. Use the little-o shortcut there. Cover positive, zero and negative orders. Keep the value at zero unconstrained on the punctured side.

## Independent tasks if several workers are available

* Prove the bigraded splitting and rank lemmas of Plan A in `Parabolic/DoubleGrade.lean`.
* Run the isolated [PaperLib experiment](docs/Libraries.md), then construct a trivial Hermitian line on a chart and test connection compatibility. Do not change the common pin without a working build.
* Develop the surface energy calculation of Plan F in a fixed orthonormal basis, then the measure-theoretic zero-energy lemma with explicit integrability and full support.

Each worker should own a distinct module. One integrator should handle the public imports, manifest, test file and this tracker. Move on through [Plan B–I](docs/Plan.md) until the endpoints are proved or concrete dependencies block further work.
