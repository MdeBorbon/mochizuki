# Mochizuki in Lean 4

A project to prove the two parabolic bundle results used by Martin de Borbon and Dmitri Panov. The common setting is a smooth complex projective variety, a simple normal crossings divisor, real weights, a locally abelian parabolic vector bundle and **zero Higgs field**.

| Goal | Input in addition to stability and vanishing parabolic first Chern class | Output |
| --- | --- | --- |
| [Miyaoka–Yau, Theorem 4.24](https://arxiv.org/pdf/2411.09573v3#page=40) | An ample polarization P, dimension at least two | The pairing of par-ch₂ with c₁(P)ⁿ⁻² is nonpositive |
| [Polyhedral Kähler, Theorem 5.2](https://arxiv.org/pdf/2510.17447v2#page=48) | Vanishing par-ch₂ as a class | A flat unitary logarithmic connection satisfying **all three** clauses of Definition 5.1 |

The second goal includes extension on the given lattices and the residue action, including the weight-zero tangent directions needed in Lemma 5.14. The first goal is useful even when the second Chern character does not vanish.

**Status.** Both global results are open in this project. The reference is [Mochizuki, Astérisque 309 (2006)](https://www.numdam.org/item/AST_2006__309__R1_0/), especially §§3–6 and 9.2. We aim for proofs checked by Lean, with any intermediate conditional results explicitly identified.

## Start here

| File | Purpose |
| --- | --- |
| [Targets](docs/Targets.md) | Statements, signs, weight intervals, Chern formulas and exact application sites |
| [Plan](docs/Plan.md) | Dependencies, surface proof, higher-dimensional induction and exit tests |
| [Boundary](docs/Boundary.md) | Direct unitary argument for the logarithmic extension |
| [Lifting](docs/Lifting.md) | Proposed alternative to the higher-dimensional gluing in §9.2 |
| [Libraries](docs/Libraries.md) | Versioned mathlib, Tau Ceti and PaperLib sources, with an integration experiment |
| [Next proof](NEXT.md) · [Agent instructions](AGENTS.md) · [Open Math OS prompt](OPEN_MATH_OS.md) | Current verified results and the next implementation task |

## What is proved

The [Lean project](Mochizuki.lean) contains finite increasing flags over complex vector spaces, strict lower steps and graded quotients. It proves that the graded residue conditions for the two-step flag imply the required kernel and trace in codimension one. A separate module handles integer lattice orders, including the weight-zero endpoint. The proofs concern local algebra. Neither the adapted metric nor the geometric logarithmic connection has been constructed.

## Build

Install [elan](https://github.com/leanprover/elan). Use the checked-in Lean 4.37.0 toolchain and matching mathlib manifest. From the project root run

```bash
lake exe cache get Mochizuki.lean
bash scripts/check.sh
```

The [workflow](.github/workflows/lean.yml) runs the build, endpoint examples and explicit axiom checks in [Tests/Check.lean](Tests/Check.lean). [View GitHub Actions](https://github.com/MdeBorbon/mochizuki/actions/workflows/lean.yml).
