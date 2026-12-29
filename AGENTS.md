# Working on this project

The objective is to prove the two zero-Higgs parabolic results in [docs/Targets.md](docs/Targets.md) as used in the de Borbon–Panov papers. Start with [NEXT.md](NEXT.md) and [docs/Plan.md](docs/Plan.md). Use the versioned references there. A session should advance a mathematical proof, even when the full result will take many sessions.

## Build and review

* Use the committed toolchain and manifest. From the repository root run `lake exe cache get Mochizuki.lean` and `bash scripts/check.sh`. After importing a new mathlib module, refresh the targeted cache as needed. For fast iteration use `lake env lean path/to/File.lean` after building its imports.
* Write in namespace `Mochizuki`, using the Lean module system and narrow imports. Add each source under `Mochizuki/` as a `public import` in `Mochizuki.lean`. Put examples and `#print axioms` checks in `Tests/Check.lean`. Add focused checks for every major theorem. The script audits only the names listed there.
* Read the exact source hypotheses first. Include source numbers and conventions in module comments. Inspect the elaborated statements and give a nonvacuous instance or a regression test. Run the complete checks before reporting a result as verified.
* Keep mathlib as the default dependency until a concrete integration justifies adding a package. See [docs/Libraries.md](docs/Libraries.md). Reuse existing mathematics. Compare theorem types, normalization and transitive axiom dependencies before adoption.

## What counts as a proof

No proof holes, new axioms, opaque stand-ins, hidden assumptions in typeclasses or structures, unsafe proof shortcuts, or postulated analytic existence results in the completed theorems. The only allowed proof dependencies beyond definitions and theorems are the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Review both the theorem and its definitions. An axiom audit alone cannot detect vacuous formulations.

An intermediate reduction may take an honestly stated missing lemma as an explicit parameter. Name the reduction `…_of_…`, document its precise hypotheses and mark it **conditional** in `NEXT.md`. Do not count a wrapper that assumes the desired conclusion as mathematical progress. Leave unimplemented goals in Markdown until you can state them meaningfully with real objects. Do not weaken the endpoints to special cases without retaining the original goals.

## Checkpoints

Preserve other contributors' work. Check the latest branch state before writing. Prefer small, coherent, tested commits. When authorized and able, push each completed checkpoint to `main` using fast-forward updates. Never force-push. Before the session ends update `NEXT.md` with new declaration names, the build and axiom evidence, exact open dependencies, and the next executable task. Continue to the next independent proof when one track is blocked. Do not repeatedly regenerate plans or add repository machinery in place of proofs.
