# Prompt for Open Math OS

```text
Work in https://github.com/MdeBorbon/mochizuki on the latest main. Implement the Lean 4 proofs, starting from the existing checked code. Read AGENTS.md, NEXT.md, docs/Targets.md and docs/Plan.md. Follow the latest NEXT.md if this prompt is stale.

The endpoints are de Borbon–Panov arXiv:2411.09573v3 Theorem 4.24 and arXiv:2510.17447v2 Theorem 5.2 with all three clauses of Definition 5.1, including extension on every specified lattice. Use real weights, the weight-zero initial piece, the sign ∇ = d − Ω, and zero Higgs field. Preserve the distinction between cohomology classes and characteristic numbers.

Run lake exe cache get Mochizuki.lean and bash scripts/check.sh. Start by implementing the induced map on Flag.Gr and the graded-action equivalence in NEXT.md. Then prove the punctured-disc growth lemma and continue through the plan. For the surface proof exploit graded semisimplicity at θ = 0 and Mochizuki Proposition 6.1. Prove its analytic inputs. For higher dimension check restriction, lifting and unitarity separately. Use docs/Libraries.md to test existing Hermitian–Einstein APIs before duplicating them.

No sorry, admit, new axioms, concealed theorem assumptions or vacuous definitions. Label reductions with explicit missing inputs as conditional. Audit #print axioms and theorem statements. Keep working beyond the first milestone. At each tested checkpoint update NEXT.md, commit and push to main if available. Preserve existing work. Report the last commit, verified declarations, tests, remaining dependencies and the next precise proof task.
```
