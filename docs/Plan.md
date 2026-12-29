# Implementation plan

The objective is a Lean proof of the two statements in [Targets.md](Targets.md). Most of the work is upstream of the final application. The hardest pieces are the analytic existence theorem on an open surface and the restriction and lifting arguments in higher dimension. A proof of either endpoint must have actual geometric inputs, with every essential implication discharged.

## Dependency order

| Stage | Depends on | Deliverable and test |
| --- | --- | --- |
| A. Fibre and local order algebra | mathlib | Graded action, double grades, splitting, ceiling laws, sign and endpoint tests |
| B. Analytic and algebraic foundations | [library checks](Libraries.md) | One holomorphic bundle and its sheaf of sections, an SNC pair, a metric and its Chern connection on the complement |
| C. Parabolic data | A, B | Component lattices, multi-index extension, subobjects, real Chern classes and slope, compatible with restrictions |
| D. Boundary theorem | A, B, C | Adapted flat Chern metric implies all three clauses of PK 5.1 |
| E. Surface metric | B, C | Zero-Higgs specialization of M06 Proposition 6.1, analytic proof included |
| F. Surface energy | B, E | Surface BG and vanishing curvature, then D gives the surface PK theorem |
| G. Restriction | B, C | Stable transverse high sections with the correct Chern-number scaling |
| H. Higher dimension | D, F, G | BG by cutting down, flat unitary logarithmic connection by lifting |
| I. Applications | F, H | MY 4.24 and PK 5.2 in reusable form, plus checks against the arrangement flags and polarizations |

Start A and the single-variable part of D immediately. Run B as an independent integration task. Begin the finite arithmetic of C in parallel. In E, separate the PDE proof from the singular metric estimates and the cohomological Chern–Weil comparison. F can be developed conditionally with explicit assumptions while E is open.

## A. Finite flags and local orders

Work under `Mochizuki/Parabolic/`. Reuse the existing `Flag`, `TwoStepResidue` and `latticeOrder`. The fibre API allows arbitrary real levels. Impose a common cut and rank conditions in the geometric layer.

1. Define the actual endomorphism of `F.Gr t` induced by `A` using preservation of both steps. Prove its equality to scalar multiplication iff $(A-t)F_t\subseteq F_{<t}$, with preservation stated where needed. Prove the converse to `Flag.twoStep_residue`.
2. Define a double grade as the quotient of the intersection by the sum of the two lower intersections. Prove symmetry up to linear equivalence. For a common adapted basis, identify it with the span of basis vectors carrying the prescribed pair of weights. Generalize to a finite family on a stratum.
3. Prove additivity of graded ranks, telescoping to the ambient dimension. Test a repeated-weight plane, the zero initial space, a full initial space, two transverse flags, nested flags and three distinct lines in dimension two with no common splitting.
4. Show periodicity for arbitrary integer shifts and monotonicity of the lattices. Keep the literal positive endpoint $t=1$ test.

**Exit test.** Instantiate the results on $\mathbb C^2$ with initial line $\mathbb C e_1$ and matrix with first column zero and second column $(u,a)$. The kernel and trace must be independent of $u$. Include a negative test where the initial action is nonzero.

## B. Choose one model for each object

1. Test the pinned external modules in [Libraries.md](Libraries.md). Keep the algebra independent. Fix manifold universes and write one concrete example before any broad API. Distinguish complex-differentiable transition maps from smooth real transitions commuting with multiplication by $i$.
2. Define a smooth projective complex pair via actual geometric data. One approach starts with a projective embedding and a smooth complex submanifold with holomorphic SNC charts. Another uses a smooth projective scheme with its analytification. Record a comparison map for the chosen model. If using both, prove the comparisons used for saturated subsheaves, degree, pullback and holomorphic sections. Do not encode projectivity, ampleness or stability by free Booleans.
3. Build the sheaf of holomorphic sections, subbundles, restriction, tensoring by Cartier divisors, locally free quotients, torsion-free coherent sheaves, double duals and saturation to the extent needed. Work locally in frames and prove changes of frame. A local free presentation plus a proved gluing lemma is an acceptable starting point.
4. Construct $\Omega_X^1(\log D)$ from $dz_i/z_i$ and the regular differentials. Prove coordinate change and the residue sequence, the Leibniz rule, the curvature tensor, restriction to $U$ and compatibility between the holomorphic and smooth connections. Test the trivial line and an elementary modification by $z$.
5. On $U$ represent a smooth positive Hermitian metric and its unique Chern connection. Check the sign of the connection matrix with the rank-one example. Prove that flatness gives holomorphic parallel frames locally, and derive unitary monodromy. Use a real smooth Kähler base with the induced complex structure for contractions.

**Exit test.** Give a nonempty geometric instance in a chart with one divisor, then two coordinate divisors, and a compact test on a projective line. Check transitions on an actual overlap.

## C. From one component to stability and Chern numbers

1. Construct the single-component filtered lattices as preimages under reduction. In an adapted frame identify their free generators. Construct all $\mathbf b$ by periodicity and intersections, recovering the original bundle at the chosen cut. Prove the stratum splitting needed by M06 Definition 3.12. Treat simultaneous extension of frames from strata to the ambient bundle as a lemma whenever it is used.
2. Define the induced filtration of an arbitrary saturated subsheaf off a codimension-two exceptional set and prove independence of generic degree data. Establish slope comparisons and equivalence with MY 4.22. A test of all subbundles alone is insufficient.
3. Implement the finite formulas of [Targets.md](Targets.md). Keep cohomological operations and evaluations typed separately. Use honest Chern classes via a proven model, for instance Chern–Weil representatives compared to cohomology, plus divisor and Gysin classes. Prove pullback identities under transverse restriction, projection formula, vanishing-class implications and invariance under admissible changes of truncation.
4. Specialize to $E=\pi^*T\mathbb P^n$, $F^L_{<a_L}=\pi^*TL$. Show the single weighted rank is $a_L\operatorname{codim}L$. For the mixed term use MY §§4.3–4.5 and check against PK (5.6) after the CY relation. The arrangement-specific intersection ring can remain a downstream development.

**Exit test.** A parabolic line on a surface yields $B=C^2/2$. Verify a split sum and a possibly disconnected intersection of two components. The unweighted case must reduce to ordinary degree and Chern character.

## D. Boundary analysis

Follow [Boundary.md](Boundary.md). An economical first theorem uses the existing removable-singularity result. If $m=\lceil q\rceil$, take $0<\epsilon<1+q-m$. Then $g(z)=z^{-m}f(z)$ satisfies $g=o(|z|^{-1})$ at zero. This implies removability, even when $q$ is an integer. Use a punctured neighbourhood, so the arbitrary value at zero is irrelevant. Prove the converse by local boundedness of the holomorphic factor.

**Exit test.** The same connection extends on $E$ and every $E^i_t$, with residue action on each graded piece. Supply either a proof in several variables or a codimension-two extension argument. A proof on the punctured disc alone is a milestone.

## E. Analytic existence on surfaces

The shortcut is specific to $\theta=0$. M06 Definition 3.25 requires semisimplicity of the **Higgs residues on the grades**, automatic here. Thus M06 Proposition 6.1 applies directly, without perturbing the weights or passing to a limiting harmonic bundle in Chapters 7–8 and §9.1. This saves work, but Proposition 6.1 has substantial dependencies.

1. **Base metric.** Formalize §4.3.1, Proposition 4.11 and Lemma 4.14. Choose an interior cut and $\epsilon=1/m$ with $10\epsilon$ below the positive gap including the cut endpoints. Construct $\omega_\epsilon$ and prove finite volume, the exhaustion bounds and the bounded-subsolution estimate and rigidity of Condition 2.1. If relying on ampleness of $D$ there, add a transverse divisor of sufficiently high degree with one zero weight, verify unchanged stability and Chern data, then remove it. For a flat solution show its residue vanishes, the connection extends regularly and the preserved metric extends by local parallel frames.
2. **Initial metric.** In split charts use the weight factors $|z_i|^{-2a}$ for squared norms. Globalize with the estimates of §4.3, not an arbitrary partition of unity. Prove adaptedness, bounded curvature, integrability and the singular Chern–Weil formulas (Lemmas 4.15–4.16, Proposition 4.18). Include cutoffs, boundary limits and intersections.
3. **Stability comparison.** Use §§4.3 and 6.1, especially Lemmas 4.19–4.20. For a saturated analytic subsheaf on $U$, relate finite $L^2$ derivative of the orthogonal projection to extension over $D$, and identify the induced degree with the parabolic degree. Treat the infinite-energy case in the analytic degree inequality.
4. **Trace normalization.** Prove the bounded scalar Poisson correction and derivative bounds of Lemma 6.2 at reciprocal-integer cone angles, then Lemma 6.3. Check the orbifold regularity needed by the scalar equation. This step ensures constant contracted trace.
5. **Simpson's analytic theorem.** Prove M06 Proposition 2.5 for $\theta=0$. Its external input is [Simpson, 1988, Theorem 1](https://doi.org/10.2307/1990994). Break out exhaustion and boundary-value analysis, nonlinear heat flow, uniform bounds from stability, weak subbundle regularity for a possible destabilizing projection, compactness, smooth interior estimates and passage to a limit. Audit the exact analytic hypotheses of every cited result. Obtain a mutually bounded metric, fixed determinant, the $L^2$ estimate, vanishing trace-free contraction, and the integral identities (2)–(3). Prove convergence and the needed inequalities at infinity. An ordinary compact Hermitian–Einstein theorem does not supply this package.
6. **Assembly.** Combine the fixed determinant with constant contracted trace, transport the Chern–Weil identities and use mutual boundedness for all growth lattices. Derive the zero-degree specialization of Proposition 6.1. Mark any theorem parameterizing step 5 as conditional until it is instantiated by a proof.

## F. Extract both surface conclusions from one identity

Fix the complex orientation and the Hilbert–Schmidt norm from the negative trace pairing on skew-Hermitian endomorphisms. By M06 (43), zero degree makes the Einstein constant zero. The full curvature $F$ is then a primitive skew-Hermitian $(1,1)$-form, hence anti-self-dual on a Kähler surface. Prove the pointwise identity in a unitary coframe. With M06 p. 66 normalization,

$$2\int_X B=\left(\frac{i}{2\pi}\right)^2\int_U\mathrm{tr}(F\wedge F),\qquad
 -8\pi^2\int_X B=\int_U |F|^2\,dV_{\omega_\epsilon}.$$

Check sign and factor with a concrete primitive form. Typed top-form integration must match the measure in the energy integral. In Lean a nonintegrable function can have integral zero, so carry integrability explicitly. Nonnegativity yields BG. At equality use integrability, continuity and positivity of volume on every nonempty open set to get pointwise zero curvature. Invoke D. Vanishing contracted curvature alone is insufficient.

## G. Stable restriction

Prove the required direction of M06 Proposition 3.29 (§3.4) for this class of filtered bundles. Establish Bertini transversality, openness for the generic family and the stability restriction argument. Do not replace parabolic stability by ordinary stability of the underlying bundle. For a smooth transverse $Y\in|mP|$, $m>0$, verify restriction of the parabolic Chern classes and $b_{P|Y}(E_*|Y)=m\, b_P(E_*)$ when $\dim Y\ge2$. Iterate to a surface. Divide by the positive product of degrees for BG. For class vanishing pull back both classes. This supplies all the input to the lower-dimensional PK theorem.

## H. Lift the flat connection

Restriction alone gives no connection on $X$. Two routes are available. Select one after testing the cohomology and topology prerequisites.

* **Source route.** Follow M06 Theorem 9.4, §9.2, pp. 92–95, specialized to $\theta=0$. Prove uniqueness on stable restrictions (Proposition 5.2), compatibility on transverse intersections, coherence of scalar choices, existence of enough good sections, independence of the induced local transports, regularity and extension across the exceptional locus, then adaptedness (including Lemma 9.5 and reflexive extension). Apply D. Each gluing assertion needs a proof.
* **Proposed direct route.** Test the [logarithmic lifting argument](Lifting.md) via negative twists and Lefschetz. This may avoid some hard gluing analysis. It is a mathematical proposal with separate prerequisites. A failed comparison or vanishing lemma should be recorded and the source route kept available.

## I. Final audit

1. State the endpoints over concrete geometric objects with only the hypotheses of [Targets.md](Targets.md). Instantiate at a nontrivial divisor and a split example as a check of definitions. Provide a separate curve result or explicitly retain the dimension bound.
2. Check that a proof of MY (5.28) for every sufficiently large $k$ uses only the BG endpoint and the arrangement inputs. For PK 5.13 check the origin of each hypothesis and derive the reference fibre identities in PK 5.14.
3. Use `#print` to review statements and `#print axioms` on the endpoints and major dependencies. Require only `propext`, `Classical.choice` and `Quot.sound` or a subset. Read all structures in the theorem types for concealed conclusions or inconsistent fields. Rebuild from a fresh checkout.
