# The two statements to formalize

Use the following versioned references throughout. Numbers for the book refer to the printed pages.

| Short name | Source | Sections used |
| --- | --- | --- |
| MY | [de Borbon–Panov, A Miyaoka–Yau inequality for hyperplane arrangements, v3](https://arxiv.org/abs/2411.09573v3) | §4.1, §4.2, §5.4 |
| PK | [de Borbon–Panov, Polyhedral Kähler metrics, v2](https://arxiv.org/abs/2510.17447v2) | §§2.2, 5.1–5.4 and Appendix A |
| M06 | [Mochizuki, Astérisque 309](https://www.numdam.org/item/AST_2006__309__R1_0/) · [PDF](https://www.numdam.org/item/AST_2006__309__R1_0.pdf) | §§2.2, 3.1–3.5, 4.3, 5.1, 6 and 9.2 |
| M07 | [Asymptotic behaviour of tame harmonic bundles, preprint](https://arxiv.org/abs/math/0312230) | PK cites the published Part 1 together with M06 for the logarithmic conclusion |

## Public endpoints

Let $X$ be a smooth irreducible complex projective variety, $D=\sum_{i\in I}D_i$ a reduced simple normal crossings divisor, $U=X\setminus D$, and $P$ an ample line bundle. Let $E_*$ be a locally abelian parabolic holomorphic vector bundle of positive finite rank on this pair, with finite sets of **real** weights, stable with respect to $P$. Write $C=\operatorname{par}c_1(E_*)$, $B=\operatorname{par}\mathrm{ch}_2(E_*)$, $p=c_1(P)$. Take $n=\dim_\mathbb C X\ge 2$ for the main development.

1. **`parabolicBG`** (MY 4.24). If $C=0$ in $H^2(X,\mathbb R)$, then
   $$b_P(E_*)=\int_X B\,p^{n-2}\le 0.$$
   M06 Theorem 6.5, pp. 67–68, more generally bounds this by $\int_X C^2p^{n-2}/(2\,\mathrm{rk}\,E)$. The stated specialization is sufficient.
2. **`existsCompatibleUnitaryLogConnection`** (PK 5.2). If $C=0$ and $B=0$ in real cohomology, there exists a logarithmic connection on the **given** $E$ along $D$ whose restriction to $U$ is flat and preserves a positive Hermitian metric, with the three compatibility properties below. The connection, metric, flatness and lattice extensions must refer to the same objects.

These are target names, not declarations already proved. A useful internal goal replaces $B=0$ by $b_P(E_*)=0$ while retaining $C=0$. M06 9.4, p. 92, assumes the two **numbers** $\operatorname{par}\deg_P(E_*)=b_P(E_*)=0$ for a stable regular filtered Higgs bundle and gives an adapted pluri-harmonic metric, unique up to positive scale. Vanishing classes imply the two numerical hypotheses by pairing. Prove the needed implication once. Avoid any converse by definition.

For $\theta=0$ every subsheaf is invariant, every graded Higgs residue has zero nilpotent part, and the harmonic bundle connection is the Chern connection. Its flatness on $U$ still leaves a boundary argument. See [Boundary.md](Boundary.md). No categorical equivalence, arbitrary Higgs fields, converse, polystable decomposition or uniqueness is required by either endpoint. A proof route may use uniqueness internally.

**Curves.** PK Example 1.2 includes $\mathbb P^1$. Give the curve version its own statement assuming parabolic degree zero, with no $n-2$ exponent (M06 Proposition 2.8). For the point arrangement on $\mathbb P^1$ it suffices to treat the tangent line with the sum of weights equal to two. Never interpret natural-number subtraction as a dimension hypothesis.

## Data with geometric content

* Use a finite set $I$ and local holomorphic coordinates with components through a point exactly $z_1=0,\ldots,z_k=0$. Model all intersections, including disconnected ones. A flag on a fibre alone supplies none of the required local freeness or gluing.
* On $D_i$ take increasing right-continuous filtrations by holomorphic subbundles $F^i_t$ with finitely many jumps. The lattice $E^i_t$ is the inverse image of $F^i_t$ under reduction of $E$ modulo $E(-D_i)$. In particular $E^i_t/E(-D_i)=F^i_t$ as a sheaf supported on $D_i$, using the single component as in MY (4.1).
* Define $F^i_{<t}=\sum_{s<t}F^i_s$ on the fixed flag, $G^i_t=F^i_t/F^i_{<t}$. Use a finite support of jumps and prove the result independent of extra indices. For a component $Z$ of $D_i\cap D_j$, put
  $$G^{ij}_{a,b,Z}=\frac{F^i_a\cap F^j_b}{(F^i_{<a}\cap F^j_b)+(F^i_a\cap F^j_{<b})}\bigg|_Z,$$
  taking intersections after restriction. Local abelianness means that on each stratum $D_J$, locally on that stratum, there is a simultaneous holomorphic splitting into multiweight summands. Each step is the sum indexed by the corresponding coordinate inequality. See M06 3.12 and MY 4.8, 4.13, 4.15. Pointwise bases without regularity do not suffice.
* For a saturated coherent subsheaf $S\subset E$ require $E/S$ torsion-free. Give $S$ the induced filtration by intersection, use generic ranks on each $D_i$, and compute $c_1(S)$ via its reflexive determinant. The test ranges over **every** $0<\mathrm{rk}\,S<\mathrm{rk}\,E$. Work on the locally free locus and justify ignoring the exceptional set for degree. Define $\operatorname{par}\deg_P(S_*)=\int_X \operatorname{par}c_1(S_*)p^{n-1}$ and $\mu_P$ by division by rank. Require strict slope inequality. Prove its equivalence at $C=0$ to negative parabolic degree for every test object (MY 4.18–4.22).

## Weight zero and the upper endpoint

For the arrangement applications the fixed flags are tested at $0<t\le 1$. On a component over $L$, MY (4.15)–(4.16) and PK (5.5) give

$$a_L=\frac{\sum_{H\supseteq L}a_H}{\operatorname{codim}L},\qquad
F^L_t=\begin{cases}\pi^*TL&t<a_L,\\ E|_{D_L}&t\ge a_L.\end{cases}$$

The $a_H$ are deficits $1-\alpha_H$ and $0<a_L<1$. A possibly nonzero initial subbundle persists for every small positive $t$. Record it at weight **zero**, with zero residue on it. It contributes zero to the weighted Chern sums. Testing only the positive jumps loses the kernel computation in PK 5.14.

Store these weights in $[0,1)$, and in M06 choose a cut $\max W_i<c_i<1$ so $W_i\subset(c_i-1,c_i]$. The fixed bundle corresponds to the lattice at $c$. Retrieve the original flags using $E\cap E_{c[i:=t]}$. The untruncated periodic family has $E_{\mathbf b-\mathbf e_i}=E_{\mathbf b}(-D_i)$. That family's value at $t=1$ can be larger than $E$ in the zero direction. An actual jump at 1 is allowed in a different cut with no zero jump. Changing a weight representative by an integer also changes the corresponding lattice. Never count both 0 and 1 for the same monodromy eigenline. Prove the dictionary with a general interval $(c_i-1,c_i]$ before claiming full generality. M06 §§3.1–3.2 and MY Remark 4.3 explain the two descriptions.

## Chern classes and numerical pairings

Let $d_i=[D_i]$, $r^i_a=\mathrm{rk}\,G^i_a$, $r^{ij}_{a,b,Z}=\mathrm{rk}\,G^{ij}_{a,b,Z}$, and $\iota_i:D_i\hookrightarrow X$. Use M06 (10) and PK (5.1)–(5.3) with real coefficients.

$$C=c_1(E)-\sum_{i,a}a\, r^i_a d_i.$$

$$\begin{aligned}
B={}&\mathrm{ch}_2(E)-\sum_{i,a}a\,(\iota_i)_*c_1(G^i_a)
+\tfrac12\sum_{i,a}a^2 r^i_a d_i^2\\
&+\tfrac12\sum_{i\ne j}\sum_{Z\in\mathrm{Irr}(D_i\cap D_j)}
 \sum_{a,b}ab\,r^{ij}_{a,b,Z}[Z].
\end{aligned}$$

Here $\mathrm{ch}_2=(c_1^2-2c_2)/2$. The last sum uses ordered pairs. For unordered pairs omit the factor $1/2$. The simplified $d_i d_j$ formula needs constant rank over all components or a separate sum. The first correction to the second Chern character uses a Gysin map. Do not multiply by a second divisor class after applying it.

Define the finite arithmetic first over real vector spaces, then prove that the actual cohomology classes, products, pushforwards and fundamental-class evaluations supply its inputs. The degree-four class and its pairing have different types. A rank-one regression test gives $B=\frac12 C^2$ including the mixed term. A split sum of lines should give the sum of their characters.

## Output of PK 5.2

Model a holomorphic Leibniz operator $E\to E\otimes\Omega^1_X(\log D)$, with $\nabla=d-\Omega$ and $R_i$ the coefficient of $dz_i/z_i$ in $\Omega$ restricted to $D_i$. Require curvature zero on $U$ and a smooth positive Hermitian metric there preserved by parallel transport. No nonsingular unitary metric on all of $X$ is asserted. Prove all of PK Definition 5.1.

1. $R_i(F^i_t)\subseteq F^i_t$ for every step.
2. $R_i$ acts by $t$ on $G^i_t$. Equivalently $(R_i-t\,\mathrm{id})F^i_t\subseteq F^i_{<t}$, with the zero step included in our formulation.
3. The **same** connection on $U$ extends as a logarithmic connection on each $E^i_t$. This is a condition on sections in all tangent directions. A residue matrix on each fibre alone cannot witness it.

## Where the results are used

* MY 4.29, 4.32 and 5.1 supply the geometric hypotheses for $E=\pi^*T\mathbb P^n$ and ample $P_k$ for all large $k$. MY (5.28)–(5.29) applies BG at those $k$ and bounds the top coefficient of the resulting polynomial, identified via Lemma 5.17. No ampleness of $\pi^*\mathcal O(1)$ on the blowup is needed.
* PK 5.6, 5.11 and 5.12 supply **class** vanishing, followed by 5.13. A zero leading coefficient by itself is insufficient. For a hyperplane transform, $T=\pi^*TH$ has codimension one. The two graded actions give $\ker R=T$ and $\mathrm{tr}(R)=a_H$ as used in 5.14. Descent, holomorphic residues downstairs, torsion-freeness and the metric criterion (PK 2.25) are subsequent results.
* If the only desired result is the numerical arrangement inequality, [de Borbon–Panov, arXiv:2601.15430](https://arxiv.org/abs/2601.15430) offers a separate balanced-frame proof. The two parabolic results above remain the goals of this repository.
