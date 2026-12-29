# From an adapted flat metric to a logarithmic connection

This is a proposed direct proof of the boundary step for zero Higgs field. Its role is to replace the general asymptotic theory invoked in PK §5.1 by local analysis of a unitary flat bundle. Only the order arithmetic and some fibre algebra are implemented so far.

## 1. State adaptedness before proving extension

Let $E_{\mathbf b}$ be the prescribed meromorphic lattices obtained from the parabolic bundle by elementary modifications, intersection and periodicity. For every real multi-index $\mathbf b$, define $\mathcal P_{\mathbf b}(h)$ by holomorphic sections on the complement satisfying, locally on smaller polydiscs, for **every** $\epsilon>0$,

$$\|s\|_h\le C_\epsilon\prod_{i=1}^k |z_i|^{-b_i-\epsilon}.$$

Constants may depend on the section, the smaller neighbourhood and $\epsilon$. Use the norm here and double the exponents if passing to its square. Prove invariance under multiplying the local equations by units and under mutually bounded changes of metric. Adaptedness means equality of the two subsheaves via the identity on $U$ for every $\mathbf b$ (M06 §3.5, Definition 3.34). There is no given meromorphic extension of a general section at this stage.

## 2. Compute the local lattice

On $(\Delta^*)^k\times\Delta^{n-k}$, construct a parallel orthonormal frame upstairs on the logarithmic cover. Flatness gives path independence upstairs and unitarity makes the deck transformations unitary. They commute. Prove simultaneous unitary diagonalization and choose eigenangles $\alpha_{ij}\in(c_i-1,c_i]$ for a positive loop in coordinate $i$. For a multivalued horizontal eigenvector $v_j$ with multiplier $\exp(2\pi i\alpha_{ij})$, the frame

$$e_j=\prod_i z_i^{-\alpha_{ij}}v_j$$

is single-valued, holomorphic because the connection induces the given holomorphic structure, and orthogonal. Its norm is $\prod_i |z_i|^{-\alpha_{ij}}$. With the PK convention,

$$\nabla e_j=-\sum_i\alpha_{ij}\frac{dz_i}{z_i}\otimes e_j.$$

For $s=\sum f_j e_j$ orthogonality gives individual coefficient bounds. The desired formula is

$$\mathcal P_{\mathbf b}(h)=\bigoplus_j \mathcal O\,
  \left(\prod_i z_i^{m_{ij}}\right)e_j,\qquad m_{ij}=\lceil\alpha_{ij}-b_i\rceil.$$

First prove the scalar punctured disc lemma. If $|f(z)|\le C_\epsilon |z|^{q-\epsilon}$ for every $\epsilon>0$, a Laurent coefficient of order $\ell<\lceil q\rceil$ is bounded by $C_\epsilon r^{q-\epsilon-\ell}$ on circles. Choose $0<\epsilon<q-\ell$ and let $r\downarrow0$. This includes the integral case $q\in\mathbb Z$. Conversely, a holomorphic coefficient after division by $z^{\lceil q\rceil}$ is locally bounded and gives the required estimates. Prove the version with holomorphic parameters using the integral formula, then iterate on product tori or use the several-variable Laurent expansion. Local bounds must be uniform on smaller parameter discs. Check both inclusions as sheaves.

In particular $\mathcal P_{\mathbf c}(h)=\bigoplus_j\mathcal O e_j=E$ by adaptedness. This identifies the frame with the actual extension. An isomorphism solely over $U$ would be insufficient.

## 3. Check each clause

In a shifted frame the residue is $\alpha_{ij}-m_{ij}\in(b_i-1,b_i]$. For a single step on the original extension, intersect with $E$, replacing the exponent by $\max(0,m_{ij})$. For the arrangement cut this is 0 for $\alpha_{ij}\le t$ and 1 otherwise. The zero eigendirection is retained at $t=1$. The original diagonal matrix therefore preserves every step and acts on its graded quotient by that weight. Leibniz on the monomial generators shows that **all** the shifted lattices carry logarithmic connections, which supplies PK 5.1(iii). Residues on modified lattices can differ by integers. They need not equal the residues on the original lattice.

Glue the operators on overlaps. They agree on the dense complement and their difference is a holomorphic section of the locally free sheaf $\mathrm{End}(E)\otimes\Omega_X^1(\log D)$, hence vanishes. Repeat for the modified bundles. Prove coordinate independence of the residue and apply the two-step calculation on each hyperplane transform.

An alternative is to prove the one-coordinate result along the smooth locus of $D$, then use Hartogs extension for the locally free logarithmic Hom sheaves in codimension at least two. In that proof establish holomorphicity and agreement separately for each lattice, and extend the graded identities by density on each component. Compare the cost of Hartogs with the product-torus argument before choosing.

## Tests and separate proof obligations

* Rank one, norm $|z|^{-a}$, gives $\nabla=d-a\,dz/z$, positive residue $a$ and multiplier $\exp(2\pi i a)$. The sign switches for the coefficient in a $d+A$ convention.
* Weight zero gives a removable log term. At test index 1 the full periodic order is $-1$ and the order after intersecting with $E$ is 0. See [Check.lean](../Tests/Check.lean).
* Repeated eigenvalues present no Jordan blocks for unitary monodromy. Test two crossing components with independent weights, including one zero.
* On a two-step flag with initial line $\mathbb C e_1$, the matrix $\mathrm{diag}(\lambda,a)$ passes the positive-jump test for every $\lambda$. With $\lambda\ne0$ its kernel is wrong. This explains why the initial action must be proved.
* The algebra in [LatticeOrder.lean](../Mochizuki/Parabolic/LatticeOrder.lean) proves the ceiling identities. It proves neither an analytic bound nor the existence of a flat metric.
