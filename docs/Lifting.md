# A possible higher-dimensional proof by lifting from one section

**Status.** Proposed argument for H, to be verified in detail. This is separate from Mochizuki's proof of Theorem 9.4. It targets the two class-vanishing hypotheses in PK and uses a holomorphic connection throughout. The analytic and algebraic cohomology comparisons, restriction theorem and open Lefschetz theorem are substantial work.

Suppose $n\ge3$, and choose $Y\in |P^m|$ sufficiently general and positive. Require smoothness, transversality to every stratum, stability of $E_*|Y$, the vanishings below and the Lefschetz conclusion for the complement. All sheaves on $X$ and on the $D_i$ for which a threshold is chosen should come from a fixed finite list, before choosing $m$. Put $D_Y=Y\cap D$. By induction there is a compatible flat unitary logarithmic connection on $E|_Y$.

## Restriction of logarithmic forms

Write $L_X^p=\Omega_X^p(\log D)$ and similarly on $Y$. For each fixed vector bundle $B$ on $X$ prove

$$H^q(X,B(-kY))=0\quad(q<n,\ k=1,2,3)$$

for large $m$ by duality and Serre vanishing. Use the restriction exact sequence with consecutive twists to deduce $H^q(Y,B|_Y(-kY))=0$ for $q=0,1$ and $k=1,2$. This includes $n=3$, where $H^2$ on $X$ is needed. The same argument works with the fixed $B\otimes L_X^p$.

The logarithmic conormal sequence, checked in transverse coordinates, is

$$0\to\mathcal O_Y(-Y)\to L_X^1|_Y\to L_Y^1\to0.$$

After tensoring by $B|_Y$ and using the restriction sequence on $X$, deduce

* $H^0(X,B\otimes L_X^1)\to H^0(Y,B|_Y\otimes L_Y^1)$ is an isomorphism,
* $H^1(X,B\otimes L_X^1)\to H^1(Y,B|_Y\otimes L_Y^1)$ is injective.

For two-forms the kernel on $Y$ is $L_Y^1(-Y)$. Its tensor with $B|_Y$ has no sections by the preceding conormal sequence twisted by $B|_Y(-Y)$ and the vanishing of $H^1(Y,B|_Y(-2Y))$. Thus restriction of global logarithmic two-forms with coefficients in $B$ is injective as well.

## Lift, then check

1. For $B=\mathrm{End}(E)$, local frame connections give a Čech obstruction in $H^1(X,B\otimes L_X^1)$ to a global log connection. Show functoriality under restriction and projection to $L_Y^1$. The obstruction vanishes on $Y$, hence on $X$. Adjust a lift by a global one-form using surjectivity on $H^0$ so that it restricts to the **chosen** connection. Uniqueness follows from injectivity. This needs a proof using sheaf cohomology or justified Čech comparisons.
2. Curvature restricts to the curvature on $Y$. Apply the two-form injectivity to deduce flatness.
3. For each flag step the composite $F^i_t\to E|_{D_i}\to E|_{D_i}/F^i_{<t}$ using $R_i-t\,\mathrm{id}$ vanishes on $D_i\cap Y$. Use $H^0$ negative-twist vanishing for the corresponding Hom bundle on $D_i$. This proves the graded action and preservation, including the zero step.
4. Apply the connection lift separately to each distinct locally free lattice $M=E^i_t$. On $Y$ identify its restriction with the induced lattice by transversality. The defect of horizontality of $M\hookrightarrow E$ is a global section of $\mathrm{Hom}(M,E)\otimes L_X^1$ vanishing on $Y$ after projection, so is zero. This proves the third clause of PK 5.1.
5. Require surjectivity of the **topological** fundamental-group map $Y\setminus D_Y\to X\setminus D$ at a common basepoint. [Hamm–Lê, Lefschetz theorems on quasi-projective varieties](https://numdam.org/item/10.24033/bsmf.2023.pdf#page=5) gives a cell attachment route for a general section in the chosen embedding. The same loops therefore generate the holonomy upstairs, preserving the positive form at that point. Parallel transport extends it to a smooth parallel metric. Projective Lefschetz on $X$ alone misses the meridians.

This route proves the desired logarithmic endpoint directly if these steps are discharged. It does not furnish an adapted metric in the full sense of M06 without a separate local argument. BG still uses the surface argument and stable restriction.
