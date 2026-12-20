# Note Criterion. Exactly which walls select a given curvature image

Fix $`d=m+1\ge3`$, $`\beta=1/(d+1),\ \alpha=1-\beta,\ k=m\alpha=d(d-1)/(d+1)`$. A wall K is an arbitrary compact convex body with interior. Maximize the generalized affine surface area
$`\Omega(L)=\int_{\partial L}\kappa_L^\beta\,dS`$ over all compact convex subsets L, with value zero on thin sets. Use unnormalized spherical area $`d\omega`$.

Assume M is of elliptic type as in [Schneider, p. 2](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf#page=2). Thus its ordinary surface area measure in normal directions is $`dS_M=D\,d\omega`$, with
$$
           D=s^{-(d+1)},\qquad s=h_C,\qquad 0\in\operatorname{int} C          \tag{R1}
$$
for a compact convex body C. Such an M is called a curvature image of C. Fix the placement of M. Let
$$
    \Gamma=\operatorname{supp} S(C,B[m-1])
       =\mathbb S^{m}\setminus
          \{u:\text{the homogeneous }s
                        \text{ is linear in a neighborhood of }u\}          \tag{R2}
$$
where B is the Euclidean unit ball and S with several slots denotes the mixed area measure. Repetition counts are in square brackets. The complete criterion is
$$
 \boxed{
 \begin{split}
   M\text{ maximizes inside }K
       &\iff M\subseteq K\quad\text{and}\quad
                                h_K=h_M\ \text{on }\Gamma\\
       &\iff M\subseteq K\subseteq
             K_*:=\{x:u\cdot x\le h_M(u)\quad(u\in\Gamma)\}.
 \end{split}}                                                               \tag{R3}
$$
In this case **M is the unique maximizer**, with the deficit estimate (R7) below. The wall need not be of elliptic type, regular, symmetric or close to an ellipsoid. There can be actual slack on an open set of normals. The case $`K=M`$ agrees with Schneider's Theorem 1.

Consequences include walls with **trivial affine symmetry group** and a maximizing body strictly smaller than the wall, $`M\subsetneq K`$, described in §4. In the opposite direction, **no polytope wall in dimension $`d\ge3`$ has any maximizing body of elliptic type**. In particular this criterion cannot decide uniqueness in the 4D cube. It identifies exactly where a class of global supporting inequalities works.

## 1. The contact measure and necessity

Write h for the support of M, $`H(g)=\nabla^2_S g+gI`$, and $`A=H(h)`$. We use the following classical facts with precise scope from [Böröczky, Figalli and Ramos, Isoperimetric inequalities, Brunn–Minkowski theory and Minkowski-type Monge-Ampère equations on the sphere](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf).

* [Theorem 9.2.6, Caffarelli](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=411) gives $`h\in C^{2,\theta}`$ and $`A>0`$ for any $`0<\theta<1`$. Indeed s is positive Lipschitz, D is positive Hölder and the centroid condition $`\int uD\,d\omega=0`$ holds for a surface area measure. In particular $`\det A=D`$ everywhere.
* We use the mixed area measure normalization $`dV(L,C_1,\ldots,C_m)=\int h_L\,dS(C_1,\ldots,C_m)`$, where the d on the left denotes multiplication by the dimension, and the symmetry and continuity of mixed volumes. See [§8.3](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=333). For smooth positively curved supports the measure density is the mixed discriminant, with value $`\det A`$ on identical arguments, by polarizing the ordinary area formula.

In particular
$$
     \mu=S(C,M[m-1])=\frac1m\operatorname{cof} A:dH(s),
             \qquad S(C,B[m-1])=\frac1m\operatorname{tr}dH(s).              \tag{R4}
$$
Here $`H(s)`$ is a positive semidefinite matrix **measure**. To verify (R4), smooth the support functions by rotation convolution plus a vanishing positive ball. The approximations of h converge in $`C^2`$, those of s uniformly, with positive Hessian measures of bounded trace mass $`m\int s_j\,d\omega`$ converging weakly by distributional convergence. Use the ordinary determinant derivative and weak continuity of mixed measures. The two measures in (R4) are mutually bounded by constant multiples, since A is uniformly positive and bounded. On an open set the trace measure is zero exactly when the whole matrix vanishes there. Extending homogeneously then gives zero distributional Hessian on the corresponding open cone away from zero, hence local linearity. This proves (R2) and $`\operatorname{supp}\mu=\Gamma`$.

For smooth $`\phi`$, $`h+t\phi`$ is a support for small $`|t|`$. Differentiating $`\int(\det H(h+t\phi))^\alpha d\omega`$ gives
$$
        \alpha\int s\,\operatorname{cof}A:H(\phi)\,d\omega
                   =\alpha m\int \phi\,d\mu .                              \tag{R5}
$$
The second equality is mixed volume symmetry, applied by writing $`\phi`$ as a difference of two smooth support functions. This avoids differentiating the nonsmooth s as a function. It is the measure form of the variation in [Elliptic (E5)](Elliptic.md). When M maximizes, both signs are feasible for any $`\phi`$ supported compactly in $`h<h_K`$. Thus $`\mu`$ vanishes there, proving necessity in (R3).

The set $`\Gamma`$ positively spans $`\mathbb R^d`$. Indeed $`\int u\,d\mu=0`$ by translation invariance in the first mixed volume slot. For every nonzero a, $`\int|a\cdot u|\,d\mu=dV([-a,a],C,M[m-1])>0`$, by comparison with inner balls and the volume increment under addition of a segment. Thus no closed hemisphere contains the support. A compactness argument on unit directions shows $`K_*`$ bounded. It contains M.

## 2. Global sufficiency and the equality case

Suppose $`M\subseteq K`$ and $`h=h_K`$ on $`\Gamma`$. Take any convex body $`L\subseteq K`$. By [Aleksandrov–Fenchel, Theorem 7.4.7](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=288) the positive sequence $`a_j=V(C,L[j],M[m-j])`$, $`0\le j\le m`$, is log concave. Hence
$$
       a_m\le a_0(a_1/a_0)^m,\qquad
                  d\,a_1=\int h_L\,d\mu\le\int h\,d\mu=d\,a_0.              \tag{R6}
$$
Write $`dS_L=f\,d\omega+dS_L^\perp`$. The normal formula $`\Omega(L)=\int f^\alpha\,d\omega`$ uses only the absolutely continuous density. See [Remark 8.2.3](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=325) for the density and [the affine surface area formula](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=393). Equivalently apply the area formula to regular positive-curvature points and their inverse normals, where the curvature and radius determinants are reciprocal. The zero-curvature part contributes zero.

Since $`D^{\alpha-1}=s`$ and $`\Omega(M)=d\,a_0=\int s^{-d}\,d\omega`$, subtraction of the scalar supporting line gives
$$
\begin{split}
 \Omega(M)-\Omega(L)
   &=\alpha d(a_0-a_m)+\alpha\int s\,dS_L^\perp
       +\int D^\alpha[1+\alpha(f/D-1)-(f/D)^\alpha]\,d\omega\\
   &\ge\alpha\int(h_K-h_L)\,d\mu+\alpha\int s\,dS_L^\perp
                     + c_\alpha\int s(\sqrt f-\sqrt D)^2\,d\omega .         \tag{R7}
\end{split}
$$
Indeed $`a_m\le a_1`$ by (R6). Divide the bracket at $`x=f/D`$ by $`(\sqrt x-1)^2`$, using its positive limits at $`0,1,\infty`$ and strict concavity elsewhere. This proves (R7) including any singular area. Thin L cannot attain equality since M has positive area.

At equality $`S_L=S_M`$ as full measures, so $`L=M+t`$ by Minkowski uniqueness. Containment gives $`u\cdot t\le0`$ for all $`u\in\Gamma`$, forcing $`t=0`$. No equality classification in Aleksandrov–Fenchel is required. This completes (R3).

## 3. Failure for every polytope wall

The measure $`\operatorname{tr}H(s)`$ gives zero mass to any $`\mathcal H^{m-1}`$-null subset. In fact for a geodesic ball of small radius r, a smooth cutoff equal to one there, supported in the double ball, with gradient $`O(1/r)`$, bounds the mass by $`O(r^{m-1})`$ by integrating $`\Delta_S s+ms`$ once by parts and using Lipschitz continuity. Positivity permits the covering argument. Thus every such maximizing M requires a contact set in normal space of positive $`\mathcal H^{d-2}`$ measure.

If K is a polytope, every point shared by $`\partial K`$ and $`\partial M`$ has just one supporting normal of K. Indeed each such normal supports M there and M is $`C^1`$. Consequently all the common normals are among the finite facet normals. This contradicts the preceding contact requirement for $`d\ge3`$. The argument would fail for $`d=2`$, where a point has positive $`\mathcal H^0`$ measure. The obstruction is stronger than failure of strict positive affine principal curvature. It excludes the definition using an arbitrary continuous positive area density whose negative power is a support function.

## 4. A concrete asymmetric family

Take $`C=[-1,1]^d,\ s(u)=\sum_i|u_i|`$. By [the Minkowski existence theorem](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=408) there is a body M with
$$
           dS_M=\|u\|_1^{-(d+1)}\,d\omega .
$$
The density is even and strictly positive. Fix the volume centroid at zero. By uniqueness up to translation M has every signed coordinate permutation symmetry. Here $`\Gamma=\bigcup_i\{u:u_i=0\}`$. Equation (R3) picks out **precisely** the walls containing M with the same d orthogonal coordinate hyperplane projections as M. In other words the outermost allowed wall is the intersection of the d cylinders over those projections. These walls all have
$$
        A(K)=\int\|u\|_1^{-d}\,d\omega
             =d\,\operatorname{vol}\{x:\|x\|_1\le1\}
             =\frac{2^d}{(d-1)!}.                                          \tag{R8}
$$
The middle equality is polar integration. In d=4 this is $`8/3`$. The cube enters (R8) only as the auxiliary body C, and the walls have curved projections.

Choose a unit normal n with all coordinates positive and pairwise distinct. Let x be the point of M with this normal. The support slack $`h(u)-u\cdot x`$ is strictly positive on the compact set $`\Gamma`$, by uniqueness of the normal at x. For small fixed $`\epsilon>0`$, $`z=x+\epsilon n`$ is outside M and satisfies every constraint of $`K_*`$. Thus
$$
                         K=\operatorname{conv}(M\cup\{z\})                  \tag{R9}
$$
has the same projections, differs from M, and has M as its unique maximizer.

Here K has no nonidentity affine automorphism. Any such map preserves M by uniqueness and affine covariance, hence is linear by the centroid condition. The covariance matrix of uniform volume on M is a positive scalar multiple of the identity by signed permutation symmetry, so the map is orthogonal. Its action on $`S_M`$ preserves the $`\ell^1`$ norm by continuity of the density. A linear isometry of that norm permutes the signed coordinate vectors by extremality, hence is a signed permutation. It fixes z, the only extreme point of K outside M. The nearest point in M to z is x by the support inequality, so n is fixed too. Its coordinates force the signed permutation to be the identity. This also verifies that symmetry reduction of the wall is unnecessary. The same construction allows arbitrary additional points of $`K_*`$ in the convex hull while retaining uniqueness of M.

## 5. Grid conclusion and proof boundaries

For **each fixed** wall satisfying (R3), let P be a uniformly chosen geometric polytope with vertices in $`K\cap n^{-1}\mathbb Z^d`$, retaining different placements. [LatticeGlobal (LP1)–(LP3)](LatticeGlobal.md) gives
$$
 \lim n^{-k}\log\#\mathcal P(K,n)=\mathfrak p_d(0)\int s^{-d}\,d\omega,\qquad
 \limsup n^{-k}\log\Pr\big[
   \max(d_H(P,M),d_H(V(P),\partial M))\ge\eta\big]<0
                                      \qquad(\eta>0).                        \tag{R10}
$$
Indeed M is strictly convex, so any admissible optimizing pair must include all of $`\partial M`$ as sites and no others. The closed bad family therefore has a strictly smaller supremum by compactness, upper semicontinuity and the closed admissibility condition of (LP2). Apply the counting upper bound and subtract (LP1) with its positive pressure. Both dimension conventions of (LP1) apply. This is a fixed-neighborhood conclusion for **all** grid polytopes. It uses no supposed identity with a continuous iid constant and does not give a shrinking rate.

To reproduce, first check (R4) for a nonsmooth support, including the full matrix measure. Then test one smooth function where the wall is slack. In (R6) keep C in a fixed slot before iterating the inequalities. In (R7) discarding $`S_L^\perp`$ too early invalidates the equality argument. Test the scope against the cube and against a single extra point (R9). [Elliptic](Elliptic.md) gives smooth self-maximizers outside this class. Thus the hypothesis (R1) cannot be derived from maximality. The comparison here excludes all polytope walls for this method, without implying multiple maximizers in any of them. The issue for [BBL §6 Question 1](https://arxiv.org/pdf/1610.06400#page=17) in other walls persists.

Inputs: Note [Elliptic](Elliptic.md), Note [Compactness](Compactness.md), Note [LatticeGlobal](LatticeGlobal.md).
