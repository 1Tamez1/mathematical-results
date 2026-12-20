# Note P1. Selecting a cube maximizer by finitely many facets

## 1. Statements

Put $`C=[-1,1]^4,\ E=\{\pm e_i\},\ D=\mathbb S^3\setminus E`$ and
$$
  \mathcal B=\{L\subset C:\ L\text{ is nonempty, compact and convex}\},
  \qquad A=\max_{L\in\mathcal B}\Omega(L),
  \qquad \mathcal M=\{L\in\mathcal B:\Omega(L)=A\}.
$$
Here $`\Omega`$ is generalized affine surface area using the a.e. curvature, zero on thin sets. Write $`h_L`$ for the support of $`L`$ and
$`\mathcal D=\{u\in\mathbb S^3:u_1>u_2>u_3>u_4>0\}`$.

**P1.** There is a nonempty finite set $`U\subset\mathcal D`$ and a constant $`c>0`$ such that simultaneously for every $`M\in\mathcal M`$ and $`L\in\mathcal B`$,
$$
       A-\Omega(L)+\left(\max_{u\in U}(h_L(u)-h_M(u))_+\right)^2
                              \ \ge\ c\, d_H(L,M)^2.                       \tag{1}
$$
The same $`U`$ detects both signs of every nonzero infinitesimal support variation coming from the full gauge nullspace of Note [A1](A1-Analytic.md) at any $`M`$. One may choose $`U`$ from any prescribed dense subset of $`\mathcal D`$, for example the directions of nonzero integer vectors in this chamber.

**P2.** For each $`M\in\mathcal M`$, form the polytope
$$
       P_M=C\cap\bigcap_{u\in U}\{x:x\cdot u\le h_M(u)\}.                  \tag{2}
$$
Every displayed constraint and all eight original ones define facets, and $`P_M`$ has trivial affine automorphism group. For every wall $`M\subseteq K\subseteq P_M`$, the unique maximizer is $`M`$ and $`A-\Omega(L)\ge c d_H(L,M)^2`$ for all convex competitors $`L\subseteq K`$. The power two is sharp.

**P3.** Move the new offsets in (2) to $`h_M(u)+s_u`$, retain the cube and denote the resulting wall by $`P_M(s)`$. For $`\epsilon=\max|s_u|`$ sufficiently small this is a convex body. Its enclosed maximum $`A_s`$ and **every** maximizer $`L_s`$ satisfy
$$
                   0\le A-A_s\le C_0\epsilon^2,\qquad
                   d_H(L_s,M)\le C_0\epsilon.                             \tag{3}
$$
If all $`s_u\le0`$, then $`A-A_s\ge c\epsilon^2`$. The constants and smallness threshold are uniform in $`M`$.

These statements select any specified member of the maximizing family. They do not identify that member, require a tie in the cube, or decide uniqueness in the cube. The construction is existential. The offsets involve the chosen member.

## 2. A sign test for all null directions

Work first at a fixed $`P\in\mathcal M`$. Use Note [A1](A1-Analytic.md) with gauge $`p`$, nullspace $`\mathcal K`$ of the area second variation $`Q`$, coordinates $`\ell`$, and analytic comparison gauges $`p(k)`$ with $`p(0)=p`$. Write $`P(k)`$ for their bodies and $`h(k)`$ for the supports. Take $`b\ne0`$ in parameter space, $`v=Dp(0)b`$ and $`g=Dh(0)b`$ on $`D`$. Then $`v\ne0`$ ranges over the nonzero elements of $`\mathcal K`$. With $`h=h(0)`$, $`X(u)`$ the support point of $`P`$ at $`u`$,
$$
                              g(u)=-h(u)v(X(u)).                          \tag{4}
$$
Indeed $`h(k,u)=\max_{z\in\mathbb S^3}u\cdot z/p(k,z)`$. The maximizing direction is unique for $`p`$, and on compact free patches varies smoothly to the order needed by positive curvature and the implicit function theorem. In (4) use the degree-one extension of $`v`$. The comparison gauges are $`C^2`$ on the sphere and locally at least $`C^5`$ off $`E`$, with differentiability in $`k`$ in those spaces by Note [A1](A1-Analytic.md). Free normals correspond exactly to boundary points other than the eight contacts, which are also the exceptional radial directions. Thus $`g`$ is nonzero and is signed-permutation invariant.

Let $`Hf=\nabla^2_S f+fI,\ B=Hh,\ a=(\det B)^{-1/5},\ W=Ha`$. Note [O1](O1-Crossing.md) §2 gives $`(\operatorname{cof}B):W=0`$ on $`D`$. With $`r`$ distance to a pole,
$$
 B\asymp r^{-5/7}I,\qquad a=O(r^{3/7}),\qquad
       W=O(r^{-11/7}),\qquad g=O(r^{9/7}).                                \tag{5}
$$
The bounds on $`a,g`$ permit up to two derivatives at cost $`r^{-1}`$ each. For the last bound, in the affine normal chart $`n+y`$, $`r\asymp |y|`$, the tangent component of $`X`$ is the gradient of $`h(n+y)-1`$, thus of size comparable to $`r^{2/7}`$ by the radial model with smooth annular convergence in Note [O1](O1-Crossing.md) §2. Its derivatives cost $`r^{-1}`$ per order. Its normal component tends to one with error $`O(r^{9/7})`$ and corresponding derivative bounds, by homogeneity. At the pole $`n`$, (1) of Note [A1](A1-Analytic.md) gives $`v(n+x)=O(|x|^{9/2})`$ with the analogous derivative bounds from the cylinder Sobolev norm. Equation (4) and $`(2/7)(9/2)=9/7`$ give the assertion.

For each smooth compactly supported free test $`\psi`$, the support second variation paired with $`g,\psi`$ vanishes. To check the coordinate change, use supports $`h(tb)+s\psi`$ and differentiate first in $`s`$ at zero, then in $`t`$ at zero. These are valid bodies for small parameters by uniform strict curvature on the patch, leaving supports unchanged off it. In gauge coordinates the $`s`$-derivative is supported on a fixed compact free patch in radial directions, as is its $`t`$-derivative. This follows by the smooth correspondence on enlarged compact patches and the fact that the support points outside the support of $`\psi`$ are unchanged for each $`t`$. Hence the mixed derivative is zero by $`Q(v,\cdot)=0`$ and free stationarity on the mixed acceleration. The argument needs only two spatial derivatives of the gauge variations, available by the implicit function theorem and the above free regularity. Equivalently one can approximate these compact variations in $`C^2`$. In support coordinates using the area density $`(\det Hh)^{4/5}`$, division by $`4/5`$ yields
$$
 0=\int_D(\det B)^{4/5}
        \left\{\tfrac45\operatorname{tr}(R_g)\operatorname{tr}(R_\psi)
                       -\operatorname{tr}(R_gR_\psi)\right\},
       \qquad R_z=B^{-1/2}(Hz)B^{-1/2}.                                   \tag{6}
$$
All integrals are with round area.

Take $`\psi=\chi_\epsilon a`$ where the cutoff removes the poles at distance $`\epsilon`$, equals one beyond $`2\epsilon`$ and has derivative costs $`O(\epsilon^{-1}),O(\epsilon^{-2})`$ on the transition annuli. By (5), $`R_g=O(1)`$, $`R_\psi=O(r^{-6/7})`$ uniformly. The integrands are bounded by $`C r^{-18/7}`$, integrable in three dimensions. In the limit $`\operatorname{tr}R_a=0`$, and using trilinear polarization of the determinant as in Note [O1](O1-Crossing.md) gives
$$
 0=6\int_D a[Hg,W,B]
    =6\int_D g[W,W,B]
    =-\int_D g\,\det B\,|R_a|^2.                                          \tag{7}
$$
For the middle equality first move the Hessian onto $`\chi_\epsilon a`$ in the integral with $`\chi_\epsilon a`$ in front, using the divergence-free polarized identity. The same $`r^{-18/7}`$ bound applies on both sides. The last equality uses trace zero. The nonnegative density in (7) is positive on a dense open subset by real analyticity and the fact that $`Ha`$ cannot be identically zero for the positive even $`a`$, as in Note [O1](O1-Crossing.md) §4. Hence both signs occur. Invariance and continuity give both signs in $`\mathcal D`$, also on any dense subset there.

## 3. From local parameters to all competitors

Fix a dense subset of $`\mathcal D`$. By compactness of the unit parameter sphere at $`P`$, finitely many directions $`U_P`$ from this subset suffice for
$$
                       \max_{u\in U_P}Dh(0,u)b\ge 2c_P |b|
$$
with $`c_P>0`$. By continuity of the derivatives at these finitely many sites, on a sufficiently small convex parameter ball,
$$
        \max_{u\in U_P}(h(k,u)-h(k',u))\ge c_P |k-k'|.                      \tag{8}
$$
Choose the direction for $`b=k-k'`$ at zero and integrate along the segment. When $`\mathcal K=0`$, take a single arbitrary site and (8) holds vacuously.

For $`M\in\mathcal M,\ L\in\mathcal B`$ both sufficiently close to $`P`$, Note [S1](S1-Stability.md) (2) with the fixed chart based at $`P`$ gives parameters $`k',k`$ in this ball with
$$
       M=P(k'),\qquad d_H(L,P(k))^2\le C_P\big(A-\Omega(L)\big).
$$
In fact the parameter for each body is the moment vector of its gauge difference from $`p`$, and the first assertion uses maximality of $`M`$. The map $`k\mapsto P(k)`$ is Lipschitz there. Therefore (8) and the equality of Hausdorff and support sup distances give
$$
 d_H(L,M)\le C'_P\left(\sqrt{A-\Omega(L)}
                                  +\max_{u\in U_P}(h_L(u)-h_M(u))_+\right).
$$
Choose finitely many such neighborhoods covering $`\mathcal M`$, and use the union of their sites. The same bound with a common constant then applies on an open neighborhood of the diagonal $`M=L`$ in $`\mathcal M\times\mathcal B`$. The sites in the chart of any center also detect null directions at any maximizing member in that chart. Indeed for a path of comparison bodies issued from that member with first derivative in its nullspace, the area loss is $`o(t^2)`$ by Note [A1](A1-Analytic.md), free stationarity and its pole formula (2), since the acceleration also vanishes at the poles. Equivalently the first derivative of the analytic comparison family spans the kernel and its area Hessian at zero vanishes. Applying the just proved bound to the path on both sides of zero and using (4) at a direction of nonzero derivative gives both strict signs at the finite sites.

Next add finitely many sites giving the conclusion of Note [N1](N1-Noncontainment.md) for distinct maximizing pairs. They too can come from our prescribed dense subset, since its images under the signed permutations are dense in $`D`$ and the support functions in that conclusion are invariant. The enlarged set $`U`$ is nonempty. On the compact complement of the diagonal neighborhood the left side of (1) is lower semicontinuous. A zero there would require another maximizer $`L\ne M`$ with $`h_L\le h_M`$ on $`U`$, impossible by Note [N1](N1-Noncontainment.md). Thus on this complement, if nonempty, the left side has positive minimum. Boundedness of $`d_H`$ proves (1).

## 4. Selected walls and perturbed offsets

The unique support point of $`M`$ at each normal in $`E\cup U`$ satisfies every other defining inequality strictly, by the unique outer normal there. This yields a relative neighborhood in the corresponding supporting plane inside the polytope and proves the facet claim. The four pairs of parallel facets are exactly the original opposite cube pairs. Any affine automorphism must permute these pairs and preserve their halfspaces as a collection, hence preserve $`C`$. Such maps are signed permutations by the center and facet normals of $`C`$. Only the identity can take even one element of $`\mathcal D`$ to another element of $`\mathcal D`$ within its signed-permutation orbit. This proves asymmetry. The selection and estimate for intermediate $`K`$ follow at once from (1).

For sharpness take a smooth nonnegative nonzero function $`b_0`$ compactly supported in the free radial region. For small positive $`t`$ the gauge $`p_M+t b_0`$ defines a body contained in $`M`$ by free strict curvature. Its distance to $`M`$ is comparable to $`t`$ by gauge equivalence in Note [S1](S1-Stability.md) §2, while its deficit is $`O(t^2)`$ by stationarity and Taylor expansion. This excludes every smaller power, even under containment in $`M`$.

To prove the upper bound in (3) uniformly, take a fixed smooth nonnegative bump $`b_1`$ compactly supported away from $`E`$ and equal to one on a neighborhood of all maximizing radial directions for $`h_M(u)`$, $`u\in U,\ M\in\mathcal M`$. These directions form a compact set avoiding $`E`$ by support point uniqueness and continuity, and no free normal can support at a pole. The gauges $`p_M`$ vary continuously in $`C^2`$ by Note [S1](S1-Stability.md) (2) and the local Note [A1](A1-Analytic.md) families. Thus curvature matrices have uniform positive lower bounds on the bump support. The bodies with gauges $`p_M+t b_1`$ are feasible in $`C`$ and have deficit $`O(t^2)`$ uniformly. They decrease every support in $`U`$ by at least $`c_1t`$ for small positive $`t`$. Indeed in the formula $`\max_z u\cdot z/p_M(z)`$, the complement of the neighborhood has a uniform strict gap by compactness, while near-maximal positive quotients in the neighborhood lose at least $`c_1t`$ upon increasing the denominator by $`t`$. The gauges are uniformly bounded above and below by positive constants there, as are the original supports.

Taking $`t=\epsilon/c_1`$ for nonzero small $`\epsilon`$ gives a feasible body in $`P_M(s)`$, proving the upper deficit bound and full dimension. Now (1) gives the distance bound in (3) since the positive part of the excess is at most $`\epsilon`$. If all shifts are nonpositive that excess vanishes, and one site forces $`d_H(L_s,M)\ge\epsilon`$. This proves the matching lower bound.

## 5. Inputs and limits

The inputs are used for the four-dimensional cube.

* Note [A1](A1-Analytic.md), A1–3, §§2–3. The affine slope has rate $`-5/4`$ and is already excluded from the energy space.
* Note [S1](S1-Stability.md), S2, §§1–2 and 7, including compactness and upper semicontinuity.
* Note [O1](O1-Crossing.md), §§2–4.
* Note [N1](N1-Noncontainment.md), N1.

The infinitesimal argument is necessary here because a null direction may not integrate to a family of global maximizers. Inequality (1) does not assume that it does. Perturbed walls in P3 need not keep $`M`$ feasible, and no uniqueness in those walls is asserted.
