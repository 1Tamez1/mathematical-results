# Note W1. Separation by a patch of one projection and the eight contact singularities

## Statements

Let $`M,N`$ be global maximizers of the generalized affine surface area
$`\Omega=\int\kappa^{1/5}\,dS`$ among compact convex subsets of $`[-1,1]^4`$. Assume $`C^1`$ boundaries, signed permutation symmetry and the implication that identical projection along any line forces equality for these maximizers. The internal inputs for removing these assumptions are listed at the end. Write $`E=\{\pm e_i:1\le i\le4\}`$.

1. On $`\mathbb S^3\setminus E`$, each support function is real analytic with positive definite matrix $`H(h)=\nabla^2_S h+h I`$. Each boundary is strictly convex everywhere.
2. **If $`M\ne N`$, for every three-dimensional linear hyperplane $`V`$, the set of normals in $`V\cap\mathbb S^3`$ at which their supports agree has Hausdorff dimension at most one.** Agreement on a subset of dimension greater than one of any such sphere suffices for equality. In particular any nonempty open patch of a single projected support determines the optimizer within the maximizing family.
3. At each pole $`n`$, on its full affine normal chart $`p\in n^\perp\simeq\mathbb R^3`$, put $`g(p)=h_M(n+p)-1`$, $`B=D^2g`$, $`D=\det B`$, $`T=D^{-1/5}\operatorname{cof}B`$ for $`p\ne0`$. Then
$$
 \operatorname{div}\operatorname{div}T=c\,\delta_0,\qquad
       c=3\Omega(M)/8,\qquad
 \frac{c r^2}{2}<\int_{|p|<r}\operatorname{tr}T\,dp=o(r)                    \tag{1}
$$
where the lower inequality holds for all $`r>0`$ and the upper assertion as $`r\downarrow0`$. In particular $`T\notin L^3`$ near each pole. There are exact radial and level-set identities (4) and (5) below.

The tensor equation is a form of Wulff (W10). We check it separately using free graphs and cutoffs. There is no extension here to arbitrary perturbations of a nonsmooth support. The separation statement concerns a prescribed pair. It need not give a single direction that separates all pairs simultaneously.

## Free surfaces

Maximality forces contact with the cube by dilation, and symmetry gives contact with all facets. Positive a.e. curvature rules out facets of $`M`$. On a cube facet a contact different from the center would generate a three-dimensional contact region by signed tangential permutations, which is impossible. Thus the contacts are precisely the facet centers. By $`C^1`$, the only supporting normals there are the corresponding poles.

Take a normal $`u\notin E`$. Its whole supporting face is disjoint from the wall. Since all normals on this face equal $`u`$, compactness gives a sufficiently shallow cap disjoint from the wall with normals having scalar product $`>1/2`$ with $`u`$. It projects to the interior of the projection of $`M`$ along $`u`$, since a projection edge would supply a perpendicular supporting normal. In inward vertical coordinates the cap surface is the graph of a convex $`w`$ on a convex domain, zero on the supporting face and equal to a positive constant on the domain boundary. It is affine maximal under all convex graph perturbations with compact support. Indeed any such perturbation can first be multiplied by a sufficiently small positive factor in the difference from $`w`$. The new graph fits the wall, agrees in an outer collar, remains on the correct side of the opposite graph, and patches convexly. Concavity of $`(\det D^2 w)^{1/5}`$ then gives the full comparison.

At any point of the face use that point as origin. The homogeneous extension of the positive boundary value strictly exceeds $`w`$ everywhere in the punctured interior. Equality at an intermediate point would give an affine segment to the boundary from the origin, contradicting $`\nabla w(0)=0`$. By [Sheng, Trudinger and Wang, Lemma 2.3 and Proposition 2.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5), the graph is smooth with positive Hessian there. This rules out any nontrivial face. We have already handled the poles.

In these coordinates the free equation is
$$
 \operatorname{cof}(D^2 w):D^2[(\det D^2w)^{-4/5}]=0 .
$$
It follows from compactly supported smooth variations and divergence-free cofactors. It is analytic in the jet in the positive Hessian region. With $`A=D^2w`$ its order-four principal symbol is
$`-\tfrac45(\det A)^{1/5}(\xi^T A^{-1}\xi)^2`$, nonzero for $`\xi\ne0`$. Interior analytic regularity for analytic elliptic equations applies locally, for example [Morrey, §6.7, Theorem 6.7.6](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf#page=141). The analytic inverse function theorem for the gradient and the support Legendre formula give the claimed analyticity and positive radii.

On the connected surface $`(V\cap\mathbb S^3)\setminus E`$, the difference of the two restricted supports is analytic. If identically zero, continuity gives identical projections and the assumed projection rigidity gives $`M=N`$. Otherwise at each zero there is a first nonvanishing derivative of finite order in local coordinates. A derivative of one order less then has a regular zero there. These regular zero loci form a countable union of one-dimensional smooth charts by second countability and the implicit function theorem. Add the finite exceptional set to get assertion 2.

## Independent check at the eight poles

In spherical coordinates set $`A=H(h_M)`$, $`S=(\det A)^{-1/5}\operatorname{cof}A`$ away from $`E`$. In the affine chart at $`n`$, the contact point is $`\nabla g(p)+(1+g(p)-p\cdot\nabla g(p))n`$. Surface area has element $`\sqrt{1+|p|^2}\,D\,dp`$, and spherical area of the normal is $`(1+|p|^2)^{-2}dp`$. Hence the affine area element is $`D^{4/5}dp`$, also $`(\det A)^{4/5}d\omega`$ in spherical coordinates. The poles contribute no surface area. For a test with degree-one extension $`\widetilde\phi`$, set $`\psi(p)=\widetilde\phi(n+p)`$. Then
$$
                 S:H(\phi)\,d\omega = T:D^2\psi\,dp.                        \tag{2}
$$
This pointwise transformation follows by differentiating the determinant density identity away from $`E`$, where positive radii persist for small smooth perturbations on compact patches. In particular the functional vanishes on tests supported off $`E`$. Such perturbations extend to genuine supports in both signs by positive radii there and unchanged local convexity elsewhere. The pole values are fixed, so the bodies are feasible. Equivalently use the free graph equation.

At the pole $`n`$, $`g(0)=0`$ and $`\nabla g(0)=0`$ by the unique contact. Convexity gives $`\epsilon_r=\sup_{|p|<r}|\nabla g(p)|\to0`$. The function $`D^{-1/5}`$ is bounded near 0. Indeed take an inward graph over a fixed small cap of constant boundary height at the contact, as above but now possibly touching the wall. [Sheng, Trudinger and Wang, Lemma 3.2, (3.6)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=8) bounds its a.e. Hessian determinant on the inner cap. On the smooth punctured patch the Hessian is inverse to $`B`$, and the bound there follows by continuity. Only the a.e. bound is used.

For any $`t>0`$ the gradient map $`\nabla g(p)+tp`$ is injective and has image of $`B_r\setminus\{0\}`$ in the ball of radius $`\epsilon_r+tr`$. Hence
$$
 t\int_{B_r}\operatorname{tr}\operatorname{cof}B
 \le\int_{B_r}\det(B+tI)
 \le |B_1|(\epsilon_r+tr)^3.
$$
Use $`t=\epsilon_r/r>0`$ to get $`\int_{B_r}\operatorname{tr}T=O(r\epsilon_r^2)=o(r)`$. Thus the tensor functional in (2) is well defined by integration on the punctured sphere. If $`\psi(0)=0`$, its product with a smooth cutoff supported in $`B_{2r}`$ and equal to one on $`B_r`$ has Hessian $`O(1/r)`$. The resulting integral is $`o(1)`$. Off the pole the functional vanishes, proving that there are no derivative-of-delta terms. Partitioning into charts and using symmetry gives $`\int S:H(\phi)=c\sum_{n\in E}\phi(n)`$ for some common scalar $`c`$.

To find $`c`$, approximate the support by replacing its chart function $`1+g`$ with $`1+(1-\chi_r)g`$ at each pole, for the cutoff just used. This is a smooth **test**, with value one at the poles. In (2) all derivatives falling on the cutoff cost at most $`O(\epsilon_{2r}/r)`$ times the integral of $`\operatorname{tr}T`$ on $`B_{2r}`$, since $`|g|\le2r\epsilon_{2r}`$. The remaining term converges to the full density integral $`3\Omega(M)`$ by $`T:B=3D^{4/5}`$. Thus $`8c=3\Omega(M)`$, exactly (W10) after multiplying by $`4/5`$. For any compactly supported chart test this proves (1)'s distributional equation by (2).

## Tests and flux identities

Extend $`S`$ by zero in the radial direction. In the following $`I`$ denotes the tangent identity, $`\Pi`$ the tangent projection, $`z`$ a unit normal. For $`j\ge1`$ set $`P_{2j}(z)=\sum_i z_i^{2j}`$. Then
$$
\begin{split}
 H(1)&=I,\qquad H(z_i)=0,\\
 H(z_i z_l)&=\Pi(e_i e_l^T+e_l e_i^T)\Pi-z_i z_l I,\\
 H(P_{2j})&=2j(2j-1)\Pi\operatorname{diag}(z_i^{2j-2})\Pi+
                       (1-2j)P_{2j} I.                                    \tag{3}
\end{split}
$$
The right sides after contraction and integration must be $`8c,0,2c\,1_{i=l},8c`$, respectively. These identities follow by projecting the Euclidean Hessian and adding the function minus its radial derivative times $`I`$. By symmetry the trace-free quadratics test no more than the constant. In contrast $`P_4-1/2`$ and $`P_6-(5/4)P_4+5/16`$ are restrictions of spherical harmonics with pole means $`1/2`$ and $`1/16`$. This follows by homogenizing with $`|z|^2`$ and taking the Euclidean Laplacian. For the inscribed unit ball $`S=I`$ and $`\int S:H(\phi)=3\int\phi`$, so the constant, linear and quadratic tests pass with its own area. Both harmonics fail, as does every nonnegative nonzero test supported away from $`E`$. This is a feasible body and a witness against low-mode sufficiency only.

For the chart at $`n`$, put $`\theta=p/|p|`$ and use ordinary area on $`|p|=r`$. Set
$$
 R(r)=\int_{|p|=r}T[\theta,\theta],\qquad
 Q(r)=\int_{|p|=r}(\operatorname{tr}T-T[\theta,\theta]).
$$
A radial test $`F(|p|)`$, constant near 0 and zero near infinity, yields $`\int(R F''+(Q/r)F')=c F(0)`$. Its derivative $`F'`$ is arbitrary smooth with compact support in $`(0,\infty)`$, hence $`R'=Q/r+c`$. Since $`R`$ is nonnegative increasing and the integrated trace is $`o(r)`$, $`R(0+)=0`$. Thus
$$
 R(r)=c r+\int_0^r Q(t)\,\frac{dt}{t},\qquad
 \int_{B_r}\operatorname{tr}T=rR(r)-c r^2/2 .                               \tag{4}
$$
This proves the remaining bounds in (1), as $`Q>0`$. For $`L^3`$ tensors Hölder and absolute continuity would instead give $`o(r^2)`$.

There is also an identity on the actual sublevels of $`g`$. Write $`U_t=\{g<t\}`$, $`J(t)=\int_{U_t}D^{4/5}`$, and $`d\sigma`$ for area on the level. Then
$$
 \boxed{\quad\int_{\partial U_t}\frac{T[\nabla g,\nabla g]}{|\nabla g|}
                                  \,d\sigma=3J(t)+ct \quad(t>0).\quad}    \tag{5}
$$
These levels are smooth and compact. Indeed $`g`$ grows at least linearly at infinity up to an additive constant by an interior ball, and it has positive Hessian off its unique minimum at 0. Denote the left side by $`L(t)`$. Test with $`F(g)`$ for smooth $`F`$ constant near zero and vanishing for large argument. As $`T:B=3D^{4/5}`$, coarea gives $`\int(L F''+3J' F')=c F(0)`$. Thus $`L'=3J'+c`$ on $`(0,\infty)`$.

For the integration constant, divergence-free cofactors and the zero outer trace of $`t-g`$ give
$$
 \int_{U_t}\operatorname{cof}B[\nabla g,\nabla g]
                         =3\int_{U_t}(t-g)D .
$$
Indeed integrate the divergence of $`(t-g)\operatorname{cof}B\,\nabla g`$ with an inner cutoff. Its error tends to zero by the cofactor estimate before (3). The right side is $`o(t)`$ as $`t\downarrow0`$ since $`D`$ is locally integrable by the gradient image bound. The factor $`D^{-1/5}`$ is bounded near 0. Thus $`\int_0^t L(a)\,da=o(t)`$, which forces the constant to vanish. This proves (5).

## Dependencies and replication

* Input for $`C^1`$ is Corners (C10). It uses the cap determinant bound and the shear estimates for the linear Hessian. For symmetry, positivity and identical-projection rigidity use Projection §§1–3, Rigidity H1–4 and Hessian N1–7. The projection step applies to any line in the original coordinates and is invoked only after proving equality of the entire projected support.
* The tensor normalization agrees with Wulff W1–10. The argument here bypasses its mixed-area differentiation W5–6. Our calculation checks the distributional equation, without asserting a first variation for arbitrary nonsmooth data. For example, adding a segment to any full body leaves affine area unchanged, since the support changes by a linear function on each of two open hemispheres and the absolutely continuous area density is unchanged. Extending a smooth-test formula to segment addition by uniform approximation would give the wrong derivative.
* External references are the STW author PDF, pp. 3, 5–6 and 8–9, and Morrey, Multiple Integrals in the Calculus of Variations, §6.7 pp. 266–271, scan. The STW determinant bound here is used for a graph patch with constant boundary values, not the global regularity theorem for ambient dimension three. The analytic regularity step uses a scalar analytic equation uniformly elliptic on a small neighborhood of each fixed free point after an overall sign reversal.
* Recheck (3) by the homogeneous Hessian formula, the pole coefficient by the cutoff test of $`h_M`$, and (4)–(5) by taking $`F'`$ freely. No finite-dimensional mode computation establishes the infinite-dimensional assertion.
