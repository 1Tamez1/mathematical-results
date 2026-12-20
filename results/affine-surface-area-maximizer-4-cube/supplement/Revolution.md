# Note Revolution. Uniqueness inside any wall of revolution in fixed dimension

Let $`d=m+1\ge3,\ \beta=1/(d+1),\ \alpha=1-\beta,\ b=(d-1)/(d+1)`$. Let K be a compact convex body with interior in $`\mathbb R^m\times\mathbb R`$ whose horizontal sections are balls centered on the last coordinate axis. Then
$$
           A(K)=\max_{L\subseteq K}\int_{\partial L}\kappa_L^\beta\,dS
$$
has **one** maximizing body. It is itself a body of revolution about the same axis. By affine covariance this holds for every nonsingular affine image of such a wall, including nonsmooth and asymmetric axial profiles.

This gives a higher-dimensional class after [Uniqueness](Uniqueness.md), which treats every convex wall in three dimensions. Classical affine-area monotonicity under Steiner symmetrization is background, see [Ye, §3 and the discussion of $`p=1`$](https://arxiv.org/pdf/1205.6145#page=14). I give the needed graph proof here. The difficulty with just symmetrizing is that equality of two a.e. Hessians need not make their difference affine. We handle that issue using all horizontal directions, then a one-dimensional perturbation of singular curvature. No uniqueness theorem or smoothness assumption in higher dimensions is used.

## 1. Every horizontal direction gives an equality on chords

Existence and positivity follow from [Compactness §1](Compactness.md). Fix any maximizer L and write points as $`(x,z)`$ with x horizontal. By [Rigidity §1](Rigidity.md), at surface-almost every boundary point the a.e. curvature is strictly positive and the point is exposed by its unique normal.

For any horizontal unit e, write the fibers of L as intervals $`[a(y,z),b_1(y,z)]`$ in the e coordinate, with $`y\in\mathbb R^m\cap e^\perp`$. On the interior of the projection D, $`a,-b_1`$ are convex. The portion projecting to the edge of D has zero affine area. Indeed any regular point there has normal orthogonal to e by the support of D. Its integrated Gauss curvature is zero by the area formula on the regular part of the Gauss map, and any remaining zero-curvature part contributes nothing. Therefore
$$
    \Omega(L)=\int_{\operatorname{int}D}
               \left[F(D^2a)+F(D^2(-b_1))\right],\qquad F(A)=(\det A)^\beta.
$$
This follows from the convex graph formula, or by cancellation of the graph area and normal factors in the curvature. Use the a.e. Hessians in the $`m`$ base variables, one of which is z. Both are positive definite a.e. due to curvature positivity and local Lipschitz parametrization. The centered fiber intervals of the same lengths give a convex body inside K since K is invariant under reflection in this direction. Their two convex graph functions are both $`(a-b_1)/2`$. The determinant root is concave, and the strictly increasing, strictly concave power $`m\beta<1`$ gives strict concavity of F on positive definite matrices. Equivalently, equality in the determinant-root inequality requires proportional matrices and the power then equates their sizes. Maximality yields
$$
                D^2 a=D^2(-b_1)\quad\text{a.e. in }\operatorname{int}D.       \tag{V1}
$$
In particular for almost every such chord, at its endpoints p,p' with unit outward normals N and curvatures $`\kappa`$,
$$
       \frac{\kappa(p)}{|N(p)\cdot e|^{d+1}}
         =\frac{\kappa(p')}{|N(p')\cdot e|^{d+1}}.                           \tag{V2}
$$
Indeed these are the two graph determinants. Their normal components have opposite signs.

## 2. Transverse sections are ellipsoids

Let the z projection of L be $`[z_-,z_+]`$, $`I=(z_-,z_+)`$. Each section $`D_z=\{x:(x,z)\in L\}`$ has interior for $`z\in I`$. By coarea on the boundary, for a.e. such z, surface-almost every $`x\in\partial D_z`$ gives a regular, positive-curvature, exposed point of L. The horizontal normal component $`N_x`$ cannot be zero in this slab. Fubini applied to (V2) gives, for a.e. z, the relation for almost all oriented lines meeting the section interior, using direction e and offset $`y\perp e`$. One may work on sphere charts for e with continuous orthonormal frames in $`e^\perp`$. The endpoints in the open set of lines crossing the interior vary continuously there by convexity, and the second-order data may be taken Borel, so this application uses measurable sets.

Fix such a z. For surface-almost every pair $`x,x'`$ in $`\partial D_z`$, $`x\ne x'`$, the line through them is transverse to both tangent spaces, since both points are exposed by their respective normals. The open segment lies in the section interior, also by exposure and uniqueness of the supporting plane. The line relation holds for almost every such pair. Here is the change-of-variables detail. On the product of the two rectifiable boundaries, away from the diagonal, the map to oriented lines
$$
        (x,x')\mapsto \left(e=\frac{x'-x}{|x'-x|},\
                                   y=x-(x\cdot e)e\right)
$$
is locally Lipschitz. Its tangential Jacobian in dimension $`2m-2`$ is nonzero at transverse pairs. Zero differential in e and y would make both variations parallel to e, impossible for nonzero tangent vectors. Hence the area formula makes the inverse image of the exceptional null set null on the transverse part.

Put $`B(x)=N_x(x,z)/\kappa(x,z)^\beta`$ and $`X=(x,1)`$. Equation (V2) with the opposite signs says
$$
     (B(x)+B(x'))\cdot(x-x')=0,\qquad
     V(x)\cdot X'=V(x')\cdot X,\quad V(x)=(B(x),-B(x)\cdot x).               \tag{V3}
$$
Choose $`m+1`$ affinely independent points in this full-measure family with pairwise relations and with the relations to almost every further point. Fubini permits the successive choices because a full-measure subset of the boundary is dense and affinely spans. The linear map M carrying their X vectors to their V vectors is symmetric by the pairwise relations. Testing against this basis gives $`V(x)=M X`$ a.e. Thus $`X^T M X=0`$ on the entire boundary by continuity, and M is nonzero.

This quadric is an ellipsoid. Take an interior point off its zero set. On every line through that point the two boundary endpoints give distinct roots on opposite sides, so the quadratic coefficient is nonzero and of sign opposite to the value at the chosen point. The spatial block is definite. Completing the square gives an ellipsoid, and the roots on all lines give the entire section. The sections vary continuously in Hausdorff distance on I, since their support functions are bounded concave functions of z, locally uniformly Lipschitz. A full-dimensional limit of ellipsoids is an ellipsoid by compactness of centers and shape matrices. Hence **every** interior section is an ellipsoid.

## 3. The ellipsoids are homothetic and centered up to a possible singular shift

Write $`D_z=\{x:(x-c(z))^T M(z)(x-c(z))\le1\}`$ with $`M(z)>0`$, using M now for the spatial ellipsoid matrix. The center and matrix are locally Lipschitz on I, indeed locally differences of convex functions componentwise. The center coordinates are half differences of opposite supports. The entries of $`M^{-1}`$ follow by polarization of the squared half-widths. These facts give the stated regularity by the product and smooth composition rules on a compact nondegenerate range. For example in one variable the first derivatives of differences of convex functions are locally of bounded variation, preserved by these operations.

For any fixed e the line midpoint on the e axis of each fiber is
$$
       (a+b_1)/2=\frac{e^T M(z)(c(z)-y)}{e^T M(z)e} .
$$
This expression is affine in y. Its mixed derivatives in y,z vanish a.e. by (V1). In detail the coefficients are differentiable for a.e. z and the intercept has a second-order expansion a.e., so these mixed coefficients are exactly those of the a.e. Hessian of the midpoint. Each horizontal base section has nonempty interior. It follows that $`M(z)e/(e^TM(z)e)`$ is constant on I, by local Lipschitz continuity and its fixed component one along e. This holds for every e. For any two heights, the relative matrix $`M(z_0)^{-1}M(z)`$ therefore preserves every line and is scalar. Thus
$$
                     D_z=c(z)+r(z)P B_m                                    \tag{V4}
$$
for a fixed symmetric positive matrix P normalized to have largest eigenvalue one. The radius r is positive and concave on I by the widths. Now the zz derivative in (V1) yields $`e^T M(z_0)c''_{\rm ac}(z)=0`$ a.e. Use a basis of e to obtain $`c''_{\rm ac}=0`$. This only concerns the absolutely continuous part. Concavity of the two support functions in opposite directions gives the distributional bounds
$$
               |D^2(c\cdot u)|\le |P u|\,(-D^2 r)
                                      \quad\text{for each unit }u.          \tag{V5}
$$

Let $`R(z)`$ denote the wall radius. Since $`D_z\subseteq R(z) B_m`$, we have $`r(z)\le R(z)`$ by width. The centered competitor with sections $`r(z)B_m`$ and closure at the endpoints is feasible. Call it D. The endpoint sections of L are precisely the one-sided limits of (V4), by convexity and closedness. Indeed each endpoint point is approached by joining to an interior point, and every limit belongs to the endpoint section. The limits of the bounded concave section supports exist. Any nonzero endpoint radius would give a positive-area flat face, impossible by [Rigidity §1](Rigidity.md). Thus both endpoint radii are zero.

The only putative shear in (V4) has zero ordinary second derivative a.e. and leaves affine area unchanged. More explicitly write $`q=(m-1)\alpha,\ S_{m-1}=|\mathbb S^{m-1}|`$. Then
$$
           \Omega(L)=(\det P)^b\Omega(D),\qquad
           \Omega(D)= S_{m-1}\int_I r^q(-r''_{\rm ac})^\beta\,dz .           \tag{V6}
$$
For the second identity parametrize by $`(r(z)n,z)`$. The area factor is $`r^{m-1}(1+(r')^2)^{1/2}`$, principal curvatures $`-r''/(1+(r')^2)^{3/2}`$ and $`1/(r\sqrt{1+(r')^2})`$ with multiplicity $`m-1`$. Powers cancel as displayed. For the first identity the map $`(x,z)\mapsto(Px+c(z),z)`$ agrees to second order at a.e. z with its affine expansion of determinant $`\det P`$. Apply the local affine transformation formula from Compactness there. On compact subintervals these parametrizations are locally bi-Lipschitz and omitted heights give zero surface area. This also justifies the curvature formulas by the a.e. quadratic expansions. Exhaust I. Maximality and $`\det P\le1`$ now force $`P=I_m`$ and show D is itself a maximizer.

## 4. A compact perturbation eliminates singular radial curvature

Suppose $`\mu=-D^2r`$ on I has a nonzero singular part. Choose a nonzero finite positive submeasure $`\sigma`$ of that part with compact support in I and put $`M_0=\sigma(I)`$. Use $`k_h`$ the uniform probability density on $`[-h,h]`$. Replace $`\sigma`$ by $`g_h\,dz=(k_h*\sigma)\,dz`$ in $`\mu`$, that is, take
$$
  r_h(z)=r(z)-\tfrac12\int
             \left[\int |z-t-s| k_h(s)\,ds-|z-t|\right]d\sigma(t).
$$
The term subtracted is nonnegative by symmetry and convexity, at most $`h M_0/2`$, and zero at distance greater than h from the support of $`\sigma`$. Its distributional effect is
$`-D^2r_h=\mu-\sigma+g_h\,dz\ge0`$. For all sufficiently small h this is a concave admissible radius, unchanged outside a fixed compact subinterval J in I, and uniformly positive on J.

Write $`f=-r''_{\rm ac}`$. The loss from the factor $`r_h^q`$ on the old integral on J is at most $`C h\int_J f^\beta=O(h)`$. But the gain on the same interval from replacing $`f`$ by $`f+g_h`$ is at least $`c h^{1-\beta}`$. Indeed $`\int g_h=M_0,\ 0\le g_h\le M_0/(2h)`$. Where $`f>B/h`$ the integral of $`g_h`$ is at most $`M_0\int_J f/(2B)`$, at most $`M_0/2`$ by fixing B sufficiently large. On the complement
$$
      (f+g_h)^\beta-f^\beta\ge\beta (f+g_h)^{\beta-1}g_h
                                \ge c' h^{1-\beta}g_h ,
$$
using zero for zero input. The uniform lower bound on $`r_h^q`$ proves the gain. This contradicts (V6) and maximality. Thus r has locally absolutely continuous derivative, and (V5) with $`c''_{\rm ac}=0`$ makes c affine on I.

There must be an interior side contact $`r(z_0)=R(z_0)`$ for D. Otherwise stretch D horizontally by $`1+t`$ for $`t\downarrow0`$. The maximal positive radial excess is $`o(t)`$. On compact subintervals there is strict slack and at either endpoint the radius tends to zero, bounding any positive excess by $`t r(z)`$. Hence the stretched body lies in $`K+o(t)B_d`$. Homothety toward an interior ball center of K with contraction fraction $`o(t)`$ restores feasibility, while the combined determinant exceeds one. This contradicts maximality. Since $`P=I_m`$, we have $`r+|c|\le R`$ and $`c(z_0)=0`$. If its affine slope is v, then at $`z_0`$
$$
                     R'_+\ge r'+|v|,\qquad R'_-\le r'-|v|.
$$
Concavity of R and differentiability of r force $`v=0`$. We have proved that **each original maximizer**, including before any symmetrization, is a centered body of revolution.

## 5. One profile only

Let two maximizing bodies have horizontal projection radii $`R_0,R_1>0`$. Over the horizontal unit ball use normalized base $`y=x/R_i`$, and write the axial endpoints as $`a_i(y),b_i(y)`$. The graph formula gives
$$
    \frac{\Omega(L_i)}{R_i^\gamma}
        =\int_{|y|<1}\left[F(D^2a_i)+F(D^2(-b_i))\right]\,dy,\qquad
                   \gamma=m(1-2\beta)>0.                                   \tag{V7}
$$
The factor follows from $`dx=R_i^m\,dy`$ and the graph Hessian scaling by $`R_i^{-2}`$. At the mean radius take the two mean endpoint functions on the same unit domain. This is feasible by convexity of the wall. The mean is a body by convexity of the lower graph and concavity of the upper graph, taking closure at the edge. By (V7) and concavity of F, its relative value is at least
$$
       ((R_0+R_1)/2)^\gamma (R_0^{-\gamma}+R_1^{-\gamma})/2\ \ge\ 1 .
$$
Thus the radii agree and both respective pairs of convex graph Hessians agree a.e., by strictness as in (V1).

The profiles are radial. At radius $`\rho>0`$ the Hessian on a tangential direction is the radial derivative divided by $`\rho`$. There is at least one such direction because $`m\ge2`$. Thus the first derivatives of the two lower radial profiles coincide a.e., and likewise for the upper profiles. Local Lipschitz continuity on $`(0,1)`$ implies the two lower endpoints differ by a constant and the two upper ones by a constant. These constants agree because each fiber length tends to zero at the common outer radius. Otherwise rotational symmetry would give a positive-area cylindrical piece of zero curvature, again impossible. Compactness and convexity give convergence of the endpoints along each radius by joining any rim point to a point on the axis. The bodies are therefore translates along the axis. Distinct translates cannot maximize in a common wall by the segment stretch of [Uniqueness §3](Uniqueness.md), valid in every dimension since $`b>0`$.

**Reproduction, consequences and limits.** Verify that (V2) transfers to pairs only after the transverse-line Jacobian test, that the mixed derivative in (V1) fixes the relative shape matrix, and that (V5) is a measure inequality. Discarding singular derivatives before §4 would leave a gap. The comparison in §4 needs only $`0<\beta<1`$. This proves uniqueness and hence a uniform deficit outside each Hausdorff neighborhood by compactness, with no claimed explicit power in these higher dimensions. Together with [Rigidity §1](Rigidity.md) the common variational optimizer for uniform continuous and unweighted all-lattice-polytope laws has full site boundary under their respective admissibility constraints. This proof does not cover an arbitrary wall in $`d\ge4`$, where the family of horizontal symmetrizations need not be feasible. No stochastic statement or Lean certificate is assumed for the new geometric steps.

Inputs: Note [Compactness](Compactness.md), Note [Rigidity](Rigidity.md), Note [Uniqueness](Uniqueness.md).
