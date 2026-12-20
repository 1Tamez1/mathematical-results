# Note Compactness. Attainment, unbounded limits and a strict finite-distance gap

Use $`d\ge2,\ m=d-1,\ \beta=1/(d+1),\ b=m/(d+1),\ \alpha=1-\beta`$, ordinary surface area, and the generalized curvature convention
$$
  d\nu_{L,f}=f^b\kappa_L^\beta\,dS_{\partial L},\qquad J_f(L)=\nu_{L,f}(\mathbb R^d).
$$
Give lower-dimensional convex sets and the empty set mass zero. For the standard Gaussian f let $`B`$ denote the unit ball, $`J_*=J_f(\sqrt d B)`$. Use $`M_t`$ from [Note Escape](Escape.md), before (E2), and $`M_\infty`$ for the supremum over closed convex bodies with a prescribed recession direction. These are geometric values, independent of stochastic hypotheses.

* For nonempty compact convex K and nonnegative continuous f on K, the maximum of $`J_f(L)`$ over closed convex $`L\subseteq K`$ exists. If K is a convex body and f is positive somewhere on K, all maximizers have interior. On subsets at any fixed positive Hausdorff distance from the maximizer family there is a uniform deficit when that class is nonempty. This statement does not assert uniqueness for general K.
* For Gaussian f, the maximum over closed convex bodies with a prescribed recession direction **is attained**, is positive, and is independent of the direction. Its value $`M_\infty`$ is strictly below $`J_*`$.
* For every finite $`t>0`$, $`M_t`$ is attained at a **compact** convex body and
$$
             M_\infty<M_t<J_*,\qquad \lim_{t\to\infty}M_t=M_\infty.       \tag{K1}
$$
The nonincreasing function $`M_t`$ is continuous on $`[0,\infty)`$ with $`M_0=J_*`$. No strict monotonicity between two finite thresholds is required. There is a compactness gap away from its optimizing family within the constrained class. In dimension three (R1) bounds the limiting ratio.
* For any sequence in these maximizing classes converging locally to a maximizing body, the measures $`\nu_{L_i,f}`$ converge weakly to the limiting one. In the Gaussian case their moments of each fixed polynomial order converge as well.

The strict first inequality in (K1) uses a cap replacement in §3. It cannot be obtained just by cutting by a ball and invoking upper semicontinuity.

## 1. Compact upper semicontinuity, including flat and singular sets

Continuity of support measures of convex bodies is classical, see [Hug–Schneider](https://arxiv.org/abs/1501.06214). For unweighted enclosed maximizers and regularity in ambient dimension three see [Sheng–Trudinger–Wang, Theorem 1.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=1). Here is a direct proof of the measure inequality needed below, including the direction of semicontinuity and the singular-part convention.

For a compact body L use two measures on $`(x,n)`$ in the product of a common compact ambient ball and the unit sphere. A is the lift of boundary area by its a.e. outer normal. C is sphere area lifted by its a.e. unique contact point. Indeed the homogeneous support function is Lipschitz, differentiable a.e., and at differentiability its exposed face is a singleton. Homogeneity and polar coordinates give the spherical assertion. Both measures vary weakly continuously at full-dimensional L under Hausdorff convergence.

For C, use compactness of the contact points and uniqueness for almost every direction, intersecting the full-measure sets over a sequence. For A, translate a common interior point to zero. The radial functions $`\rho_i`$ converge uniformly, with positive inner and finite outer bounds. This follows by sandwiching the bodies between dilates of L via support functions. Their gauges $`p_i(u)=1/\rho_i(u)`$ on the sphere extend to uniformly Lipschitz convex homogeneous functions. At directions of differentiability for all gauges, $`\nabla p_i\to\nabla p`$ since any cluster vector is a subgradient of the limit. The unit normals converge by normalization. The area factor $`\rho_i^m/(n_i\cdot u)`$ follows by radial projection, with $`n_i\cdot u`$ uniformly bounded below by the inner-to-outer radius ratio. Dominated convergence proves the assertion. This argument only uses Lipschitz parametrizations on the sphere.

For any continuous nonnegative test w on the product, put $`D=A+C`$, $`a_0=dA/dD,\ c_0=dC/dD`$. Then
$$
 \int_{\partial L} w(x,n(x))\,\kappa_L^\beta\,dS
  =\int w\,a_0^\alpha c_0^\beta\,dD
  =\inf_{g>0\ {\rm continuous}}\left[
     \alpha\int w g^{-\beta}\,dA+\beta\int w g^\alpha\,dC\right].            \tag{K2}
$$
For the first equality take the graph of regular second-order points on which the normal is countably Lipschitz, as in [Global §3](Global.md). Its A-complement is null. The area formula for the Gauss map, with multiplicity one at a.e. image direction by uniqueness of contact, gives $`C=\kappa_L A`$ restricted to this graph. The rest of C contributes zero to the affinity. This avoids assigning a density to singular normal measure. For the second equality use weighted AM–GM. The pointwise optimal ratio is $`g=a_0/c_0`$, allowing 0 or infinity when one density vanishes. Clip it to $`[1/k,k]`$. The minimum over that interval decreases to the required value and is bounded by the value at 1. Approximate each clipped Borel function in $`L^1(D)`$ by continuous functions clipped to the same interval. Both powers are Lipschitz there. This proves the infimum identity and thus upper semicontinuity at L by weak continuity of A and C.

If the compact limit has empty interior, contain the approximants in bounded boxes whose volumes tend to zero. Pull each box back to the unit cube. The unweighted functional scales by $`|\det T|^b`$ under a nonsingular affine linear part T. Indeed the area factor is $`|\det T|\,|T^{-T}n|`$ and curvature transforms by $`|\det T|^{-2}|T^{-T}n|^{-(d+1)}`$ at regular points, from the projective normal Jacobian. In the cube, $`J_1`$ is uniformly bounded by Hölder since $`\int\kappa\,dS\le |S^{d-1}|`$ and areas are uniformly bounded. For the latter, project a circumscribing sphere onto the body by nearest point. Each boundary point is hit by following an outward normal to the sphere. The projection is 1-Lipschitz. This proves vanishing in the thin boxes also with bounded weights.

With $`w=f^b`$ times a nonnegative continuous test of position we obtain upper semicontinuity of each tested mass. A continuous weight on compact convex K can be extended by composition with its metric projection. Compactness of the nonempty closed convex subsets of K yields the first assertion and the uniform gap by taking the closed complement of a neighborhood. If f is positive somewhere, a small interior ball with positive weight gives positive mass. These conclusions also follow with bounded nonnegative upper semicontinuous weights for the upper bounds, by continuous approximation from above.

## 2. Local convergence and the recession maximum

Use local convergence of closed convex sets, meaning local uniform convergence of their distance functions when the limit is nonempty. If they meet a fixed compact set, a subsequence converges this way. For example, take a locally uniform subsequence of the 1-Lipschitz distance functions by diagonal compactness. Nearest points of a fixed x stay bounded, so the limit function is distance to its zero set. That set is nonempty and convex. Intersections with $`\overline B_R`$ converge in Hausdorff distance if the limit meets the open ball. To see the lower inclusion, approximate each limiting point on the cutting sphere by points on the segment toward a fixed interior-to-the-ball point of the limit, and use local convergence at those points. The other inclusion follows by closedness and compactness.

For any full-dimensional closed convex set, even unbounded, the area in a ball of radius R is at most $`C_d R^m`$ by first intersecting with a slightly larger ball. Total integrated curvature is at most sphere area by the same truncation, increasing R. Thus for $`\gamma>0`$ the surface integral of $`e^{-\gamma|x|^2}`$ outside radius T is at most $`C_{d,\gamma}(1+T)^m e^{-\gamma T^2}`$ for $`T\ge1`$, by unit-width annuli. Hölder gives uniform Gaussian tails with polynomial moments for $`\nu_{L,f}`$. For a nonnegative test of compact support one can now truncate the bodies *strictly outside* the support and use (K2). The cut surface receives zero test weight. Combining with the tail estimate gives
$$
 L_i\longrightarrow L\quad\Longrightarrow\quad
 \limsup_i\int g\,d\nu_{L_i,f}\ \le\ \int g\,d\nu_{L,f}                       \tag{K3}
$$
for continuous nonnegative g of polynomial growth, including the empty limit by escape from every ball. For a lower-dimensional limit the thin-box proof applies to the truncations. When the total masses converge, apply (K3) also to a constant minus a bounded test, then use tails to recover all continuous polynomial-growth tests. This gives weak and moment convergence in the claimed cases.

Every positive maximizing sequence meets a fixed ball eventually. The constraint $`L+[0,\infty)e\subseteq L`$ is closed for local convergence to nonempty sets by approximation of each point. A half-ball plus a ray gives a positive feasible value. This proves attainment of $`M_\infty`$, and [Global (G2)](Global.md) gives the strict gap from $`J_*`$. A convex set containing a line is invariant along it by the same segment argument as for a recession ray. Its curvature vanishes a.e. Hence an optimizer with ray e has no opposite recession direction.

## 3. Strict improvement by closing a distant end

Suppose L has positive J and recession direction e. Use coordinates $`(u,z)\in\mathbb R^m\times\mathbb R`$ along e, with the original Gaussian center unchanged. For $`R\to\infty`$ set
$$
        L_R=L\cap\{z\le R-|u|^2/(8R)\}.                                  \tag{K4}
$$
For large R this is a compact convex body. The second set has only $`-e`$ as unit recession direction, impossible for L by positive J. Equivalently any unbounded sequence in the intersection would have limiting unit direction $`-e`$. Some fixed interior ball is retained for large R.

The new cap gives **at least** $`c_L R^{-b}e^{-bR^2/2}`$ for large R. Indeed a fixed projected disk of positive radius supports a vertical cylinder in the interior of L above some constant height, by the interior ball and recession. On that disk the new graph is in the interior of L. Its Hessian has principal magnitudes $`1/(4R)`$, and $`|x|^2\le R^2+C_L`$. The graph cancellation $`\kappa^\beta\,dS=|\det D^2 z|^\beta\,du`$ gives the asserted gain. Boundary parts of L strictly below the cut remain unchanged, so there is no issue with the seam.

For the removed part use the closed set $`E_R=\partial L\cap\{z\ge R-|u|^2/(8R)\}`$, charging all possible seam loss. Put $`\gamma=b/(2\alpha)>0`$. I claim
$$
        \int_{E_R} e^{-\gamma |x|^2}\,dS
          \le C_{L,d} R^{-1}e^{-\gamma R^2}.                              \tag{K5}
$$
When $`|u|>R`$ the squared radius is at least $`7R^2/4`$. Indeed if the cutoff height is positive, square it and add $`|u|^2`$. Otherwise $`|u|^2\ge8R^2`$. Use §2 on this part. In the remaining region $`z\ge7R/8`$, fix $`x_0=(u_0,z_0)\in L`$. A unit outer normal $`n=(n',n_d)`$ has $`n_d\le0`$, and support implies
$$
        |n_d|(z-z_0)\le |n'|\,|u-u_0|.
$$
Consequently $`|n'|`$ is bounded below for all large R there. Surface area is dominated by a constant times $`\sum_{i=1}^{m}|n_i|\,dS`$. Projection dropping horizontal coordinate i has this Jacobian, and has multiplicity at most two where $`n_i\ne0`$, since a point with nonzero component is an endpoint on its fiber. Apply the area formula in each band $`k\le|u|<k+1,\ 0\le k\le R`$ for integral k. After projection its weighted area is bounded by
$$
 C(1+k)^{m-1}e^{-\gamma k^2}
       \int_{R-(k+1)^2/(8R)}^\infty e^{-\gamma z^2}\,dz
 \le C'(1+k)^{m-1}R^{-1} e^{-\gamma R^2}
        e^{-\gamma(k^2-(k+1)^2/4)} .
$$
The lower endpoint is at least $`R/2`$ for large R. Summing proves (K5), including $`m=1`$.

By Hölder and the total curvature bound, the J loss on $`E_R`$ is at most $`C_{L,d}R^{-\alpha}e^{-bR^2/2}`$. Since $`\alpha-b=1/(d+1)>0`$, it is strictly smaller than the cap gain eventually. In particular
$$
       J_f(L_R)>J_f(L),\qquad d_H(L_R/\sqrt d,B)\to\infty .                \tag{K6}
$$
The second statement follows from the same disk on the cap. The fixed projected disk is allowed to be far from zero. Its location affects constants, never the power of R.

## 4. Thresholds

Apply (K6) to a recession maximizer. For **each finite t** a sufficiently late cut gives a compact feasible competitor with value strictly larger than $`M_\infty`$. Now a maximizing sequence for $`M_t`$ meets a fixed ball. If its radii are unbounded along a subsequence, take a local limit and a convergent subsequence of directions of far points. Segments from bounded approximants of any point of the limit to these far points give a recession ray of the limit. Equation (K3) would bound its limiting value by $`M_\infty`$, impossible. Thus the maximizing sequence stays in a compact ball and a Hausdorff subsequence attains $`M_t`$. The same contradiction proves the gap away from its optimizer family. This also proves attainment over all closed convex sets satisfying the distance condition if unbounded ones are assigned infinite distance.

For $`t_i\to\infty`$, maximizing bodies meet a common ball and contain far points, so the same limiting-ray argument gives $`\limsup M_{t_i}\le M_\infty`$. This proves (K1). For $`t_i\uparrow t<\infty`$, use $`M_{t_i}\ge M_t>M_\infty`$ to obtain the same compactness and left continuity. Right continuity follows by translating an optimizer by an arbitrarily small amount that increases its maximal absolute support discrepancy with the ball. Weights converge uniformly on the fixed compact translated region, so J converges. At zero use the same translation of the ball. This argument uses the full Gaussian domain and need not survive a hard wall.

**Evidence and boundary.** Analytic, with the area formula, a.e. convex differentiability and the compactness facts spelled out above. To reproduce, check the affinity (K2), truncate outside the support of each test before using (K3), and compare $`R^{-b}`$ with $`R^{-\alpha}`$ after (K5). Omitting the recession sign on the normal or the projected multiplicity bound would destroy the improved tail estimate. The theorem does not evaluate M exactly, classify all extremizers, or supply a uniform exchange of probability and threshold limits.
