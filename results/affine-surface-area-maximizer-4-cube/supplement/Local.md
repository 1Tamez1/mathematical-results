# Note Local. The pressure of a paraboloid patch

All integrals are for labeled points with ordinary Lebesgue volume. The 3D statements use $f(x)=(2\pi)^{-3/2}\exp(-|x|^2/2)$ when Gaussian. The patch argument works at once for any fixed $d=q+1\ge2$. Put
$$
 a=2/q,\qquad p=1+a=(q+2)/q,\qquad b=1/p.
$$
Write $P_n(f)$ for the convex-position integral against $\prod f(x_i)\,dx_i$, with no $1/n!$. The only external convex-position input to the local proof is the finite upper order for independent uniform points in a convex body from [Bárány, 2001, p. 74, (2)](https://www.renyi.hu/~barany/cikkek/83.pdf#page=2). In particular there is $B_d<\infty$ such that the integral for all n labeled vertices in any box of volume V, without density, is at most $(B_d V n^{-a})^n$. Scale the cube and enlarge the constant for finitely many n. The conjecture after (2) is not used.

## 1. The local lower bound

Define $c_d$ by (L2) below. It is finite and positive and does not depend on the input distribution. For a compact $C^2$ convex body L with positive Gauss curvature and a nonnegative continuous density near its boundary,
$$
 \liminf_n n^a P_n(f)^{1/n}\ \ge\ c_d J_f(L)^p,\qquad
 J_f(L)=\int_{\partial L} f^b\kappa^{1/(q+2)}\,dS .                        \tag{L1}
$$
For a hard wall it suffices to have the continuous density from inside L and $L$ contained in the allowed body. In $d=3$ this is $c_3(\int\sqrt f\,\kappa^{1/4}dS)^2$. The sphere of radius $\sqrt3$ is one test in (L1), with $J^2=16\pi^2\,3^{3/2}(2\pi)^{-3/2}e^{-3/2}$. No optimizer or limit-shape assumption is used. Section 5 gives the corresponding upper bound localized at the same smooth hull, subject to no point escaping that hull neighborhood. Control of arbitrary nonsmooth limits and Gaussian escape are separate tasks. The symbol $c_3$ for local pressure is distinct from a Gaussian probability limit $C_3$ and from any earlier planar coefficient.

## 2. A local limit with a matching slope condition

Use $D=(-1/2,1/2)^q$, $Q(u)=|u|^2/2$. Let $V_k(\eta)$ be the labeled $dk$-volume of lists $(u_i,z_i)$ with $u_i\in D$, $|z_i-Q(u_i)|<\eta^2$ and admitting for each i a vector $g_i$ with
$$
 |g_i-u_i|<\eta,\qquad z_j-z_i>g_i\cdot(u_j-u_i)\quad(j\ne i).
$$
Use strict inequalities. This is open by the witness formulation. For $k=0$ take volume one. Then
$$
 c_d=\lim_{\eta\downarrow0}\liminf_{k\to\infty} k^a V_k(\eta)^{1/k}
     =\lim_{\eta\downarrow0}\limsup_{k\to\infty} k^a V_k(\eta)^{1/k}.
                                                                            \tag{L2}
$$
The inner lower limit is at least $c_d$ at each fixed tolerance. A fixed tolerance can allow a different macroscopic shape. No fixed-tolerance upper bound by $c_d$ is asserted.

Here is the replication argument. For a fixed finite k, a tolerance $\eta$ and large n take $M=\lceil(n/k)^{1/q}\rceil$. Divide D into $M^q$ equal cubes and shrink each about its center to side $t=1/((1+4\eta)M)$. In the cube centered at x use the affine graph map
$$
 (u,z)\longmapsto(x+t u,\ Q(x)+t x\cdot u+t^2 z).
$$
It has determinant $t^{q+2}$, scales the height error by $t^2$ and maps slope g to $x+tg$. Points in distinct cubes at projected distance h have supporting-plane gap at least
$h^2/2-t\eta h-2t^2\eta^2>0$
since $h\ge4t\eta$. The same witnesses work independently. Fill $\lfloor n/k\rfloor$ cubes with k-point lists and one further cube when the remainder $r=n\bmod k$ is positive. All fixed finite volumes are positive by taking distinct base points on the paraboloid and using openness. For any fixed $\eta'>0$ these lists lie in the $\eta'$ event for all large n. Their volume is at least
$$
 n!\,t^{(q+2)n}
       \left({V_k(\eta)\over k!}\right)^{\lfloor n/k\rfloor}
                         {V_r(\eta)\over r!}.
$$
The multinomial counts disjoint assignments of the original labels. Stirling's formula gives
$$
 \liminf_{n} n^a V_n(\eta')^{1/n}
 \ \ge\ (1+4\eta)^{-(q+2)}
               {k\over e(k!)^{1/k}}\,k^a V_k(\eta)^{1/k}.                   \tag{L3}
$$
Take first a limsup over k and then $\eta\downarrow0$. Monotonicity and the cube upper bound give (L2). In particular a finite k gives a usable lower bound after paying both explicit corrections. Uniformly bounding $V_k$ by a slab without requiring local supporting slopes would not justify replication.

## 3. Two explicit lower estimates

In the plane of the paraboloid for $q=2$, place disjoint disks of radius $\rho$ in D at a triangular lattice of separation $2\rho$. The number of disks wholly inside is $M=(1+o(1))/(2\sqrt3\,\rho^2)$ as $\rho\downarrow0$, by comparing fundamental cells with the boundary strip. Above each disk centered at x allow a single point with
$$
 Q(u)<z<Q(u)+(\rho^2-|u-x|^2)/2.
$$
The direction $g=x$ exposes the point against every other cap, since $z-g\cdot u+Q(g)$ is below $\rho^2/2$ here and above it in another cap. The volume is $\pi\rho^4/4$. Choose $\rho$ so $M/n\to\lambda>1$. Injecting labels into any n distinct disks yields
$$
 c_3\ge {\pi\over48e}{\lambda^{\lambda-2}\over(\lambda-1)^{\lambda-1}},
 \qquad c_3\ge{\pi\over12e\,5^{3/4}}\quad(\lambda=5/4).                    \tag{L4}
$$
Thus the empty locations have a genuine allocation entropy. Taking regular grids of balls works in all dimensions.

A stronger bound uses adaptive empty caps. Given the n independent uniform base points in D, let $d_i,e_i$ be the first and second nearest distinct neighbor distances, each clipped above at a fixed $\eta_0<\min(\eta,1/3)$. For point i tilt the slope from $u_i$ away from its nearest neighbor by $(e_i-d_i)/2$. For the nearest neighbor the tangent gap of the exact quadratic is at least $d_i e_i/2$. For every other neighbor at distance h it is at least
$$
 h^2/2-h(e_i-d_i)/2\ \ge\ d_i e_i/2
$$
since $h\ge e_i$. The case of a clipped nearest distance has zero tilt. Thus every height choice $0<z_i-Q(u_i)<d_i e_i/2$ works simultaneously. The neighbor distances need not be independent.

Write $\omega_q$ for the volume of the unit ball in $\mathbb R^q$. Conditional on $u_i$, the ball mass to a random neighbor at distance h is at most $\omega_q h^q$. By the probability integral transform, using $n-1$ uniform order statistics $U_{(1)},U_{(2)}$, each clipped distance of rank j dominates $\min(\eta_0,(U_{(j)}/\omega_q)^{1/q})$. The expected log of the untruncated uniform statistic is $H_{j-1}-H_{n-1}$ by the beta integral, where $H_k$ is the harmonic sum and $H_0=0$. Clipping costs $o(1)$ in this expectation since the affected upper tail has exponentially small probability for fixed $\eta_0$. Jensen applied to the integrated product of height intervals now gives
$$
 c_d\ge { \exp((1-2\gamma_{\rm E})/q)\over2\,\omega_q^{2/q}},
 \qquad c_3\ge{e^{1/2-\gamma_{\rm E}}\over2\pi}.                            \tag{L5}
$$
The first case $q=1$ is only a scale check. No sharp planar calculation is required. Sphere substitution in (L1) and (L5) is a positive lower bound for the Gaussian root, irrespective of how much probability lies around other shapes.

## 4. Pasting on a surface and keeping the hard wall

Here are details of the change of scale. On a local graph $z=\varphi(u)$ with interior above, take a center $u_0$ with Hessian $H>0$. Use the tangent affine function T there. In a base parallelepiped $u=u_0+h H^{-1/2}v$, $v\in D$, subtract T and scale physical vertical heights by $h^2$. The new graph is $Q(v)+o(1)$ uniformly, with the same approximation on $2D$. The volume determinant and mass of this patch in $J_f$ satisfy
$$
 V={h^{q+2}\over\sqrt{\det H}},\qquad
 J_f(\text{patch})=(f(x_0)^b+o(1))V^b .                                   \tag{L6}
$$
Indeed $\kappa=\det D^2\varphi/(1+|\nabla\varphi|^2)^{(q+2)/2}$ and the surface element cancels the slope factor. Thus $b$ is forced by the dimension of the volume dilation. On compact smooth positive-curvature surfaces the error is uniform in finitely many regular charts.

Fix $0<\sigma<1/4$. Use the smaller concentric cube $(1-\sigma)D$. Take a fixed $\eta$ sufficiently small in terms of $\sigma$, and h so small that the graph error in scaled coordinates is below $\eta^2$. Insert the $(1-\sigma)$-dilate of a $V_k(\eta)$ configuration and translate every scaled ordinate upward by $3\eta^2$. This gives points strictly inside the body, even if the boundary is a hard wall. For a point at v the supporting plane with its certificate slope is below the true graph on the boundary of D by a strictly positive margin. Indeed for any w on that boundary the gap is at least
$$
 |w-v|^2/2-\eta |w-v|-5\eta^2>0,
$$
as $|w-v|\ge\sigma/2$. The point is inside L and its affine certificate therefore cannot meet a point of L whose base lies outside D at equal or lower signed height. Otherwise the segment would violate the boundary gap. In the base of D the only possible competing points near that support plane lie in the same graph chart, because all farther physical heights are bounded away from that plane. This proves exposure against points from other, disjoint surface patches provided their locations stay in disjoint neighborhoods of the patches and outside the indicated shallow part of each column.

More explicitly one may choose the family with disjoint possible interactions of these shallow caps. At a positive definite second-order point the tangent touches the body at that point alone, by the local lower bound and convexity on rays. Choose arbitrarily small graph tiles with error below $\eta^2$ whose surface traces have disjoint closures. In any chosen chart the constructed interior points differ by $O(\eta^2 h^2)$ from their local boundary and have a canonical nearby boundary projection. For a smooth body one can use nearest-boundary projection in a common tubular neighborhood. The projection of each constructed point remains within its own outer tile by the $\sigma h$ margin. Conversely a point at or below another certificate in its base would be within $C\eta^2 h^2$ of the other graph, with base within $C\eta h$ of that certificate's base, by completing the same quadratic estimate. Its nearest boundary point would belong to the interior of that other tile too. Take $\eta$ small in terms of $\sigma$ and h sufficiently small in the bounded charts. This contradiction proves both compatibility and disjointness of the constructed point regions. Only existence of a nearest boundary point and these distance inequalities suffice.

Such a finite family covers all but arbitrarily small surface measure. For example partition into finitely many chart interiors up to null sets. The base parallelepipeds of (L6) form a fine Vitali family of bounded eccentricity on compact subcharts. Apply the covering theorem, take a finite subfamily and shrink slightly to separate closures, keeping the error bounds with slack. One can also use fine ordinary grids in coordinates with Hessian frozen on each of finitely many small open pieces. Drop regions where f is zero or arbitrarily small for the lower bound. Let $m_i$ denote the product of the infimum of f on the allowed part of each tile and its volume determinant V times $(1-\sigma)^{q+2}$. Choose counts $k_i$ summing to n with $k_i/n\to m_i^b/\sum m_j^b$ for positive weights. The probability is at least
$$
 {n!\over\prod k_i!}\prod m_i^{k_i}V_{k_i}(\eta).
$$
Using (L2)–(L3) and Stirling yields a lower root of $c_d(\sum m_i^b)^p$. Taking the tiles fine enough, the missed area small and then $\sigma\downarrow0$ proves (L1). Label choice is essential for the power p.

## 5. Smooth localized upper bound

For the same L let $P_n(f;L,\varepsilon)$ require additionally that the sample convex hull has Hausdorff distance less than $\varepsilon$ from L. For an upper bound it suffices that every point lies on and has a supporting plane of **some common convex body** that close to L, with a plane strictly separating the point from the other listed points. Then
$$
 \lim_{\varepsilon\downarrow0}\limsup_n
        n^a P_n(f;L,\varepsilon)^{1/n}\le c_d J_f(L)^p.                      \tag{L7}
$$
Use continuous upper weights in the neighborhood or the interior limiting density as an upper envelope at the wall. A common nearby body forces the points to approach the graph and their unit supporting normals to approach its normals, uniformly, by compactness and smoothness. Indeed take converging points and normals and pass the supporting inequalities to the limit. In the finitely many fixed tiles, first take h small so that the rescaled graph error is less than $\eta^2/2$ and the gradient error less than $\eta/2$. Then take $\varepsilon$ small enough to fit the same points with strictly supporting planes in the $\eta$ event of §2. Use interiors with a slightly smaller cover and leave the residual set to the next estimate. In particular no witness is required to remain in its tile after discarding all the other points. What matters is that a slope close to the right one already exists before discarding them.

A compact residual set of surface area less than $\zeta$ is covered in the finite graph charts by ordinary grid cubes of side t with total base measure at most $C\zeta$ for t small, allowing fixed enlargements. This follows by outer regularity and the grid neighborhood estimate for each compact projection. A bounded second derivative gives vertical oscillation from the tangent at most $C t^2$, hence sheared boxes of volume $C t^{q+2}$, also for the nearby boundary by taking $\varepsilon$ small after t. Use the crude cube estimate and the bounded density on these. The sum of the resulting b-th power costs is $O(\zeta)$.

For clarity, if the labeled k-point bound in the i-th region has limsup $k^a I_{i,k}^{1/k}\le B_i$, then the joint upper root over a fixed finite cover is at most $(\sum B_i^b)^p$. For any $B_i'>B_i$ absorb finitely many k in fixed multipliers, assign points to regions and use
$$
 (k!)^{a}I_{i,k}\le C_i(\mathrm e^{-a}B_i')^k .
$$
This follows by Stirling with the strict slack. The multinomial expansion at exponent p gives
$\sum_{\sum k_i=n}\binom{n}{(k_i)}^p\prod (B_i')^{k_i}\le(\sum(B_i')^b)^{pn}$
since $p\ge1$. The factorial and $\mathrm e^{-a n}$ cancel at the root scale. Send $B_i'\downarrow B_i$. For a tile here take $B_i=V_i\sup f_i\,\limsup k^a V_k(\eta)^{1/k}$, where $V_i$ means its volume determinant from (L6). Near the boundary use an arbitrarily fine upper envelope for f. Equation (L6), the residual estimate and $\eta,\zeta\downarrow0$ prove (L7).

For the smooth positive density case, the matching lower bound can require the hull to be close to L. Indeed the chosen dense tiles have positive weights, hence all are occupied for n sufficiently large. Taking the mesh and the missed surface measure to zero gives boundary coverage by compactness and full support of surface measure. All inserted points remain inside L. The same construction forces empirical mass near the normalized integrand in (L1), by the allocation rule. This is a lower construction and says nothing by itself about the law conditional on all vertices.

## 6. Scope and falsifiers

The new arguments here are the slope-constrained local pressure, replication, explicit adaptive bound and the transfer at a prescribed smooth hull. The order estimate in the cited paper already treats the uniform-body order in fixed dimension. The formula conjectured there would need control of every possible convex limit. In particular a singular set need not admit the bounded second derivatives used in §5. A nonnegligible cost of singular patches, escape with uncharged combinatorial choices or a missing factor in the labeled volume would invalidate an attempted global identification. A separate proof must address all three. No analysis here asserts that the sphere optimizes $J_f$, or that small empirical error prevents an isolated vertex. Read this file as an analytic proof, without formal certification. All displayed estimates follow from the definitions, elementary Stirling and covering arguments and the one cited order bound. There are no computational inputs. Reproduction requires only following (L3), (L5), (L6) and the final allocation in that order.
