# Note Boundary. The compact root law and the singular part of a convex boundary

We consider independent, labeled points. Dependencies on [Note Local](Local.md) are (L2), its cube upper bound, the elementary allocation inequality in §5 and the construction of §4. This note gives details that allow singular limiting bodies, arbitrarily many facets, hard walls and vanishing densities. No optimizer, curvature continuity, previously conjectured limit or peer result is assumed.

## 1. Statement

Fix $d=q+1\ge2$, $a=2/q$, $p=(q+2)/q$, $b=1/p$. A convex body has nonempty interior. Allow lower-dimensional nonempty compact convex sets too, assigning them $J=0$. On a body define the finite measure
$$
 d\nu_{L,f}=f^b\,\kappa_L^{1/(q+2)}\,dS_{\partial L},\qquad
 J_f(L)=\nu_{L,f}(\mathbb R^d),
$$
using a.e. generalized Gauss curvature. Only the absolutely continuous area integrand enters. Section 2 specifies this convention by local graphs.

Let K be a compact convex body, f nonnegative continuous on K with no normalization required. Let $I_n(f;K)$ be the Lebesgue integral of $\prod_{i=1}^n f(x_i)$ over lists in $K^n$ in which every point is strictly separated from all the others by some hyperplane. This is the iid convex-position probability if $\int_K f=1$. Then
$$
 \lim_{n\to\infty} n^a I_n(f;K)^{1/n}
 = c_d\,\left(\sup_{L\subseteq K} J_f(L)\right)^p.                          \tag{B1}
$$
The supremum runs over compact convex sets. The universal finite positive $c_d$ is (L2). For $f=1/|K|$ the right side is $c_d A(K)^{(d+1)/(d-1)}/|K|$, where A is maximal affine surface area among convex subsets. This is the form conjectured for unit volume on [p. 74 of Bárány (2001)](https://www.renyi.hu/~barany/cikkek/83.pdf#page=2). Only that paper's order upper bound (2) for the cube is used here. This is a proposed proof, subject to independent review. There is no identification of the numerical value of $c_d$ here.

Here is the stronger local upper statement. Let $W_n(f;K,L,\delta)$ require all $x_i\in K$ and the existence of a single nonempty compact convex M with $d_H(M,L)<\delta$, each $x_i\in M$, and unit vectors $N_i$ with
$$
 N_i\cdot x_i=h_M(N_i),\qquad N_i\cdot x_j<N_i\cdot x_i\quad (j\ne i).        \tag{B2}
$$
Here W denotes the integral as above, and h is the support function. M may contain additional points, even outside K. These witnesses give measurable events. Restrict M to a bounded ball via the distance condition, take compact sets of positions, normals and convex sets by Hausdorff compactness, and express strict bounds by countably many closed bounds with a slack $1/m$ before projecting. For every $L\subseteq K$,
$$
 \lim_{\delta\downarrow0}\limsup_n n^a W_n(f;K,L,\delta)^{1/n}
 \le c_d J_f(L)^p.                                                         \tag{B3}
$$
In fact the upper proof works with any bounded upper semicontinuous weight on K. It also works when M ranges over any subfamily. In particular compact localization can retain auxiliary points needed to remember a distant vertex.

## 2. Geometry and a trace estimate

Cover the boundary of a fixed body L by finitely many relatively open patches with closures inside larger Lipschitz graph patches. Use orthonormal coordinates $(u,z)$ with interior above the convex graph $z=\varphi(u)$. These exist by choosing the vertical from a boundary point toward the center of an interior ball. A small projected disk is then inside the projection of that ball, and its vertical sections go from the graph at least to the center height. Shrink the disk and the patch for a uniform margin on compact subpatches. The lower-end function is finite convex on an enlarged disk, hence locally Lipschitz. Every supporting unit outer normal there has negative vertical component bounded away from zero and corresponds to $(g,-1)/\sqrt{1+|g|^2}$ for a graph subgradient g. This follows by the interior columns and the Lipschitz bound.

By [Alexandrov's theorem, e.g. Azagra, Cappello and Hajłasz, Theorem 1.1](https://arxiv.org/pdf/2303.06265#page=1), a.e. in a chart
$$
 \varphi(u+v)=T_u(u+v)+\tfrac12 v^{\mathsf T}H(u)v+o(|v|^2),\quad H(u)\ge0,
$$
with T the tangent affine function. A local convex function can be extended from a smaller disk by taking the supremum of its bounded supporting planes there. In this formula the error is uniform over all directions as $v\to0$. The usual graph formula at these points gives
$$
 \kappa_L=\frac{\det H}{(1+|\nabla\varphi|^2)^{(q+2)/2}},\qquad
 d\nu_{L,f}=F(u)\,du,\quad F=f(u,\varphi(u))^b(\det H)^{1/(q+2)}.           \tag{B4}
$$
Indeed the tangent metric is $I+\nabla\varphi\otimes\nabla\varphi$, and the normal quadratic form toward the interior is $H/\sqrt{1+|\nabla\varphi|^2}$. The determinant quotient is invariant under change of tangent basis, since projecting the graph to the tangent plane changes the linear parameter by its differential with quadratic remainder. This justifies using (B4) on overlaps. The area formula for a Lipschitz graph supplies the slope cancellation.

Write $\mu=\Delta\varphi$ in distributions. It is a nonnegative locally finite measure by convexity, for example by smooth convex mollification and positivity of the distribution. On compact subcharts $\mathrm{tr}\,H\,du\le\mu$ by Fatou applied against nonnegative continuous smooth tests to the sum of centered coordinate second differences divided by the squared step. Thus F is integrable by $(\det H)^{1/(q+2)}\le(\mathrm{tr}\,H/q)^b$ and Hölder.

**Residual covering estimate.** For a grid cube U of side t in a compact subchart, center x, subtract any supporting affine function there to get $w\ge0$, $w(x)=0$. For fixed dimension constants,
$$
 \sup_U w\ \le\ C_q t^{2-q}\mu(C_q U).                                    \tag{B5}
$$
Here the enlarged cube is contained in the larger chart for small t. Take $R=2\sqrt q\,t$. Convex averaging over balls of radius $R/2$ centered at each point of U bounds the supremum by $2^q$ times the average over the ball $B(x,R)$ and hence by $2^q$ times the spherical average $m(R)$. The last step holds since the spherical average of a convex function is even convex in radius. For a smooth mollification $w_\epsilon$,
$$
 m_\epsilon(R)\le m_\epsilon(0)+R m_\epsilon'(R)
 =w_\epsilon(x)+\frac{R}{|\partial B(x,R)|}
              \int_{B(x,R)}\Delta w_\epsilon .
$$
This follows from the divergence theorem and convexity of $m_\epsilon$. The last integral is at most $\mu(B(x,2R))$ for $\epsilon<R$ using a compact mollifier. Pass to the uniform limit. The formula includes $q=1$ with two endpoints.

Consequently any compact residual subset of this patch with projected volume at most $\zeta>0$ has a finite cover by open sheared boxes of ambient volumes $v_i$ such that
$$
 \sum_i v_i^b\le C\,\zeta^{1-b}\mu(\text{larger subchart})^b+\zeta .        \tag{B6}
$$
Use grid cubes meeting the projection, whose total base volume is at most $2\zeta$ for a sufficiently fine grid by compactness. By (B5) the unpadded box volume is at most $C t^2\mu(C_q U)$. The enlarged cubes have bounded overlap. Apply Hölder to
$(t^q)^{1-b}\mu(C_q U)^b$, using $q(1-b)=2b$. After fixing this finite grid, pad the boxes to open ones with total b-power increase at most $\zeta$, even when a height was zero. In a finite chart cover, intersect a compact residual set with closed subpatches covering it, so all projections used here are compact. The constants can depend on L. In particular a singular trace measure on a projected null set has zero cost in (B6), even when that measure has substantial mass.

## 3. Upper bound at an arbitrary limit

If L has empty interior it lies in an arbitrarily thin bounded box. All the lists in (B2) lie in that box for small enough $\delta$ and are in convex position. The box estimate proves (B3) with zero right side. Henceforth L has interior.

Split the boundary up to area zero into finitely many disjoint relatively open pieces compactly subordinate to the larger charts. For example take a fine ambient cubical grid whose faces are null for the surface measure by a generic translation, then assign each small cube to one covering patch using a Lebesgue number. The sum of projected volumes of disjoint regions is bounded by the surface area. Denote an arbitrarily small area budget by $\zeta>0$. Discard the exceptional points of (B4), non-Lebesgue points of F and points with $\|H\|>M_0$, with $M_0$ finite large enough to discard less than $\zeta$ in area in total. The discarded part will be included in the residual cover. Here and below choose chart domains with a fixed compact buffer before setting these parameters.

At each remaining u with boundary point x, take arbitrarily small closed graph tiles of the form
$$
 u'=u+hG^{-1/2}v,\qquad z=T_u(u')+h^2 w,\qquad
 v\in\overline D,\quad D=(-1/2,1/2)^q.                                      \tag{B7}
$$
Write $P=h^q/\sqrt{\det G}$ for projected volume and $V=h^{q+2}/\sqrt{\det G}$ for the ambient Jacobian. Thus $V^b=P(\det G)^{1/(q+2)}$. Fix $0<\lambda<1$ and a small tolerance $\eta>0$ for (L2).

* If $H\ge\lambda I$, take $G=H$. In the scaled coordinates the graph differs from Q by an arbitrarily small amount $\tau$ on $2\overline D$ by (B4)'s second-order expansion. At every $v\in\overline D$ every scaled subgradient g satisfies $|g-v|\le r/2+2\tau/r$ by comparing the convex inequalities at $v\pm r e$ for unit e, $0<r<1/2$. Choose r and then $\tau$ so the gradient error is below $\eta/2$ and the height error below $\eta^2/2$. This controls all normals, including those at nonsmooth neighbors. Take h small enough that the upper weight bound $f(x)+s$ for lists in K holds on an open neighborhood of this tile, with $s>0$ arbitrarily small. For a finite selected family the same bound holds on a smaller open neighborhood if needed. The cost in the b-power allocation of [Local §5](Local.md) for this tile is at most
$$
 A_\eta^b (f(x)+s)^b V^b,\qquad A_\eta=\limsup_k k^a V_k(\eta)^{1/k}.         \tag{B8}
$$
Indeed use the open point-normal conditions $v\in D$, height error below $\eta^2$, normal with negative transformed vertical component and scaled slope error below $\eta$, and the weight neighborhood. Explicitly transform the covector by the transpose of the linear part in (B7), then normalize to vertical component $-1$. The conditions contain all supporting pairs above the tile interior. For any assignment to the tile the strict inequalities among assigned labels follow from (B2). Dropping all other constraints now gives the volume bound from (L2). By Lebesgue differentiation and the bounded eccentricity for fixed $\lambda,M_0$, arrange also $|P F(u)-\int_{\rm tile}d\nu_{L,f}|\le sP$. Thus the sum of (B8) over disjoint good tiles is at most $A_\eta^b(J_f(L)+C_{L,M_0}(s+s^b))$.
* Otherwise take $G=H+\lambda I$. The quadratic in the scaled coordinates is nonnegative with operator norm at most one. For small h the graph on $\overline D$ is in an open scaled box of bounded size just in terms of q. Its dimensional volume is at most $C_q V$ in the original coordinates. Use the crude cube estimate with $\sup_K f$. The b-power cost is bounded by
$$
 C_{q,f}P\,[2\lambda(M_0+1)^{q-1}]^{1/(q+2)}.                               \tag{B9}
$$
These nearly degenerate tiles cost little even over a large part of the surface. The need to treat regions of positive area where the Hessian is singular is separate from the null-set issue.

For fixed parameters these are fine Vitali covers by projected parallelepipeds with uniformly bounded eccentricity inside each piece. The Vitali covering theorem gives disjoint tiles covering the selected set up to null sets. In its regular-set formulation each tile is contained in a centered ball of comparable volume. Equivalently a disjoint greedy selection in decreasing size classes leaves at most a null subset of the fine-cover set, since any missed point off the boundaries belongs to a fixed enlargement of a selected tile from every tail of the summable disjoint family. Indeed the finitely many earlier closed tiles have positive distance from that point, and any arbitrarily small eligible tile there must meet one of at least comparable diameter. Use a finite subfamily with total missed area below $2\zeta$ apart from the first discard if necessary. One can shrink the finite tiles slightly to separate closures, keeping all estimates by slack and losing arbitrarily little area. Tile boundaries are null. The complement of their relative interiors is compact of area at most $4\zeta$. Use (B6) there, which together with the cube bound gives total b-power cost $O_{L,f}(\zeta^{1-b}+\zeta)$. None of these constants for the residual cover depend on the Hessian cutoff.

The open conditions on point-normal pairs in (B8) and the open boxes (without normal constraints) in (B9) and (B6) form a finite open cover of every supporting pair of L. They cover every supporting pair of every sufficiently close M. Otherwise a convergent subsequence of missed pairs would be a supporting pair of L by convergence of support functions and containment in a fixed ball. This argument uses a common witness M even when it contains points unrecorded in the list. Only pairs with points in K need a weight bound.

Sum over assignments to these finitely many sets. The allocation inequality in Local §5 gives the b-th power of the upper root bounded by the sum of their b-power costs. In detail let n tend to infinity for a fixed sufficiently small hull tolerance. Pass to the limit $\delta\downarrow0$, then take $s\downarrow0$, $\eta\downarrow0$ using (L2), and $\lambda\downarrow0$ with $M_0$ fixed. The resulting bound is $c_d^b J_f(L)+O_{L,f}(\zeta^{1-b}+\zeta)$. Let $\zeta\downarrow0$ to prove (B3). No finite grid is held fixed across the last parameter limits.

## 4. Lower bound inside L

It suffices to treat a body $L\subseteq K$ with $J_f(L)>0$. Given a loss budget in $\nu_{L,f}$, restrict to second-order Lebesgue points with $\lambda I\le H\le M_0 I$ and $f(x)$ bounded below by a positive constant. This loses arbitrarily little by (B4) and integrability. Use only these centers for (B7), with $G=H$. Choose a finite family as above, with mutually disjoint closed graph traces and arbitrarily small missed $\nu_{L,f}$ mass, using absolute continuity. The tile masses may be replaced by $P F(u)=V^b f(x)^b$ with arbitrarily small total error. Uniform continuity of f on K allows lower weights on the lists within arbitrarily little of $f(x)$. One can enforce any prescribed upper bound on the mesh.

For precision about interactions, fix $0<\sigma<1/4$ and $\eta<\sigma/100$. Ensure scaled graph errors below $\eta^2$ on $2\overline D$. In each tile use a list from $V_k(\eta)$ scaled by $1-\sigma$ in v and $(1-\sigma)^2$ vertically, then translated up by $3\eta^2$ in w, as in Local §4. The resulting point at v has height above the scaled graph between $\eta^2$ and $5\eta^2$, with supporting slope within $\eta$ of v. All points belong to the interior of L by the uniform upper column margin, choosing h small. Closures of these point regions are compact in the interior for the fixed positive parameters. The certificate plane $\ell$ at any such point satisfies
$$
 \varphi_{\rm scaled}(y)-\ell(y)
 \ \ge\ |y-v|^2/2-\eta |y-v|-5\eta^2
 \quad (y\in\overline D).                                                  \tag{B10}
$$
This is positive on $\partial D$. If a point of L at or below the plane projects outside D, the segment to the certificate point gives the same inequality at a boundary base, a contradiction to (B10) and the lower graph property. Any point of L at or below the plane therefore has base within $5\eta$ of v and vertical distance at most $6\eta^2 h^2$ from the actual graph in unscaled coordinates. Every nearest boundary point to it lies in this chart and inside its outer tile. Indeed the point is within $6\eta^2 h^2$ in Euclidean distance of the local graph, so any nearest boundary point is in the chart for h small by the compact buffer, and changes the scaled base by at most $6\sqrt{M_0}\eta^2 h$, less than the remaining margin to $\partial D$. This applies also to the certificate point itself.

Consequently any point from a different tile cannot violate a certificate. Such a point would have every nearest boundary point in both disjoint graph traces. The same reasoning proves disjointness of allowed point regions. No common tubular radius, smoothness of the rest of the boundary, or comparability of h between tiles is used.

Let $m_i=(1-\sigma)^{q+2}V_i f_i^-$ with positive lower weights as above. With $k_i/n\to m_i^b/\sum m_j^b$ and counts summing to n the lower integral is at least
$$
 \binom n{(k_i)}\prod_i m_i^{k_i} V_{k_i}(\eta).
$$
Distinct label allocations are disjoint. The lower root is at least $c_d(\sum m_i^b)^p$ by Stirling and (L2), at this fixed tolerance. Send the weight error and missed mass to zero and $\sigma$ to zero to obtain $c_d J_f(L)^p$.

## 5. Compactness, scope and checks

For any positive slack the neighborhoods from (B3) with their local upper bounds plus slack have a finite subcover of the space of nonempty compact convex subsets of K by Blaschke compactness. This compactness also follows from the Hausdorff compactness of the nonempty compact subsets of a compact metric space and closedness of convexity. An actual list in convex position takes its own hull for M. A finite sum has the largest limsup upper root, giving (B1) by §4. The supremum is finite by §4 and a single enclosing cube. Attainment and local lower bounds that constrain the entire hull, rather than only place the sample inside L, are separate issues.

**Proof boundary.** Equation (B1) concerns a hard convex domain with the stated one-sided continuity. No lower bound is claimed under an arbitrary discontinuous change in weights at the boundary. All upper estimates are uniform only after fixing the limiting L and the finite patch parameters. The proof does not interchange Hausdorff limits and second derivatives of approximating bodies. There is no claim here of concentration about a particular optimizer, of tail localization in an unbounded domain, of a sharp equivalent beyond the nth root, or about counting lattice polytopes. It uses no numerical fit or Lean assumption. To reproduce, check the cube bound in the cited theorem, (L2)–(L3), the b-power factorial estimate in Local §5, (B5)–(B6), the threshold determinant in (B9) and the interaction exclusion (B10). A missed entropy factor, a residual set of nonvanishing cost, or incompatible certificates on unequal meshes would break the assertion. Those are the main targets for critical review.
